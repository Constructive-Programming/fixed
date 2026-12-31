package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type, TypeF, render}
import fixed.diagnostics.*

import Totality.{Code, Edge, Node}
import TotalityReport.Shape

/** The report of Rule 7.4.h and Rule 7.4.j ([[Totality]]): each cycle of the call graph of `codes` along `edges`,
  * accepted when its functions diverge or a position decreases around it, else `T027` (or `T028` through `Self`).
  * The functions of an accepted cycle are written `rec fn` (Rule 7.4.h.2), and so is a `descending` one, which calls
  * itself on a field of its parameter with no edge for it.
  */
final private[typer] class TotalityReport(
    s: TyperState,
    tree: Tree,
    codes: List[Code],
    edges: collection.Map[Node, Vector[Edge]],
    copied: Code => Option[Type],
    descending: Node => Boolean
):
  private val symbols = s.symbols
  private val ranking = Ranking(s, tree, types)

  private def reach(from: Node, along: Edge => Boolean = _ => true): Set[Node] =
    val seen = mutable.Set.empty[Node]
    def visit(n: Node): Unit = edges(n).filter(along).foreach(e => if seen.add(e.to) then visit(e.to))
    visit(from)
    seen.toSet

  /** The functions that run at types no one knows here: those a call or a use reaches from code that has no type
    * parameter, or that another package may call.
    */
  private lazy val unknown: Set[Node] =
    val nested = edges.values.flatten.filterNot(_.call).map(_.to).toSet
    codes.filterNot(c => nested(c.node)).flatMap { c =>
      if Trees.isPublic(c.fn) then reach(c.node) + c.node
      else if c.at.nonEmpty || parameters(c).isEmpty then reach(c.node)
      else Nil
    }.toSet

  /** The type parameters in the types of the names that `c`'s body sees, those of a function around it too. */
  private def parameters(c: Code): List[SymbolId] =
    c.fn.body.flatMap(s.contextOf).toList.flatMap(_.local.values).flatMap { id =>
      val found: List[SymbolId] = symbols(id).info.folded {
        case TypeF.TypeRefF(q, Nil) if symbols(q).kind == SymKind.TypeParam => List(q)
      }
      found
    }.distinct

  /** Whether nothing runs `c`, a function with type parameters, but instantiations of it. */
  private def pattern(c: Code): Boolean = c.at.isEmpty && !unknown(c.node) && parameters(c).nonEmpty

  /** What the type parameters of `c` stand for where its cycle is judged: what its instantiation gives them. Where no
    * code calls it, each that has arithmetic is read as a `u64`.
    */
  private def types(c: Code): Map[SymbolId, Type] =
    if !pattern(c) then c.at
    else parameters(c).filter(q => Members.isNumeric(s, Type.TypeRef(q, Nil))).map(_ -> Type.PrimType("u64")).toMap

  /** Whether `c`'s row has the prelude's `Diverge`. */
  private def diverges(c: Code): Boolean =
    val diverge = symbols.prelude.get("Diverge")

    /** A release declares `Diverge` in the row of its `Resource` satisfaction (Rule 7.4.h.1). */
    def releaseDiverges(d: SymbolId) = Resources.ownReleaseRow(symbols, d).exists(row =>
      Resources.rowEntries(symbols, row).exists(e => diverge.contains(e.sym))
    )
    Totality.releasedData(symbols, c.node) match
      case Some(d) => releaseDiverges(d)
      case None    =>
        symbols(c.sig).info match
          case Type.ArrowType(_, _, row) => row.effects.exists(e => diverge.contains(e.sym))
          case _                         => false

  /** The calls of `cycle`'s functions to each other, each with its caller. */
  private def inside(cycle: List[Code]): List[(Code, Edge)] =
    val inCycle = cycle.map(_.node).toSet
    cycle.flatMap(c => edges(c.node).filter(e => e.call && inCycle(e.to)).map(c -> _))

  def report: List[Diagnostic] =
    val reaches = codes.map(c => c.node -> reach(c.node)).toMap
    val done = mutable.Set.empty[Node]

    /** An instantiation in its function's place, so that a cycle is named and reported as the declarations go. */
    val ordered = codes.filterNot(c => pattern(c) && codes.exists(o => (o.fn eq c.fn) && o.at.nonEmpty))
      .sortBy(c => codes.indexWhere(o => (o.fn eq c.fn) && o.name == c.name))
    val cycles = ordered.flatMap { c =>
      if done(c.node) || !reaches(c.node)(c.node) then Nil
      else
        val cycle = ordered.filter(o => reaches(c.node)(o.node) && reaches(o.node)(c.node))
        done ++= cycle.map(_.node)
        val inCycle = cycle.map(_.node).toSet
        val throughSelf = cycle.exists(o => edges(o.node).exists(e => e.table && inCycle(e.to)))
        if cycle.forall(o => copied(o).isDefined && defaultOf(o).forall(d => reaches.get(d).exists(_(d)))) then Nil
        else if throughSelf then List(selfCycle(cycle, inCycle))
        else if cycle.forall(diverges) || ranking.ends(inside(cycle)) then marks(cycle)
        else
          val calls = edges(c.node).filter(e => inCycle(e.to))
          val at = calls.find(_.call).getOrElse(calls.head).span
          List(Diagnostic(
            Severity.Error,
            DiagCode.T027,
            at,
            naming(cycle, ""),
            Some(constant(cycle).getOrElse(Shape(s, c, calls, types(c), ranking.tried(inside(cycle))).hint))
          ))
    }
    val recursive = ordered.filter(c => reaches(c.node)(c.node)).map(_.fn.span).toSet
    val (alone, straight) =
      ordered.filterNot(c => c.prelude || recursive(c.fn.span)).partition(c => descending(c.node))
    val needless = straight.filter(_.fn.sig.isRec).map(c =>
      Diagnostic(
        Severity.Warning,
        DiagCode.W118,
        c.fn.span,
        s"`${c.name}` does not call itself, so it needs no `rec`",
        Some("remove `rec`")
      )
    )
    (cycles ++ alone.flatMap(c => marks(List(c))) ++ needless).distinct

  /** `T035` for each function of the program that `cycle` runs and that is not written `rec fn`, and `W117` for the cycle
    * (Rule 7.4.h.2). A member that the compiler `made` stands whole where the program asks for it. A default body that a type
    * inherits is not written for the type, a cleanup is not written at all, and a call that
    * is `open` does not say that it comes back.
    */
  private def marks(cycle: List[Code]): List[Diagnostic] =
    def made(c: Code) = c.fn.body.exists(_.span == c.fn.span)
    def seen(e: Edge) = !e.open && (e.args.nonEmpty || !Totality.isRelease(symbols, e.to))
    val written = cycle.filter(c =>
      !c.prelude && !made(c) && copied(c).isEmpty && (descending(c.node) || reach(c.node, seen)(c.node))
    ).distinctBy(_.fn.span)
    val unmarked = written.filterNot(_.fn.sig.isRec).map { c =>
      val fn = c.fn match
        case _: Trees.StaticMethod => "Self.fn"
        case _                     => "fn"
      Diagnostic(
        Severity.Error,
        DiagCode.T035,
        c.fn.span,
        s"`${c.name}` calls itself${
            if written.sizeIs > 1 then " through other functions" else ""
          }, and is not marked `rec`",
        Some(s"write `rec $fn ${c.fn.name}`")
      )
    }
    unmarked ++ written.headOption.map { c =>
      val calls = edges(c.node).filter(e => cycle.exists(_.node == e.to))
      Diagnostic(
        Severity.Warning,
        DiagCode.W117,
        c.fn.span,
        naming(cycle, ": recursion is discouraged in Fixed, and a future version may not allow recursive calls at all"),
        Some(Shape(s, c, calls, types(c), None).instead)
      )
    }

  /** The default body `c` is a copy of: a cycle of copies alone is the defaults' own, reported by them, unless a
    * default does not reach itself, as where a copy reads its capability's parameters as its satisfaction's
    * arguments (`T satisfies K of T`).
    */
  private def defaultOf(c: Code): Option[Node] =
    codes.collectFirst { case Code(d @ Node.Default(_), _, fn, _, _) if fn eq c.fn => d }

  /** The way out of a cycle through a constant, whose row can hold no `Diverge`. */
  private def constant(cycle: List[Code]): Option[String] =
    cycle.map(_.fn).collectFirst {
      case d: Trees.FnDecl if d.isConstant =>
        s"`${d.name}` is a constant: its value may not depend on itself"
    }

  /** "`f` calls itself", or "`f` and `g` call each other", then `how`. */
  private def naming(cycle: List[Code], how: String): String =
    val names = cycle.map(o => s"`${o.name}`").distinct
    if names.sizeIs == 1 then s"${names.head} calls itself$how"
    else s"${names.init.mkString(", ")} and ${names.last} call each other$how"

  /** `T028` (Rule 7.4.j) for a cycle through the table of `Self`, at the first table call on it. */
  private def selfCycle(cycle: List[Code], inCycle: Set[Node]): Diagnostic =
    val message = naming(cycle, " through `self`")
    val at = cycle.view.flatMap(o => edges(o.node).find(e => e.table && inCycle(e.to))).head.span
    val defaults = cycle.collect { case Code(Node.Default(_), n, _, _, _) => s"`$n`" }.distinct
    val hint =
      "a default body may not reach itself through members of its capability, whatever its arguments " +
        s"or row (`with Diverge` does not admit it): leave ${defaults.mkString(" or ")} without a default " +
        "body, so that each satisfaction gives one, or write the default with members that do not call " +
        "back, or with `fold` or `para` of the data the capability exposes"
    Diagnostic(Severity.Error, DiagCode.T028, at, message, Some(hint))

object TotalityReport:

  /** The ways out of `T027` for code `c` (Rule 7.4.h), the one that fits the shape of its recursive
    * `calls` first: `fold` when every call is on a value reached from a parameter through a pattern
    * or a lambda of a member call on one (`ks.map((k) -> f(k))`) and only the call's result uses it;
    * `para` when the body also uses that value; a `match` on the parameter when a call passes a
    * value computed from a parameter or recurses inside a callback of the parameter's derived
    * `fold`; `unfold` when the function builds data; `with Diverge` otherwise.
    */
  final private class Shape(
      s: TyperState,
      c: Code,
      calls: Vector[Edge],
      types: Map[SymbolId, Type],
      tried: Option[Ranking.Tried]
  ):
    private val symbols = s.symbols
    private val body = c.fn.body.toList.flatMap(Trees.subtrees)
    private val params = c.params.toSet

    /** Each binder inside a pattern of a `match` on a parameter, with that `match`. */
    private val direct: Map[String, Trees.MatchExpr] =
      body.collect { case m @ Trees.MatchExpr(Trees.Ident(p, _), _, _) if params(p) => m }
        .flatMap(m =>
          m.cases.flatMap(k =>
            k.pattern match
              case _: Trees.BinderPat => Nil
              case p                  => Trees.subtrees(p).collect { case Trees.BinderPat(n, _) => n -> m }
          )
        ).toMap

    /** Each parameter of a lambda passed to a member of a binder of [[direct]], with that binder. */
    private val through: Map[String, String] =
      body.collect {
        case Trees.MethodCall(Trees.Ident(f, _), _, Some(args), _) if direct.contains(f) =>
          args.collect { case l: Trees.LambdaExpr => l.params.map(_.name -> f) }.flatten
      }.flatten.toMap

    /** [[direct]] and [[through]], each with its `match`. */
    private val fields: Map[String, Trees.MatchExpr] = direct ++ through.view.mapValues(direct).toMap

    /** The field each call recurses on, if every call has one. */
    private val recursedOn: Option[List[String]] =
      /** A field passed back in the position of the parameter its `match` is on. */
      val on = calls.map(_.args.zipWithIndex.collectFirst {
        case (Trees.Ident(n, _), j) if fields.get(n).exists(m => scrutinee(m) == c.params.lift(j)) => n
      })
      Option.when(calls.nonEmpty && on.forall(_.isDefined))(on.flatten.toList)

    private def scrutinee(m: Trees.MatchExpr): Option[String] =
      Trees.bare(m.scrutinee) match
        case Trees.Ident(p, _) => Some(p)
        case _                 => None

    private val (fold, para, matching, unfold, diverge) =
      ("`fold`", "`para`", "a `match` on the parameter", "`unfold`", "`with Diverge`")

    /** The way out that fits first, then the others. */
    def hint: String =
      val (first, text) = fitting
      s"$text. Other ways out: ${List(fold, para, matching, unfold, diverge).filterNot(_ == first).mkString(", ")}"

    /** The way to write `c` without recursion. */
    def instead: String =
      val (first, text) = fitting
      if first == matching || first == diverge then
        "write it with `fold` or `para` of the data it reads, or with `unfold` for the data it builds; a loop over " +
          "numbers is a `fold` of the list that `unfold` makes of them, which builds no list"
      else text

    private def fitting: (String, String) =
      recursedOn match
        case Some(on) =>
          val uses = (n: String) => body.count { case Trees.Ident(`n`, _) => true; case _ => false }
          val asArgs = (n: String) => calls.count(_.args.exists { case Trees.Ident(`n`, _) => true; case _ => false })
          val usesField = on.distinct.exists(n => uses(n) > asArgs(n) || through.get(n).exists(uses(_) > 1))
          (if usesField then para else fold, sketch(fields(on.head), usesField))
        case None if calls.forall(_.args.exists { case Trees.Ident(n, _) => fields.contains(n); case _ => false }) =>
          (
            diverge,
            s"`${c.fn.name}` passes the parts it matched in other positions than the parameters they come from: " +
              "pass each part back in its own parameter's position, or declare `with Diverge`"
          )
        case None if calls.exists(e => computed(e) || unfolded(e)) =>
          (
            matching,
            s"`${c.fn.name}` recurses on a value it does not take from a parameter by a pattern: match on the " +
              "parameter and pass the variable the pattern binds, which makes the recursion structural"
          )
        case None =>
          built match
            case Some(d) =>
              val name = symbols(d).name
              (
                unfold,
                s"`${c.fn.name}` builds a `$name` from a seed: write it with `unfold`, whose step calls " +
                  s"`build` where the part made from the next seed goes: `$name.unfold(seed, (s, build) -> …)`"
              )
            case None =>
              val where = c.node match
                case Node.Fn(_, _) => "in its row (and its callers')"
                case _             =>
                  "in the row of a function that does the recursion (a capability member's row is the capability's)"
              val counts =
                if calls.exists(_.args.exists(Ranking.integer(s, _, types))) then
                  val distance = tried.fold("")(d =>
                    s", nor that the distance between `${d.a}` and `${d.b}` is at least 0 and falls at every call"
                  )
                  val test =
                    if tried.exists(_.equality) then
                      "test it with `<` or `>=`, since `==` does not show which of the two is the larger,"
                    else "test it with an `if` whose condition the prover reads,"
                  val at = types.map((q, t) => s"`${symbols(q).name}` is `${symbols.render(t)}`").toList.sorted
                  s"${
                      if at.isEmpty then "" else at.mkString(" where ", " and ", "")
                    }, and the prover does not show that an integer it passes is at least 0 and below the parameter in " +
                    s"that position$distance: $test or"
                else ":"
              (
                diverge,
                s"`${c.fn.name}` does not recurse on a part of a parameter$counts declare `with Diverge` $where if " +
                  "it may not return"
              )

    /** Whether call `e` passes a member of a parameter or of a value matched from one (`t.rest`, `xs.tail()`). */
    private def computed(e: Edge): Boolean =
      e.args.exists {
        case m @ Trees.MethodCall(Trees.Ident(p, _), _, _, _) => (params(p) || fields.contains(p)) &&
          !Ranking.integer(s, m, types)
        case _ => false
      }

    /** Whether call `e` is inside a callback of a parameter's derived `fold` or `para`. */
    private def unfolded(e: Edge): Boolean =
      body.exists {
        case m @ Trees.MethodCall(Trees.Ident(p, _), _, Some(args), _) =>
          params(p) && s.types.resolution(m).exists { case _: Resolution.DerivedFold => true; case _ => false } &&
          args.exists { case l: Trees.LambdaExpr => l.span.contains(e.span.start); case _ => false }
        case _ => false
      }

    /** The recursive data type `c` returns, if it is one. */
    private def built: Option[SymbolId] =
      symbols(c.sig).info match
        case Type.ArrowType(_, Type.TypeRef(d, _), _) if symbols(d).kind == SymKind.Data =>
          Option.when(symbols.variantsOf(d).exists(v => symbols.fieldsOf(v.id).exists(recursive(d, _))))(d)
        case _ => None

    /** Whether field `f` of `d` is one its derived `fold` folds. */
    private def recursive(d: SymbolId, f: fixed.core.Denotation): Boolean =
      Members.foldedSelf(symbols, d, f.info, Type.UnitType) != f.info

    /** `p.fold(…)` or `p.para(…)` for the `match` on parameter `p`: one callback per variant, with
      * the case's binder names where it has them.
      */
    private def sketch(m: Trees.MatchExpr, keep: Boolean): String =
      val Trees.Ident(p, _) = m.scrutinee: @unchecked
      val member = if keep then "para" else "fold"
      val callbacks = s.typeOf(m.scrutinee) match
        case Some(Type.TypeRef(d, _)) if symbols(d).kind == SymKind.Data =>
          symbols.variantsOf(d).toList.map { v =>
            val written = m.cases.collectFirst {
              case Trees.MatchCase(Trees.DataVariantPat(_, v.name, Some(ps), _), _, _, _) => ps
            }
            val fs = symbols.fieldsOf(v.id).toList.zipWithIndex.flatMap { (f, i) =>
              val n = written.flatMap(_.lift(i)).collect { case Trees.BinderPat(b, _) => b }.getOrElse(f.name)
              if keep && recursive(d, f) then List(n, s"${n}Result") else List(n)
            }
            s"(${fs.mkString(", ")}) -> …"
          }
        case _ => List("…")
      val why =
        if keep then
          "the body also uses the value it recurses on, and `para` passes each recursive field as it is and " +
            "then a function whose call folds it"
        else "every recursive call is on a field of the matched value and only its result is used"
      s"$why: write `${c.fn.name}` with `$member`, each recursive field folded by the callbacks: " +
        s"`$p.$member(${callbacks.mkString(", ")})`"
