package fixed.typer

import scala.collection.mutable

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type}
import fixed.util.{DiagCode, Diagnostic, Severity}

import Totality.{Code, Edge, Node}
import TotalityReport.Shape

/** The report of Rule 7.4.h and Rule 7.4.j ([[Totality]]): each cycle of the call graph of `codes` along `edges`,
  * accepted when its functions diverge or a position decreases around it, else `T027` (or `T028` through `Self`).
  */
final private[typer] class TotalityReport(
    s: TyperState,
    codes: List[Code],
    edges: collection.Map[Node, Vector[Edge]],
    copied: Code => Option[Type]
):
  private val symbols = s.symbols
  private val descent = Descent(s)
  private val ranking = Ranking(s)

  private def reach(from: Node): Set[Node] =
    val seen = mutable.Set.empty[Node]
    def visit(n: Node): Unit = edges(n).foreach(e => if seen.add(e.to) then visit(e.to))
    visit(from)
    seen.toSet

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

  /** Whether a position of each function of `cycle` decreases around it (size-change termination along one line of
    * parameters): each call passes, in the callee's position, that position whole (equal), or something smaller: a
    * strict sub-value of the caller's position, or an integer below it that is not negative ([[Descent]]). The equal
    * calls alone close no cycle, so every way round has a smaller call. The declaration of a nested `fn` runs nothing,
    * so it is not one of the calls: each use of the nested `fn` is its own edge. `None` where the assignments of
    * positions are more than [[assignments]], a limit of the compiler. The prover is asked only where no strict
    * sub-values suffice.
    * ponytail: tries every assignment of positions; a search that prunes would lift the limit.
    */
  private def structural(cycle: List[Code]): Option[Boolean] =
    val calls = inside(cycle)
    def ok(proving: Boolean)(pos: Map[Node, Int]): Boolean =
      def equal(from: Code, e: Edge) = e.same.get(pos(e.to)).contains(pos(from.node))
      val (whole, others) = calls.partition(equal)
      acyclic(whole.map((from, e) => from.node -> e.to)) && others.forall { (from, e) =>
        val (i, j) = (pos(from.node), pos(e.to))
        e.descent.get(j).contains(i) || proving && descent.smaller(from, i, e, j)
      }
    Option.when(cycle.map(c => BigInt(c.params.size)).product <= assignments) {
      val positions = cycle.foldLeft(List(Map.empty[Node, Int]))((acc, c) =>
        acc.flatMap(m => c.params.indices.map(i => m + (c.node -> i)))
      )
      positions.exists(ok(proving = false)) || positions.exists(ok(proving = true))
    }

  /** The calls of `cycle`'s functions to each other, each with its caller. */
  private def inside(cycle: List[Code]): List[(Code, Edge)] =
    val inCycle = cycle.map(_.node).toSet
    cycle.flatMap(c => edges(c.node).filter(e => e.call && inCycle(e.to)).map(c -> _))

  /** Whether the arcs close no cycle: removing every node no arc enters, again and again, removes them all. */
  private def acyclic(arcs: List[(Node, Node)]): Boolean =
    arcs.isEmpty || {
      val entered = arcs.map(_._2).toSet
      val rest = arcs.filter((from, _) => entered(from))
      rest.size < arcs.size && acyclic(rest)
    }

  /** The most assignments of positions [[structural]] tries. */
  private val assignments = 65536

  def report: List[Diagnostic] =
    val reaches = codes.map(c => c.node -> reach(c.node)).toMap
    val done = mutable.Set.empty[Node]

    /** An instantiation in its function's place, so that a cycle is named and reported as the declarations go. */
    val ordered = codes.toList.sortBy(c => codes.indexWhere(o => (o.fn eq c.fn) && o.name == c.name))
    ordered.flatMap { c =>
      if done(c.node) || !reaches(c.node)(c.node) then None
      else
        val cycle = ordered.filter(o => reaches(c.node)(o.node) && reaches(o.node)(c.node))
        done ++= cycle.map(_.node)
        val inCycle = cycle.map(_.node).toSet
        val throughSelf = cycle.exists(o => edges(o.node).exists(e => e.table && inCycle(e.to)))
        lazy val decreases = structural(cycle)
        if cycle.forall(o => copied(o).isDefined && defaultOf(o).forall(d => reaches.get(d).exists(_(d)))) then None
        else if throughSelf then Some(selfCycle(cycle, inCycle))
        else if cycle.forall(diverges) || decreases.contains(true) || ranking.ends(inside(cycle)) then None
        else if decreases.isEmpty then
          val msg =
            s"${naming(cycle, "")}: the check of structural recursion tries at most $assignments assignments" +
              " of their parameters, and they have more (a limit of the compiler)"
          Some(Diagnostic(
            Severity.Error,
            DiagCode.T005,
            c.fn.span,
            msg,
            Some("or declare `with Diverge` (Rule 7.4.h)")
          ))
        else
          val calls = edges(c.node).filter(e => inCycle(e.to))
          val at = calls.find(_.call).getOrElse(calls.head).span
          Some(Diagnostic(
            Severity.Error,
            DiagCode.T027,
            at,
            naming(cycle, ""),
            Some(Shape(s, c, calls, descent, ranking.tried(inside(cycle))).hint)
          ))
    }.distinct

  /** The default body `c` is a copy of: a cycle of copies alone is the defaults' own, reported by them, unless a
    * default does not reach itself, as where a copy reads its capability's parameters as its satisfaction's
    * arguments (`T satisfies K of T`).
    */
  private def defaultOf(c: Code): Option[Node] =
    codes.collectFirst { case Code(d @ Node.Default(_), _, fn, _, _) if fn eq c.fn => d }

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
      descent: Descent,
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
      val (first, text) = recursedOn match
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
                s"`${c.fn.name}` builds a `$name` from a seed: write it with `unfold`, whose step returns one " +
                  s"layer with the next seed in each recursive field: `$name.unfold(seed, (s) -> …)`"
              )
            case None =>
              val where = c.node match
                case Node.Fn(_, _) => "in its row (and its callers')"
                case _             =>
                  "in the row of a function that does the recursion (a capability member's row is the capability's)"
              val counts =
                if calls.exists(_.args.exists(descent.integer)) then
                  val distance = tried.fold("")(d =>
                    s", nor that the distance between `${d.a}` and `${d.b}` is at least 0 and falls at every call"
                  )
                  val test =
                    if tried.exists(_.equality) then
                      "test it with `<` or `>=`, since `==` does not show which of the two is the larger,"
                    else "test it with an `if` whose condition the prover reads,"
                  ", and the prover does not show that an integer it passes is at least 0 and below the parameter in " +
                    s"that position$distance: $test or"
                else ":"
              (
                diverge,
                s"`${c.fn.name}` does not recurse on a part of a parameter$counts declare `with Diverge` $where if " +
                  "it may not return"
              )
      s"$text. Other ways out: ${List(fold, para, matching, unfold, diverge).filterNot(_ == first).mkString(", ")}"

    /** Whether call `e` passes a member of a parameter or of a value matched from one (`t.rest`, `xs.tail()`). */
    private def computed(e: Edge): Boolean =
      e.args.exists {
        case m @ Trees.MethodCall(Trees.Ident(p, _), _, _, _) => (params(p) || fields.contains(p)) &&
          !descent.integer(m)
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
              if keep && recursive(d, f) then List(n, s"${n}Folded") else List(n)
            }
            s"(${fs.mkString(", ")}) -> …"
          }
        case _ => List("…")
      val why =
        if keep then
          "the body also uses the value it recurses on, and `para` passes each recursive field as it is and " +
            "then folded"
        else "every recursive call is on a field of the matched value and only its result is used"
      s"$why: write `${c.fn.name}` with `$member`, each recursive field folded by the callbacks: " +
        s"`$p.$member(${callbacks.mkString(", ")})`"
