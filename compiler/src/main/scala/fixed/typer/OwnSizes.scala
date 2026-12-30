package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.{CmpOp, Formula, Obligation, Term}
import fixed.util.DiagCode

/** What the program's data types say of their own sizes (`spec/stdlib.md` Rule S4.16.c): the `size` a satisfaction gives a
  * type, or the `width` and the `height`, as a term over the type's fields, and which laws of `DenseIndexed`, `Updating`
  * and `Grid` its bodies keep. A size is found once the bodies are typed, and the goals of the next round read it ([[BuilderFacts]]).
  */
object OwnSizes:
  /** The size or the side of a data type, by its name. */
  type Key = (SymbolId, String)

  /** A size over the fields of `self`, if the calls `relied` on are members of the built-in types. `through`: the sizes
    * it reads, and those these read.
    */
  final case class Own(size: Returned, relied: List[Tree], through: Set[Key])

  /** What each data type gives; none where two bodies give it. */
  type Table = Map[Key, Option[Own]]

  /** What names a field of the value in an [[Own]]. */
  val self: String = "self."

  /** The size or side `key`: as this round found it, or the round before. */
  def of(s: TyperState, key: Key): Option[Own] = s.ownSizes.get(key).orElse(s.known.ownSizes.get(key)).flatten

  /** The data types among `items` with an `at` of their own. */
  def reading(symbols: SymbolTable, items: List[Tree]): Set[SymbolId] =
    items.collect { case d: Trees.SatisfiesDecl if written(d).exists(_.name == "at") => symbols.dataNamed(d.typeName) }
      .flatten.toSet

  /** Whether no `at` of the type of `inner`'s `self` returns past its end, so that its bodies may take what a call proves
    * from one ([[MemberFacts.implementing]]): the prelude's do not, nor does the default `at` of a type that keeps
    * `Updating`'s law `ended`; and a type without positions has none.
    */
  def stops(s: TyperState, inner: Context): Boolean = s.inPrelude ||
    inner.local.get("self").map(id => s.unifier.resolve(s.symbols(id).info)).exists {
      case t @ Type.TypeRef(d, _) if s.symbols(d).kind == SymKind.Data =>
        !s.ownAt(d) && !restated(s, d) && (Ranges.reaches(s, t, "Updating") || !Ranges.reaches(s, t, "DenseIndexed"))
      case _ => false
    }

  /** Whether a program's capability that `data` satisfies declares a member by the name of one that gives a size or a
    * position: its default may be what runs, whatever body the type writes, so nothing is taken from those.
    */
  private def restated(s: TyperState, data: SymbolId): Boolean =
    val names = Set("at", "get", "size", "set", "tabulate", "width", "height")
    s.symbols.satisfactionsOf(Type.TypeRef(data, Nil)).collect { case Type.CapRef(c, _, _) => c }
      .flatMap(s.members.closure(_)).distinct.map(SymbolId(_))
      .filterNot(c => s.symbols(c).owner == SymbolId.Prelude)
      .exists(s.symbols.membersOf(_).exists(m => names(m.name)))

  /** `s` with the sizes that the satisfactions among `items` write, and the laws their bodies keep. */
  def found(s: TyperState, items: List[Tree]): TyperState =
    val blocks =
      for
        case d: Trees.SatisfiesDecl <- items
        data <- s.symbols.dataNamed(d.typeName) if !restated(s, data)
      yield (d, data, bodies(s, d))
    val sized = blocks.foldLeft(s) { case (si, (_, data, members)) =>
      measures.foldLeft(si) { case (sj, (cap, name, m)) =>
        members.get(cap -> name).fold(sj) { (_, body) =>
          val key = data -> m
          sj.copy(ownSizes = sj.ownSizes.updated(key, own(sj, body).filterNot(_ => sj.ownSizes.contains(key))))
        }
      }
    }

    /** A member that two blocks write is read of its own block only. */
    val once = blocks.groupMap(_._2)(_._3).view.mapValues(_.flatten.groupBy(_._1).collect { case (k, List((_, b))) =>
      k -> b
    }).toMap
    total(sized, items).copy(shown =
      blocks.flatMap((d, data, own) => laws(sized, once(data) ++ own).map(d.span -> _)).toSet
    )

  private val measures =
    List(("Sized", "size", Ranges.sizeOf), ("Grid", "width", "width"), ("Grid", "height", "height"))

  private type Bodies = Map[(String, String), (Trees.FnLike, Tree)]

  private def written(d: Trees.SatisfiesDecl): List[Trees.FnLike] = d.mappings.collect { case f: Trees.FnLike => f }

  /** The bodies block `d` writes, by the prelude's capability that declares the member, and its name. */
  private def bodies(s: TyperState, d: Trees.SatisfiesDecl): Bodies =
    val found =
      for
        cap <- Merges.capOf(s, d).toList
        f <- written(d)
        body <- f.body.toList
        case e :: Nil <- List(s.members.definedBy(cap, MemberTables.kindOf(f), f.name))
      yield (s.symbols.preludeName(s.symbols(e.member.id).owner), f.name) -> (f, body)
    found.toMap

  private def goal(s: TyperState, at: Tree): Option[RangeGoal] =
    s.contextOf(at).map(RangeGoal(s, _, None, at.span, arrays = true, branches = true))

  private def own(s: TyperState, body: Tree): Option[Own] =
    for
      g <- goal(s, body)
      z <- g.result(body)
      id <- s.contextOf(body).flatMap(_.local.get("self"))
    yield
      val field = s"${Ranges.spelled(s, id)}."
      val r = (n: String) => if n.startsWith(field) then self + n.stripPrefix(field) else n
      val vars = z.vars.map((n, vt) => r(n) -> vt)
      Own(Returned(vars, z.hyps.map(Obligation.renamed(_, r)), Obligation.renamed(z.value, r)), g.reliedOn, g.sizesRead)

  /** Whether the value of `body`, at `g`'s site, has the binding `n`'s value for its size or side `m`. */
  private def sized(g: RangeGoal, body: Tree, n: String, m: String = Ranges.sizeOf): Boolean =
    g.sizeIn(body, m, g.ctx.local).zip(g.here(Trees.Ident(n, body.span))).exists((a, b) =>
      g.shows(Formula.Cmp(CmpOp.Eq, a, b))
    )

  /** `x` is a position below the size or side `n`. */
  private def within(x: Term, n: Term): Formula =
    Formula.And(Formula.Cmp(CmpOp.Ge, x, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, x, n))

  /** That each of `is` is a position of `a` below the measure it goes with, at `g`'s site. */
  private def positions(g: RangeGoal, a: Tree, is: List[Tree], measures: List[String]): Option[Formula] =
    val each = is.zip(measures).map((i, m) => g.here(i).zip(g.sizeIn(a, m, g.ctx.local)).map(within(_, _)))
    Option.when(each.nonEmpty && each.forall(_.isDefined))(each.flatten.reduce(Formula.And(_, _)))

  /** That the parameters of `f`, a member of `self`, are such positions of it. */
  private def valid(g: RangeGoal, f: Trees.FnLike, measures: List[String]): Option[Formula] =
    positions(g, Trees.Ident("self", f.span), f.params.map(p => Trees.Ident(p.name, p.span)), measures)

  /** What `e` reads and where, if it is a `get` of a type that reaches `cap`. */
  private def read(s: TyperState, e: Tree, cap: String): Option[(Tree, Tree)] = e match
    case Trees.MethodCall(a, _, Some(List(j)), _)
        if s.memberOf(e).contains("Indexed" -> "get") && s.typeOf(a).exists(Ranges.reaches(s, _, cap)) => Some(a -> j)
    case _ => None

  /** Whether `e`, a value the body of the `get` `f` returns, is `none` where the position is not one of `self`: it is
    * `none`, or a `get` of a type with that law, at a position that is one only where this is; or this is one here.
    */
  private def ends(s: TyperState, g: RangeGoal, e: Tree, f: Trees.FnLike): Boolean =
    optional(e).contains("none") || {
      read(s, e, "Updating").foreach((a, j) => g.sizeHere(a).zip(g.here(j)).foreach(g.placed))
      valid(g, f, List(Ranges.sizeOf)).exists(g.shows)
    }

  /** The member of `Optional` that `e` builds its value with. */
  private def optional(e: Tree): Option[String] = Option(e).collect { case Trees.StaticCall("Optional", m, _, _) => m }

  /** Whether `e`, a value the body of the `get` `f` returns, is present where the position is one of `self`: it is a
    * `some`, or a `get` of a type with that law at a position of its own; or the position is not one here.
    */
  private def present(s: TyperState, g: RangeGoal, e: Tree, f: Trees.FnLike): Boolean =
    lazy val there = read(s, e, "DenseIndexed").flatMap((a, j) => positions(g, a, List(j), List(Ranges.sizeOf)))
    optional(e).contains("some") || implied(g, f, List(Ranges.sizeOf), there.getOrElse(Formula.Lit(false)))

  /** Whether `goal` holds at `g`'s site where the parameters of `f` are positions of `self`. */
  private def implied(g: RangeGoal, f: Trees.FnLike, measures: List[String], goal: Formula): Boolean =
    valid(g, f, measures).exists(here => g.shows(Formula.Implies(here, goal)))

  /** `E112` at each `at` that a satisfaction among `items` writes for `DenseIndexed` or `Grid`, where its body may
    * perform `OutOfBounds` at a position that is one: a read whose position is proved performs nothing, on every type
    * (`spec/stdlib.md` Rule S4.16.e).
    */
  private def total(s: TyperState, items: List[Tree]): TyperState =
    val failing =
      for
        case d: Trees.SatisfiesDecl <- items
        (member, (f, body)) <- bodies(s, d).toList
        measures <- sidesOf.get(member).toList
        if s.typeErrors == 0
        c <- s.rowChecks if body.span.encloses(c.span) || c.span.encloses(body.span)
        (e, at) <- c.performed
        if s.symbols.prelude.get("OutOfBounds").contains(e.sym) && body.span.encloses(at)
        if !Trees.subtrees(body).filter(_.span == at).exists(never(s, _, f, measures))
      yield (f.span, s.symbols.dataNamed(d.typeName).fold(d.typeName)(s.symbols(_).name))
    failing.distinct.foldLeft(s) { case (si, (at, name)) =>
      val message = s"the prover does not show that `at` of `$name` has a value at each position"
      Ranges.unproved(si, at, message, Some("leave `at` out, and it is `get` with an abort"), DiagCode.E112)
    }

  /** Whether `t`, in the body of the `at` `f`, performs no `OutOfBounds` where the position of `f` is one. */
  private def never(s: TyperState, t: Tree, f: Trees.FnLike, measures: List[String]): Boolean = goal(s, t).exists { g =>
    val there = t match
      case Trees.MethodCall(a, _, Some(is), _) => s.memberOf(t).flatMap(sidesOf.get).flatMap(positions(g, a, is, _))
      case Trees.StaticCall("OutOfBounds", _, _, _) => Some(Formula.Lit(false))
      case _                                        => None
    there.exists(implied(g, f, measures, _))
  }

  /** What the positions of each `at` are below. */
  private val sidesOf = Map(("DenseIndexed", "at") -> List(Ranges.sizeOf), ("Grid", "at") -> Ranges.sides)

  /** The laws of `DenseIndexed`, `Updating` and `Grid` that `members`, a type's bodies, keep, each by its capability and its name. */
  private def laws(s: TyperState, members: Bodies): List[String] =
    def body(cap: String, name: String) = members.get(cap -> name)
    def keeps(cap: String, m: String) = body(cap, "set").exists((_, b) =>
      goal(s, b).exists(g =>
        g.keeps(b, "self", m).isDefined && g.onCalls.isEmpty
      )
    )
    val built = body("Updating", "tabulate").exists((f, b) =>
      f.params.headOption.exists(n => goal(s, b).exists(sized(_, b, n.name)))
    )
    val sided = body("Grid", "tabulate").exists((f, b) =>
      f.params.zip(Ranges.sides).forall((n, m) => goal(s, b).exists(sized(_, b, n.name, m)))
    )
    def gives(holds: (RangeGoal, Tree, Trees.FnLike) => Boolean) = body("Indexed", "get").exists((f, b) =>
      Ranges.tails(b).filterNot(s.typeOf(_).contains(Type.NeverType)).forall(e => goal(s, e).exists(holds(_, e, f)))
    )
    List(
      "DenseIndexed.validIndex" -> gives(present(s, _, _, _)),
      "Updating.built" -> built,
      "Updating.kept" -> keeps("Updating", Ranges.sizeOf),
      "Updating.ended" -> gives(ends(s, _, _, _)),
      "Grid.built" -> sided,
      "Grid.kept" -> Ranges.sides.forall(keeps("Grid", _))
    ).collect { case (law, true) => law }
