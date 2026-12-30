package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.{CmpOp, Formula, Obligation}

/** What the program's data types say of their own sizes (`spec/stdlib.md` Rule S4.16.c): the `size` a satisfaction gives a
  * type, or the `width` and the `height`, as a term over the type's fields, and which laws of `Updating` and `Grid` its
  * bodies keep. A size is found once the bodies are typed, and the goals of the next round read it ([[BuilderFacts]]).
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
    sized.copy(shown = blocks.flatMap((d, data, own) => laws(sized, once(data) ++ own).map(d.span -> _)).toSet)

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

  /** Whether the value of `body`, at `g`'s site, has the size of the binding `n`'s value. */
  private def sized(g: RangeGoal, body: Tree, n: String): Boolean =
    g.sizeHere(body).zip(g.here(Trees.Ident(n, body.span))).exists((a, b) => g.shows(Formula.Cmp(CmpOp.Eq, a, b)))

  /** Whether `e`, a value a body of `get` returns, is `none` where the position `i` is not one of `self`: it is `none`,
    * or a `get` of a type with that law, at a position that is one only where `i` is; or `i` is one here.
    */
  private def ends(s: TyperState, g: RangeGoal, e: Tree, i: String): Boolean =
    e match
      case Trees.StaticCall("Optional", "none", _, _) => true
      case _                                          =>
        e match
          case Trees.MethodCall(a, _, Some(List(j)), _)
              if s.memberOf(e).contains("Indexed" -> "get") && s.typeOf(a).exists(Ranges.reaches(s, _, "Updating")) =>
            g.sizeHere(a).zip(g.here(j)).foreach((n, x) => g.hyps ++= g.placed(n, x))
          case _ => ()
        g.sizeHere(Trees.Ident("self", e.span)).zip(g.here(Trees.Ident(i, e.span))).exists((n, x) =>
          g.shows(Formula.And(Formula.Cmp(CmpOp.Ge, x, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, x, n)))
        )

  /** The laws of `Updating` and `Grid` that `members`, a type's bodies, keep, each by its capability and its name. */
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
    val ended = body("Indexed", "get").exists((f, b) =>
      f.params.headOption.exists(i =>
        Ranges.tails(b).filterNot(s.typeOf(_).contains(Type.NeverType)).forall(e =>
          goal(s, e).exists(ends(s, _, e, i.name))
        )
      )
    )
    List(
      "Updating.built" -> built,
      "Updating.kept" -> keeps("Updating", Ranges.sizeOf),
      "Updating.ended" -> ended,
      "Grid.kept" -> Ranges.sides.forall(keeps("Grid", _))
    ).collect { case (law, true) => law }
