package fixed.ast

/** An integer literal, negated or not: its value. */
object IntLiteral:
  def unapply(e: Tree): Option[BigInt] = Trees.bare(e) match
    case Trees.IntLit(v, _)                                            => Some(v)
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(v, _), _) => Some(-v)
    case _                                                             => None

/** The props that declarations state. */
object PropDecls:
  /** The props declared in a prop's home among `items`, with names qualified by their owner (`spec/properties.md`
    * Rule P4.3.a): the top level, a `cap` body, a `data` body, a `satisfies` block, and the statements of a top-level refinement-cap
    * body (`fn -> cap`). The typer reports every other prop as `E100`.
    */
  def declared(items: List[Tree]): List[(String, Trees.PropDecl)] =
    homes(items).flatMap((_, owner, props) => props.map(p => named(owner, p) -> p))

  /** The name of `p` declared in `owner`, empty at the top level. */
  def named(owner: String, p: Trees.PropDecl): String =
    if owner.isEmpty then p.name else s"$owner.${p.name}"

  /** The declarations among `items` that are a prop's home, each with the name that qualifies its props and its props. */
  def homes(items: List[Tree]): List[(Tree, String, List[Trees.PropDecl])] =
    val satisfied = items.collect { case s: Trees.SatisfiesDecl => s"${s.typeName}.${capName(s.capRef)}" }
    items.flatMap {
      case d: Trees.DataDecl      => Some((d, d.name, declaredIn(d.props)))
      case c: Trees.CapDecl       => Some((c, c.name, declaredIn(c.body)))
      case s: Trees.SatisfiesDecl =>
        val home = s"${s.typeName}.${capName(s.capRef)}"
        val named = if satisfied.count(_ == home) > 1 then s"${s.typeName}.${written(s.capRef)}" else home
        Some((s, named, declaredIn(s.mappings)))
      case f @ Trees.FnDecl(_, _, _, Some(_: Trees.CapType), _, _, _) => Some((f, f.name, ofFn(f)))
      case p: Trees.PropDecl                                          => Some((p, "", List(p)))
      case _                                                          => None
    }.filter(_._3.nonEmpty)

  /** The props `f`'s body declares: a cap-generating function's (`spec/properties.md` Rule P3.4). */
  def ofFn(f: Trees.FnDecl): List[Trees.PropDecl] =
    declaredIn(f.body.toList.flatMap { case Trees.Block(ss, _) => ss; case b => List(b) })

  /** The prop declarations among `items`. */
  def declaredIn(items: List[Tree]): List[Trees.PropDecl] = items.collect { case p: Trees.PropDecl => p }

  private def capName(t: Tree): String = t match
    case r: Trees.NamedRef => r.name
    case _                 => "?"

  /** A capability with its arguments as written, without spaces (`Holder[u8]`, `Holder[(String,Box[u8])]`): where a
    * type satisfies one capability at two instantiations, its props are named apart by them (Rule P10.2).
    */
  def written(t: Tree): String =
    def of(a: Option[Tree]) = a.fold("")(o => s"[${written(o)}]")
    t match
      case r: Trees.NamedRef              => r.name + of(r.ofArg)
      case Trees.TypeRef(n, a, _)         => n + of(a)
      case Trees.PrimitiveType(n, _)      => n
      case Trees.TupleArrowLhs(ts, _)     => ts.map(written).mkString("(", ",", ")")
      case Trees.ArrowType(l, r, _, _, _) => s"${written(l)}->${written(r)}"
      case _: Trees.UnitType              => "()"
      case _                              => "_"
