package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymbolId, Type}
import fixed.typer.Stdlib
import fixed.util.Span

/** The members that the prelude derives from the fields of a value (`spec/stdlib.md` Rule S4.7.e), for each type that a
  * program uses them at. The step is written out for each field, and what it calls for the fields left is the code of
  * these, so the member has no closure and no call that its body does not write.
  */
private[backend] trait Derivations:
  this: Lower =>

  /** The functions that [[derivedShowTo]] made. */
  private val shownTo = scala.collection.mutable.Set.empty[String]

  /** The derived `show` of `data` at `args`. At arguments that
    * mention type parameters it takes their hidden parameters, their tables among them, which its name lists: they
    * depend on the bound sets in scope (`Tables.assumed`).
    */
  protected def derivedShow(data: SymbolId, args: List[Type]): String =
    derivedMember(data, args, "show") { (member, ws, t) =>
      val x = typed(fresh("x", ctype(t, Span.NoSpan)), t, Span.NoSpan)
      val body =
        if named(data) then variants(data, args, x)(identity)
        else
          val all = Rhs.Call(derivedShowTo(data, args), ws ++ List(x, Atom.StrC("")), runtime = false)
          bound(all, CType.Boxed)(Expr.Ret(_))
      Fn(member, ws :+ x, CType.Boxed, body)
    }

  /** The same with the text so far as its last parameter, to which it adds the value's: so no text of a part is made
    * and then copied into that of the whole. A call that the step of `show` makes of it has not got that text yet,
    * which [[joined]] gives it. Of a value that is a name alone, `show` itself: its text is static.
    */
  protected def derivedShowTo(data: SymbolId, args: List[Type]): String =
    if named(data) then derivedShow(data, args)
    else
      val made = derivedMember(data, args, "showTo") { (member, ws, t) =>
        val (x, text) = (typed(fresh("x", ctype(t, Span.NoSpan)), t, Span.NoSpan), fresh("text", CType.Boxed))
        shownTo += member
        val body = variants(data, args, x)(joined(_, text))
        val params = ws ++ List(x, text)
        Fn(member, params, CType.Boxed, closing(member, body).fold(body)(looped(member, params, body, _)))
      }
      made

  /** What follows the text of the last field in a variant whose last field is of the type itself. */
  private def closing(member: String, e: Expr): Option[String] =
    e match
      case Expr.Let(x, Rhs.Call(`member`, _, _), Closed(y, text)) if x == y => Some(text)
      case Expr.Let(_, rhs, b) => (Core.branches(rhs) :+ b).flatMap(closing(member, _)).headOption
      case _                   => None

  /** `y` followed by a literal, and no more. */
  private object Closed:
    def unapply(e: Expr): Option[(Atom, String)] =
      e match
        case Expr.Let(x, Rhs.Call(RuntimeCalls.append, List(y, Atom.StrC(text)), true), Expr.Ret(z)) if x == z =>
          Some((y, text))
        case _ => None

  /** A call of `member`, with its `params`, as a loop over the last fields: it counts those whose `end` is still to
    * follow, and adds these at the last one. So a list takes no native stack for each element (`spec/type_system.md`
    * Rule 7.4.b.3).
    */
  private def looped(member: String, params: List[Atom.Var], body: Expr, end: String): Expr =
    val (loop, ends) = (s"$member.loop", s"showEnds[$end]")
    val counter = CType.Int(64, signed = false)
    def next(op: PrimOp, n: Atom): K => Expr = bound(Rhs.Prim(op, List(n, position(1))), counter)
    def call(f: String, as: List[Atom]): Expr = result(Rhs.Call(f, as, runtime = false), CType.Boxed)
    val _ = instance(ends) {
      val (text, n) = (fresh("text", CType.Boxed), fresh("n", counter))
      val more = bound(Rhs.Call(RuntimeCalls.append, List(text, Atom.StrC(end)), runtime = true), CType.Boxed)(t =>
        next(PrimOp.Sub, n)(m => call(ends, List(t, m)))
      )
      val body = bound(Rhs.Prim(PrimOp.Eq, List(n, position(0))), CType.Bool)(done =>
        result(Rhs.If(done, Expr.Ret(text), more), CType.Boxed)
      )
      Fn(ends, List(text, n), CType.Boxed, body)
    }
    val _ = instance(loop) {
      val n = fresh("n", counter)
      def turned(e: Expr): Expr =
        e match
          case Expr.Let(x, Rhs.Call(`member`, as, _), Closed(y, `end`)) if x == y =>
            next(PrimOp.Add, n)(m => call(loop, as :+ m))
          case Expr.Let(x, rhs, b) if b == Expr.Ret(x) && Core.branches(rhs).nonEmpty =>
            Expr.Let(x, rhs.mapBranches(turned), b)
          case Expr.Let(x, rhs, b) => Expr.Let(x, rhs, turned(b))
          case Expr.Ret(text)      => call(ends, List(text, n))
          case other               => other
      Fn(loop, params :+ n, CType.Boxed, turned(body))
    }
    call(loop, params :+ position(0))

  /** Whether no variant of `data` has a field. */
  private def named(data: SymbolId): Boolean = symbols.variantsOf(data).forall(v => symbols.fieldsOf(v.id).isEmpty)

  /** The `match` on `x` with what the prelude's `show` makes of each variant, as `made` changes it. */
  private def variants(data: SymbolId, args: List[Type], x: Atom.Var)(made: Expr => Expr): Expr =
    val by = Stdlib.derivations("Show" -> "show")
    val branches = perVariant(data, args, x, Span.NoSpan) { (tag, loaded) =>
      val variant = symbols.variantsOf(data).toList(tag)
      val names = symbols.fieldsOf(variant.id).map(_.name)
      val fields = loaded.zip(names).zipWithIndex.foldRight(inPlace(by.end, Nil, Nil, None)) {
        case ((((t, v), name), i), rest) =>
          inPlace(by.step, List(t), List(position(i), Atom.StrC(name), v), Some(rest))
      }
      made(folded(inPlace(
        by.variant,
        Nil,
        List(Atom.StrC(variant.name), position(loaded.size)),
        Some(fields)
      )(Expr.Ret(_))))
    }
    switch(x, branches, CType.Boxed)

  /** The derived `==` of `data` at `args`. */
  protected def derivedEq(data: SymbolId, args: List[Type]): String =
    ofPairs("Eq", "eq", data, args, CType.Bool)

  /** The derived `compare`, which gives the prelude's `Order`. */
  protected def derivedCompare(data: SymbolId, args: List[Type]): String =
    ofPairs("Ord", "compare", data, args, orderType)

  /** Member `cap.name` of two values: the fold of their pairs of fields, or `variant` of their two variants. */
  private def ofPairs(cap: String, name: String, data: SymbolId, args: List[Type], rt: CType): String =
    val by = Stdlib.derivations(cap -> name)
    pairwise(data, args, name, rt)(
      _.foldRight(inPlace(by.end, Nil, Nil, None)) { case (((t, x), (_, y)), rest) =>
        inPlace(by.step, List(t), List(x, y), Some(rest))
      }(Expr.Ret(_)),
      (i, j) => folded(inPlace(by.variant, Nil, List(i, j).map(position), None)(Expr.Ret(_)))
    )

  private def position(i: Int): Atom = Atom.IntC(i, CType.Int(64, signed = false))

  /** The body of the prelude's function `name` at the types `at`, with its parameters bound to `args` and a call of the
    * last one, `rest`, as the code of the fields left.
    */
  private def inPlace(name: String, at: List[Type], args: List[Atom], rest: Option[K => Expr])(k: K): Expr =
    val (id, fn) = decls(name)
    val sigma = symbols.typeParamsOf(id).zip(at).toMap
    val left = fn.params.lastOption.map(_.name).zip(rest).toMap
    def bound(params: List[(String, Atom)], sc: Scope): Expr =
      params match
        case (p, v: Atom.Var) :: more => bound(more, sc.bind(p, v))
        case (p, a) :: more           => this.bound(Rhs.Move(a), a.tpe)(v => bound((p, v) :: more, sc))
        case Nil                      => inPrelude.withValue(true)(fn.body.fold(k(Atom.UnitC))(expr(_, sc)(k)))
    bound(fn.params.map(_.name).zip(args), Scope(Map.empty, sigma, Map.empty, fields = left))

  /** `e` with what its literals decide done: a test of two positions, and the branch it chooses. */
  private def folded(e: Expr): Expr =
    e match
      case Expr.Let(x, rhs, b) =>
        rhs match
          case Rhs.Move(a: (Atom.IntC | Atom.StrC)) => folded(rename(b, Map(x -> a)))
          case Rhs.Prim(op @ (PrimOp.Eq | PrimOp.Lt), List(Atom.IntC(i, _), Atom.IntC(j, _))) =>
            folded(rename(b, Map(x -> Atom.BoolC(if op == PrimOp.Eq then i == j else i < j))))
          case Rhs.If(Atom.BoolC(c), yes, no) => folded(splice(if c then yes else no, x, b))
          case _                              => Expr.Let(x, rhs.mapBranches(folded), folded(b))
      case _ => e

  /** `text` followed by the one that `e` makes of others, each added in the order of the text and as soon as it is
    * there: concatenation is associative, and `x + rest` would copy a field once more for each field before it.
    */
  private def joined(e: Expr, text: Atom): Expr =
    val parts =
      Core.lets(e).collect { case (x, Rhs.Call("fx_str_concat", as, true)) => x -> as }.toMap[Atom, List[Atom]]
    def pieces(a: Atom): List[Atom] = parts.get(a).fold(List(a))(_.flatMap(pieces))
    def merged(as: List[Atom]): List[Atom] =
      as.foldRight(List.empty[Atom]) {
        case (Atom.StrC(""), rest)                => rest
        case (Atom.StrC(s), Atom.StrC(t) :: rest) => Atom.StrC(s + t) :: rest
        case (a, rest)                            => a :: rest
      }
    def made(e: Expr, later: Set[Atom], soFar: Atom, left: List[Atom]): Expr =
      (e, left) match
        case (_, a :: more) if !later(a) =>
          bound(Rhs.Call(RuntimeCalls.append, List(soFar, a), runtime = true), CType.Boxed)(made(e, later, _, more))
        case (Expr.Let(x, Rhs.Call(f, as, false), b), a :: more) if x == a && shownTo(f) =>
          Expr.Let(x, Rhs.Call(f, as :+ soFar, runtime = false), made(b, later - x, x, more))
        case (Expr.Let(x, _, b), _) if parts.contains(x) => made(b, later, soFar, left)
        case (Expr.Let(x, rhs, b), _)                    => Expr.Let(x, rhs, made(b, later - x, soFar, left))
        case _                                           => Expr.Ret(soFar)
    made(e, Core.lets(e).map(_._1).toSet, text, merged(rets(e).flatMap(pieces)))
