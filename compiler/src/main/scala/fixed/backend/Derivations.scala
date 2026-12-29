package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymbolId, Type}
import fixed.typer.FieldFolds.Lifted
import fixed.typer.Stdlib
import fixed.util.Span

/** The members that the prelude derives from the fields of a value (`spec/stdlib.md` Rule S4.7.e), for each type that a
  * program uses them at. The step is written out for each field, and what it calls for the fields left is the code of
  * these, so the member has no closure and no call that its body does not write. The elements of the built-in array are
  * its fields (Rule S4.7.f): the step is written out once, in a loop, and what it calls for those left is the next turn.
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
      val x = param("x", t)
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
        val (x, text) = (param("x", t), fresh("text", CType.Boxed))
        shownTo += member
        val body = if isArray(data) then shownElements(args, ws, x, text) else variants(data, args, x)(joined(_, text))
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
  private def named(data: SymbolId): Boolean =
    !isArray(data) && symbols.variantsOf(data).forall(v => symbols.fieldsOf(v.id).isEmpty)

  /** A parameter of a derived member, of type `t`. */
  private def param(name: String, t: Type): Atom.Var = typed(fresh(name, ctype(t, Span.NoSpan)), t, Span.NoSpan)

  private def isArray(data: SymbolId): Boolean = symbols.prelude.get("Array").contains(data)

  /** `text` followed by that of array `x`, of elements `args`: a variant `Array` with one field for each element. */
  private def shownElements(args: List[Type], ws: List[Atom.Var], x: Atom.Var, text: Atom): Expr =
    val by = Stdlib.derivations("Show" -> "show")
    val loop = derivedMember(symbols.prelude("Array"), args, "showTo.loop") { (loop, ws, t) =>
      val x = param("x", t)
      val (i, n, text) = (fresh("i", size), fresh("n", size), fresh("text", CType.Boxed))
      shownTo += loop
      val step = element(t, x, i) { v =>
        val rest = turn(loop, i, CType.Boxed)(j => ws ++ List(x, j, n))
        inPlace(by.step, args, List(i, Atom.StrC(""), v), Some(rest))(Expr.Ret(_))
      }
      val end = inPlace(by.end, Nil, Nil, None)(Expr.Ret(_))
      Fn(loop, ws ++ List(x, i, n, text), CType.Boxed, before(i, n)(joined(step, text), joined(end, text), CType.Boxed))
    }
    sized(x) { n =>
      val fields = bound(Rhs.Call(loop, ws ++ List(x, position(0), n), runtime = false), CType.Boxed)
      joined(folded(inPlace(by.variant, Nil, List(Atom.StrC("Array"), n), Some(fields))(Expr.Ret(_))), text)
    }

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
    if isArray(data) then ofElements(by, name, args, rt, sizesFirst = cap == "Eq")
    else
      pairwise(data, args, name, rt)(
        _.foldRight(inPlace(by.end, Nil, Nil, None)) { case (((t, x), (_, y)), rest) =>
          inPlace(by.step, List(t), List(x, y), Some(rest))
        }(Expr.Ret(_)),
        (i, j) => folded(inPlace(by.variant, Nil, List(i, j).map(position), None)(Expr.Ret(_)))
      )

  /** Member `name` of two arrays: the fold of the pairs of elements at the positions both have, then `end` for equal
    * sizes, else `variant` of the two sizes, so that an array is before one it begins. With `sizesFirst`, arrays of two
    * sizes have no element read: `variant` alone decides.
    */
  private def ofElements(by: Lifted, name: String, args: List[Type], rt: CType, sizesFirst: Boolean): String =
    def differ(i: Atom, j: Atom): Expr = folded(inPlace(by.variant, Nil, List(i, j), None)(Expr.Ret(_)))
    def pair(t: Type) =
      (
        param("a", t),
        param("b", t)
      )
    def same(m: Atom, n: Atom)(yes: Expr, no: Expr): Expr =
      bound(Rhs.Prim(PrimOp.Eq, List(m, n)), CType.Bool)(eq => result(Rhs.If(eq, yes, no), rt))
    val array = symbols.prelude("Array")
    val loop = derivedMember(array, args, s"$name.loop") { (loop, ws, t) =>
      val ((a, b), i) = (pair(t), fresh("i", size))
      val (both, m, n) = (fresh("both", size), fresh("m", size), fresh("n", size))
      val rest = turn(loop, i, rt)(j => ws ++ List(a, b, j, both, m, n))
      val step = element(t, a, i)(x =>
        element(t, b, i)(y => inPlace(by.step, args, List(x, y), Some(rest))(Expr.Ret(_)))
      )
      val over = same(m, n)(inPlace(by.end, Nil, Nil, None)(Expr.Ret(_)), differ(m, n))
      Fn(loop, ws ++ List(a, b, i, both, m, n), rt, before(i, both)(step, over, rt))
    }
    derivedMember(array, args, name) { (member, ws, t) =>
      val (a, b) = pair(t)
      def from(both: Atom, m: Atom, n: Atom): Expr =
        result(Rhs.Call(loop, ws ++ List(a, b, position(0), both, m, n), runtime = false), rt)
      val body = sized(a)(m =>
        sized(b)(n =>
          if sizesFirst then same(m, n)(from(m, m, n), differ(m, n))
          else
            bound(Rhs.Prim(PrimOp.Lt, List(m, n)), CType.Bool)(less =>
              bound(Rhs.If(less, Expr.Ret(m), Expr.Ret(n)), size)(from(_, m, n))
            )
        )
      )
      Fn(member, ws ++ List(a, b), rt, body)
    }

  /** The type of a position and of a size. */
  private val size = CType.Int(64, signed = false)

  private def sized(array: Atom): K => Expr = bound(Rhs.Call("fx_array_len", List(array), runtime = true), size)

  /** The next turn of `loop` after the one at `i`, with the arguments that `args` gives for its position. */
  private def turn(loop: String, i: Atom, rt: CType)(args: Atom => List[Atom]): K => Expr = k =>
    bound(Rhs.Prim(PrimOp.Add, List(i, position(1))), size)(j =>
      bound(Rhs.Call(loop, args(j), runtime = false), rt)(k)
    )

  /** `yes` where `i` is below `n`, else `no`. */
  private def before(i: Atom, n: Atom)(yes: Expr, no: Expr, rt: CType): Expr =
    bound(Rhs.Prim(PrimOp.Lt, List(i, n)), CType.Bool)(in => result(Rhs.If(in, yes, no), rt))

  /** `k` with the element of `array`, of type `t`, at `i`, a position it has; `B005` where the array does not hold such
    * an element.
    */
  private def element(t: Type, array: Atom, i: Atom)(k: K): Expr =
    arrayAccess(t, Span.NoSpan).fold(k(Atom.UnitC)) { access =>
      bound(access.call("get", List(array, i)), ctype(arrayElement(t).get, Span.NoSpan))(k)
    }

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
    * there: concatenation is associative, and `x + rest` would copy a field once more for each field before it. Where a
    * test decides which text it is, each branch adds its own.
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
        case (Expr.Let(x, Rhs.If(c, yes, no), Expr.Ret(y)), List(z)) if x == y && y == z =>
          Expr.Let(x, Rhs.If(c, joined(yes, soFar), joined(no, soFar)), Expr.Ret(x))
        case (Expr.Let(x, _, b), _) if parts.contains(x) => made(b, later, soFar, left)
        case (Expr.Let(x, rhs, b), _)                    => Expr.Let(x, rhs, made(b, later - x, soFar, left))
        case _                                           => Expr.Ret(soFar)
    made(e, Core.lets(e).map(_._1).toSet, text, merged(FipHeap.tails(e).flatMap(pieces)))
