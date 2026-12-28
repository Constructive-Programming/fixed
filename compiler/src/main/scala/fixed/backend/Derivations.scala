package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymbolId, Type}
import fixed.typer.Stdlib

/** The members that the prelude derives from the fields of a value (`spec/stdlib.md` Rule S4.7.e), for each type that a
  * program uses them at. The step is written out for each field, and what it calls for the fields left is the code of
  * these, so the member has no closure and no call that its body does not write.
  */
private[backend] trait Derivations:
  this: Lower =>

  /** The derived `show` of `data` at `args`; that of `BigDecimal` is the compiler's (`Decimals`).
    * ponytail: each concatenation copies the string so far, quadratic in the size of the value; collect the parts and
    * join them once if large values are shown.
    */
  protected def derivedShow(data: SymbolId, args: List[Type]): String =
    if isDecimal(data) then decimalShow
    else
      val by = Stdlib.derivations("Show" -> "show")
      unary(data, args, "show") { (tag, loaded) =>
        val variant = symbols.variantsOf(data).toList(tag)
        val names = symbols.fieldsOf(variant.id).map(_.name)
        val fields = loaded.zip(names).zipWithIndex.foldRight(inPlace(by.end, Nil, Nil, None)) {
          case ((((t, x), name), i), rest) =>
            inPlace(by.step, List(t), List(position(i), Atom.StrC(name), x), Some(rest))
        }
        val of = List(Atom.StrC(variant.name), position(loaded.size))
        joined(folded(inPlace(by.variant, Nil, of, Some(fields))(Expr.Ret(_))))
      }

  /** The derived `==` of `data` at `args`. */
  protected def derivedEq(data: SymbolId, args: List[Type]): String =
    ofPairs("Eq", "eq", data, args, CType.Bool)

  /** The derived `compare`, which gives the prelude's `Order`; that of `BigDecimal` compares by value (`Decimals`). */
  protected def derivedCompare(data: SymbolId, args: List[Type]): String =
    if isDecimal(data) then decimalCompare else ofPairs("Ord", "compare", data, args, orderType)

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

  /** `e`, which makes one text of others, with its concatenations in the order of the text, each as soon as what it adds
    * is there: concatenation is associative, and `x + rest` would copy a field once more for each field before it.
    */
  private def joined(e: Expr): Expr =
    val parts = Core.lets(e).collect { case (x, Rhs.Call(`concat`, as, true)) => x -> as }.toMap[Atom, List[Atom]]
    def text(a: Atom): List[Atom] = parts.get(a).fold(List(a))(_.flatMap(text))
    def merged(as: List[Atom]): List[Atom] =
      as.foldRight(List.empty[Atom]) {
        case (Atom.StrC(""), rest)                => rest
        case (Atom.StrC(s), Atom.StrC(t) :: rest) => Atom.StrC(s + t) :: rest
        case (a, rest)                            => a :: rest
      }
    def made(e: Expr, later: Set[Atom], soFar: Atom, left: List[Atom]): Expr =
      (e, left) match
        case (_, a :: more) if !later(a) =>
          bound(Rhs.Call(concat, List(soFar, a), runtime = true), CType.Boxed)(made(e, later, _, more))
        case (Expr.Let(x, _, b), _) if parts.contains(x) => made(b, later, soFar, left)
        case (Expr.Let(x, rhs, b), _)                    => Expr.Let(x, rhs, made(b, later - x, soFar, left))
        case _                                           => Expr.Ret(soFar)
    merged(rets(e).flatMap(text)) match
      case first :: more => made(e, Core.lets(e).map(_._1).toSet, first, more)
      case Nil           => e

  private val concat = "fx_str_concat"
