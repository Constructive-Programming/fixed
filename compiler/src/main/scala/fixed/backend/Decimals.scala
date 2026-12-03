package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymbolId, Type, render}
import fixed.util.Span

/** The members of `Decimal` on the prelude's `BigDecimal`, which the compiler provides
  * (`spec/stdlib.md` §4.15) through the runtime's decimal register (`fx_dec_…`): a value goes out
  * by [[decimalLoad]] and comes back by [[decimalBuilt]]. `show` is the runtime's canonical text of
  * the value, the other instance members and `compare` read that text, and `fromU64` and `fromF64`
  * parse the text `show` gives the number. `Eq` is derived.
  * ponytail: every member but `show` and the static ones shows its receiver first, an allocation
  * per call; read the register directly if decimals get hot.
  */
private[backend] trait Decimals:
  this: Lower =>

  private lazy val bigDecimal: Option[SymbolId] = symbols.prelude.get("BigDecimal")

  /** Whether `data` is the prelude's `BigDecimal`. */
  protected def isDecimal(data: SymbolId): Boolean = bigDecimal.contains(data)

  private def decimalType: Type = Type.TypeRef(bigDecimal.get, Nil)

  private def tagOf(variant: String): Int = symbols.variantsOf(bigDecimal.get).indexWhere(_.name == variant)

  /** The type of a `Large`'s digits: the representation of its field, a list. */
  private def digitsType: Type =
    fieldTypes(bigDecimal.get, Nil, symbols.variantsOf(bigDecimal.get).toList(tagOf("Large")).id)(1)

  private val (int32, int64) = (CType.Int(32, signed = true), CType.Int(64, signed = true))

  /** A call of runtime function `f` (of the generated one where not `runtime`), its result of Core
    * type `t` bound for `k`.
    */
  private def rt(f: String, args: List[Atom], t: CType, runtime: Boolean = true)(k: Atom.Var => Expr): Expr =
    val x = fresh("dec", t)
    Expr.Let(x, Rhs.Call(f, args, runtime), k(x))

  /** A parameter of type `BigDecimal`. */
  private def decimalParam(name: String): Atom.Var =
    typed(fresh(name, ctype(decimalType, Span.NoSpan)), decimalType, Span.NoSpan)

  /** `yes` where `op` holds of `a` and `b`, else `no`; both of Core type `rt`. */
  private def branch(op: PrimOp, a: Atom, b: Atom, rt: CType): (Expr, Expr) => Expr = (yes, no) =>
    val t = fresh("t", CType.Bool)
    Expr.Let(t, Rhs.Prim(op, List(a, b)), result(Rhs.If(t, yes, no), rt))

  /** Whether the result of a static call `t` is, or holds, a `BigDecimal`. */
  private def holdsDecimal(t: Type): Boolean =
    dataOf(t).exists((d, args) => isDecimal(d) || args.exists(a => dataOf(a).exists((x, _) => isDecimal(x))))

  /** `Decimal`'s static members on `BigDecimal`, where `s` calls one: `BigDecimal.parse(text)`, or
    * `Decimal.fromU64(n)` where the representation is `BigDecimal`.
    */
  protected def decimalStatic(s: Trees.StaticCall, sc: Scope)(k: K): Option[Expr] =
    val owner = globals.get(s.qualifier)

    /** Through a bound, the type the qualifier names here: `D.parse(s)` in a clone at `BigDecimal`. */
    val at = unit.typing.flatMap(_.staticSelf(s)).map(t => typeAt(t, sc))
    val ours = owner.exists(o => isDecimal(o) || symbols.prelude.get("Decimal").contains(o)) ||
      at.flatMap(dataOf).exists((d, _) => isDecimal(d))
    Option.when(ours && holdsDecimal(typeOf(s, sc)))((s.method, s.args.getOrElse(Nil))).collect {
      case ("fromI64", List(n)) => expr(n, sc)(v => bind(Rhs.Con(tagOf("SimpleInt"), List(v)), s, sc)(k))
      case ("fromU64", List(n)) =>
        expr(n, sc)(v =>
          textOf("fx_show_u64", v)(t =>
            rt("fx_dec_parse", List(t), CType.Unit)(_ =>
              bind(Rhs.Call(decimalBuilt, Nil, runtime = false), s, sc)(k)
            )
          )
        )
      case ("fromF64", List(x)) =>
        expr(x, sc)(v => textOf("fx_show_f64", v)(parsedDecimal(s, sc, someOrNone)(_)(k)))
      case ("parse", List(text)) => expr(text, sc)(parsedDecimal(s, sc, Variants("ok", "err", Some(parseError)))(_)(k))
    }

  private def textOf(f: String, v: Atom)(k: Atom.Var => Expr): Expr = rt(f, List(v), CType.Boxed)(k)

  /** The variants of the `Optional` or `Result` a member returns: `yes` holds the value, `no` the
    * error `error` builds, if any.
    */
  private case class Variants(yes: String, no: String, error: Option[K => Expr] = None)

  private val someOrNone = Variants("some", "none")

  /** `call`'s `Optional` or `Result` of the decimal the runtime reads from `text`: the `yes` variant
    * of it where the text is a number, else the `no` one.
    */
  private def parsedDecimal(call: fixed.ast.Tree, sc: Scope, variants: Variants): Atom => K => Expr = text =>
    k =>
      rt("fx_dec_parse", List(text), CType.Unit)(_ =>
        outcome(call, sc, variants)(made =>
          rt(decimalBuilt, Nil, ctype(decimalType, Span.NoSpan), runtime = false)(made)
        )(k)
      )

  /** `k` given `call`'s `Optional` or `Result`: where the runtime's last read succeeded
    * (`fx_parse_ok`), the `yes` variant of the value `value` builds, else the `no` one.
    */
  private def outcome(call: fixed.ast.Tree, sc: Scope, variants: Variants)(value: K => Expr): K => Expr = k =>
    val Variants(yes, no, error) = variants
    val result = typeOf(call, sc)
    val ct = ctype(result, call.span)
    val tag = (c: String) => capOf(call).flatMap(capVariant(_, c, result)).getOrElse(0)
    val built = (variant: String) =>
      (fields: List[Atom]) => { val r = fresh("r", ct); Expr.Let(r, Rhs.Con(tag(variant), fields), Expr.Ret(r)) }
    rt("fx_parse_ok", Nil, CType.Bool) { ok =>
      val failed = error.fold(built(no)(Nil))(_(e => built(no)(List(e))))
      bind(Rhs.If(ok, value(v => built(yes)(List(v))), failed), call, sc)(k)
    }

  /** The arguments of `fx_parse_int` for a 64-bit integer of `text`: an integer that fits 64 bits
    * has at most 20 digits, so its canonical text is its digits (Rule S4.15.c), and any other is not.
    */
  private def integer(text: Atom, signed: Boolean): List[Atom] =
    List(text, Atom.IntC(64, int32), Atom.IntC(if signed then 1 else 0, int32))

  /** `Decimal`'s instance member `name` on a `BigDecimal` receiver, read from its canonical text. */
  protected def decimalMember(m: Trees.MethodCall, name: String, sc: Scope)(k: K): Expr =
    def optional(f: String, args: List[Atom], t: CType, to: CType): Expr =
      rt(f, args, t)(raw =>
        outcome(m, sc, someOrNone)(made =>
          if t == to then made(raw)
          else { val v = fresh("v", to); Expr.Let(v, Rhs.Prim(PrimOp.Convert, List(raw)), made(v)) }
        )(k)
      )
    expr(m.receiver, sc)(r =>
      rt(decimalShow, List(r), CType.Boxed, runtime = false)(text =>
        name match
          case "isInteger" => bind(Rhs.Call("fx_dec_is_integer", List(text), runtime = true), m, sc)(k)
          case "toF64"     => optional("fx_parse_f64", List(text), CType.Float(64), CType.Float(64))
          case "toI64"     => optional("fx_parse_int", integer(text, signed = true), int64, int64)
          case _ => optional("fx_parse_int", integer(text, signed = false), int64, CType.Int(64, signed = false))
      )
    )

  /** The canonical text of a `BigDecimal` (`spec/stdlib.md` §4.15): `show`. */
  protected def decimalShow: String =
    instance("BigDecimal.show") {
      val x = decimalParam("x")
      Fn(
        "BigDecimal.show",
        List(x),
        CType.Boxed,
        rt(decimalLoad, List(x), CType.Unit, runtime = false)(_ => rt("fx_dec_show", Nil, CType.Boxed)(Expr.Ret(_)))
      )
    }

  /** `compare` by value: the runtime's order of the two canonical texts, as the prelude's `Order`. */
  protected def decimalCompare: String =
    instance("BigDecimal.compare") {
      val (a, b) = (decimalParam("a"), decimalParam("b"))
      val body = rt(decimalShow, List(a), CType.Boxed, runtime = false)(ta =>
        rt(decimalShow, List(b), CType.Boxed, runtime = false)(tb =>
          rt("fx_dec_compare", List(ta, tb), int32) { c =>
            val (zero, ret) = (Atom.IntC(0, int32), (v: String) => order(v)(Expr.Ret(_)))
            val test = (op: PrimOp) => branch(op, c, zero, orderType)
            test(PrimOp.Lt)(ret("Less"), test(PrimOp.Eq)(ret("Equal"), ret("Greater")))
          }
        )
      )
      Fn("BigDecimal.compare", List(a, b), orderType, body)
    }

  /** Put a `BigDecimal` in the runtime's register: its variant's fields, a `Large`'s digits one by one. */
  private def decimalLoad: String =
    instance("BigDecimal.load") {
      val x = decimalParam("x")
      val unit = (f: String, as: List[Atom]) => rt(f, as, CType.Unit)(_ => Expr.Ret(Atom.UnitC))
      val branches = perVariant(bigDecimal.get, Nil, x, Span.NoSpan) { (tag, fields) =>
        val vs = fields.map(_._2)
        if tag == tagOf("SimpleInt") then unit("fx_dec_load_int", vs)
        else if tag == tagOf("Split") then unit("fx_dec_load_split", vs)
        else
          rt("fx_dec_load_large", List(vs(0), vs(2)), CType.Unit)(_ =>
            rt(digitsOut, List(vs(1)), CType.Unit, runtime = false)(Expr.Ret(_))
          )
      }
      Fn("BigDecimal.load", List(x), CType.Unit, switch(x, branches, CType.Unit))
    }

  /** The list of a `Large`'s digits: its data type and arguments, its cons variant's tag and tail
    * field, and its nil variant's tag; a representation that is not list-shaped is a problem (`B005`).
    */
  private lazy val digitsList: Option[(SymbolId, List[Type], Int, Int, Int)] =
    dataOf(digitsType).filter((d, _) => listShaped(d)).flatMap { (d, args) =>
      val variants = symbols.variantsOf(d).toList
      val (cons, nil) = (
        variants.indexWhere(v => symbols.fieldsOf(v.id).nonEmpty),
        variants.indexWhere(v => symbols.fieldsOf(v.id).isEmpty)
      )
      Option.when(cons >= 0 && nil >= 0)((d, args, cons, recursiveField(d, cons), nil))
    }.orElse { report(s"the digits of a BigDecimal as ${symbols.render(digitsType)}"); None }

  /** Push each digit of a list to the register, first to last. */
  private def digitsOut: String =
    instance("BigDecimal.digitsOut") {
      val ds = typed(fresh("ds", ctype(digitsType, Span.NoSpan)), digitsType, Span.NoSpan)
      val body = digitsList.fold(Expr.Ret(Atom.UnitC): Expr) { (list, args, _, tail, _) =>
        val branches = perVariant(list, args, ds, Span.NoSpan) { (_, fields) =>
          if fields.isEmpty then Expr.Ret(Atom.UnitC)
          else
            rt("fx_dec_push", List(fields(1 - tail)._2), CType.Unit)(_ =>
              rt("BigDecimal.digitsOut", List(fields(tail)._2), CType.Unit, runtime = false)(Expr.Ret(_))
            )
        }
        switch(ds, branches, CType.Unit)
      }
      Fn("BigDecimal.digitsOut", List(ds), CType.Unit, body)
    }

  /** The `BigDecimal` of the register's value, in the variant that holds it (`fx_dec_kind`). */
  private def decimalBuilt: String =
    instance("BigDecimal.built") {
      val ct = ctype(decimalType, Span.NoSpan)
      def con(variant: String, fields: List[Atom]): Expr =
        val r = typed(fresh("r", ct), decimalType, Span.NoSpan)
        Expr.Let(r, Rhs.Con(tagOf(variant), fields), Expr.Ret(r))
      def large: Expr =
        rt("fx_dec_negative", Nil, CType.Bool)(n =>
          rt("fx_dec_exponent", Nil, int64)(e =>
            rt("fx_dec_count", Nil, int64)(count =>
              emptyDigits(z =>
                rt(digitsIn, List(count, z), ctype(digitsType, Span.NoSpan), runtime = false)(ds =>
                  con("Large", List(n, ds, e))
                )
              )
            )
          )
        )
      val body = rt("fx_dec_kind", Nil, int32) { kind =>
        def when(tag: Int, yes: Expr, no: Expr): Expr = branch(PrimOp.Eq, kind, Atom.IntC(tag, int32), ct)(yes, no)
        val simple = rt("fx_dec_value", Nil, int64)(v => con("SimpleInt", List(v)))
        val split =
          rt("fx_dec_value", Nil, int64)(c =>
            rt("fx_dec_exponent", Nil, int64) { e =>
              val e32 = fresh("e", int32)
              Expr.Let(e32, Rhs.Prim(PrimOp.Convert, List(e)), con("Split", List(c, e32)))
            }
          )
        when(0, simple, when(1, split, large))
      }
      Fn("BigDecimal.built", Nil, ct, body)
    }

  /** The empty list of digits. */
  private def emptyDigits(k: Atom.Var => Expr): Expr =
    val nil = digitsList.fold(0)(_._5)
    val z = typed(fresh("nil", ctype(digitsType, Span.NoSpan)), digitsType, Span.NoSpan)
    Expr.Let(z, Rhs.Con(nil, Nil), k(z))

  /** The register's digits before index `i` consed in front of `acc`, from the last one back. */
  private def digitsIn: String =
    instance("BigDecimal.digitsIn") {
      val lt = ctype(digitsType, Span.NoSpan)
      val (i, acc) = (fresh("i", int64), typed(fresh("acc", lt), digitsType, Span.NoSpan))
      val j = fresh("j", int64)
      val (cons, tail) = digitsList.fold((0, 1))(l => (l._3, l._4))
      val step = Expr.Let(
        j,
        Rhs.Prim(PrimOp.Sub, List(i, Atom.IntC(1, int64))),
        rt("fx_dec_digit", List(j), CType.Int(8, signed = false)) { d =>
          val cell = typed(fresh("cell", lt), digitsType, Span.NoSpan)
          val fields = if tail == 1 then List(d, acc) else List(acc, d)
          Expr.Let(
            cell,
            Rhs.Con(cons, fields),
            rt("BigDecimal.digitsIn", List(j, cell), lt, runtime = false)(Expr.Ret(_))
          )
        }
      )
      Fn("BigDecimal.digitsIn", List(i, acc), lt, branch(PrimOp.Eq, i, Atom.IntC(0, int64), lt)(Expr.Ret(acc), step))
    }
