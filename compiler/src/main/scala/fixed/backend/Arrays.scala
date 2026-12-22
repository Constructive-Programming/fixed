package fixed.backend

import scala.collection.mutable

import fixed.ast.Trees
import fixed.core.{render, Type}
import fixed.util.Span

/** The built-in packed array (`docs/plans/phase-5.1-numeric-arrays.md` §4.2): `Array of A` for an integer or float
  * `A`, an `fx_array` cell of the runtime whose elements are packed at their width. Reads borrow the cell
  * ([[RuntimeCalls.borrows]]); `set` consumes it and writes in place when its count is 1. `at` and `set` past the end
  * abort with `OutOfBounds` (Rule S4.16.b) at the call's position; `tabulate` is a generated loop. `u16Le` and `f32Le`
  * (Rule S4.16.d) read the storage at a byte offset. The cell is the string cell, so an `Array of u8` is `Bytes`.
  */
private[backend] trait Arrays:
  this: Lower =>

  /** Each array type lowered, by name, with its cell's layout: what `--explain-memory` reports for it ([[immediates]]). */
  protected val arrayLayouts = mutable.LinkedHashMap.empty[String, String]

  /** The element type of `t`, where `t` is `Array of A`. */
  protected def arrayElement(t: Type): Option[Type] = t match
    case Type.TypeRef(id, List(a)) if symbols.prelude.get("Array").contains(id) => Some(a)
    case _                                                                      => None

  /** The runtime's name for the element type of array type `t` and the element's width in bytes, or `B005` for an
    * element the array does not hold (`bool`, `char`, a counted value).
    */
  protected def arrayAccess(t: Type, span: Span): Option[(String, Int)] =
    arrayElement(t).flatMap { e =>
      val access = ctype(e, span) match
        case CType.Int(b, _) if Set(8, 16, 32, 64)(b) => Some((b.toString, b / 8))
        case CType.Float(b)                           => Some((s"f$b", b / 8))
        case _                                        => None
      access match
        case Some((_, w)) =>
          arrayLayouts(symbols.render(t)) =
            s"header 16 bytes, len at 16, packed data at offset 24, element width $w from the element type"
        case None =>
          problems += problem(fixed.util.DiagCode.B005, span, s"`Array of ${symbols.render(e)}` is not supported yet")
      access
    }

  /** `m`, a member of `RandomAccess` or `Updating` on an array of type `t`, if `name` is one. */
  protected def arrayMember(m: Trees.MethodCall, t: Type, name: String, sc: Scope)(k: K): Option[Expr] =
    lazy val at = Atom.StrC(position(m.span))
    def runtime(f: String, as: List[Atom]) = bind(Rhs.Call(f, as, runtime = true), m, sc)(k)
    val args = m.args.getOrElse(Nil)
    arrayAccess(t, m.span).flatMap { (sfx, width) =>
      (name, args) match
        case ("size", Nil)                     => Some(expr(m.receiver, sc)(r => runtime("fx_array_len", List(r))))
        case ("at", List(i)) if inRange(m, sc) =>
          Some(expr(m.receiver, sc)(r => expr(i, sc)(iv => runtime(s"fx_array_get_$sfx", List(r, iv)))))
        case ("at", List(i)) =>
          Some(expr(m.receiver, sc)(r => expr(i, sc)(iv => runtime(s"fx_array_at_$sfx", List(r, iv, outOfBounds, at)))))
        case ("set", List(i, v)) =>
          Some(expr(m.receiver, sc)(r =>
            expr(i, sc)(iv => expr(v, sc)(vv => runtime(s"fx_array_set_$sfx", List(r, iv, vv, outOfBounds, at))))
          ))
        case ("get", List(i)) => Some(expr(m.receiver, sc)(r => expr(i, sc)(iv => arrayGet(m, r, iv, sfx, sc)(k))))
        case (le @ ("u16Le" | "f32Le"), List(i)) =>
          val f = if le == "u16Le" then "fx_array_u16le" else "fx_array_f32le"
          Some(expr(m.receiver, sc)(r =>
            expr(i, sc)(iv => runtime(f, List(r, iv, Atom.IntC(width, CType.Int(64, signed = true)), outOfBounds, at)))
          ))
        case _ => None
    }

  /** Whether read `m` needs no test: the prover showed its index in range, and the calls the proof relies on build the
    * built-in array here (`spec/stdlib.md` Rule S4.16.e).
    */
  private def inRange(m: Trees.MethodCall, sc: Scope): Boolean =
    unit.typing.flatMap(_.types.inRangeOf(m)).exists(_.forall(c => arrayElement(typeOf(c, sc)).isDefined))

  /** `get(i)`: `some` of the element where `i` is below the size, else `none`, built with the constructors the
    * result's representation maps them to.
    */
  private def arrayGet(m: Trees.MethodCall, r: Atom, i: Atom, sfx: String, sc: Scope)(k: K): Expr =
    val result = typeOf(m, sc)
    val optional = capOf(m).orElse(symbols.prelude.get("Optional"))
    (optional.flatMap(capVariant(_, "some", result)), optional.flatMap(capVariant(_, "none", result))) match
      case (Some(some), Some(none)) =>
        val rt = ctype(result, m.span)
        val elem = arrayElement(typeOf(m.receiver, sc)).fold(CType.Unit)(ctype(_, m.span))
        val (len, in, v, yes, no) =
          (fresh("len", i.tpe), fresh("in", CType.Bool), fresh("elem", elem), fresh("some", rt), fresh("none", rt))
        Expr.Let(
          len,
          Rhs.Call("fx_array_len", List(r), runtime = true),
          Expr.Let(
            in,
            Rhs.Prim(PrimOp.Lt, List(i, len)),
            bind(
              Rhs.If(
                in,
                Expr.Let(
                  v,
                  Rhs.Call(s"fx_array_get_$sfx", List(r, i), runtime = true),
                  Expr.Let(yes, Rhs.Con(some, List(v)), Expr.Ret(yes))
                ),
                Expr.Let(no, Rhs.Con(none, Nil), Expr.Ret(no))
              ),
              m,
              sc
            )(k)
          )
        )
      case _ => unsupported(m.span, s"`get` on ${symbols.render(typeOf(m.receiver, sc))} with this result", k)

  /** `Updating.tabulate(n, f)` at array type `t`: a fresh array of `n` elements, then a loop (a self call in tail
    * position, a jump) that stores `f(i)` at each `i` in place.
    */
  protected def arrayTabulate(s: Trees.StaticCall, t: Type, sc: Scope)(k: K): Expr =
    arrayAccess(t, s.span) match
      case None               => unsupported(s.span, s"`${s.qualifier}.${s.method}` at ${symbols.render(t)}", k)
      case Some((sfx, width)) =>
        val elem = arrayElement(t).fold(CType.Unit)(ctype(_, s.span))
        val u64 = CType.Int(64, signed = false)
        val name = s"${symbols.render(t)}.tabulate"
        val loop = s"${symbols.render(t)}.tabulateLoop"
        instance(loop) {
          val (a, i, n, f) = (fresh("a", CType.Boxed), fresh("i", u64), fresh("n", u64), fresh("f", CType.Boxed))
          val (done, v, put, next) =
            (fresh("done", CType.Bool), fresh("v", elem), fresh("put", CType.Unit), fresh("i", u64))
          val step = Expr.Let(
            v,
            Rhs.CallClosure(f, List(i)),
            Expr.Let(
              put,
              Rhs.Call(s"fx_array_put_$sfx", List(a, i, v), runtime = true),
              Expr.Let(
                next,
                Rhs.Prim(PrimOp.Add, List(i, Atom.IntC(1, u64))),
                result(Rhs.Call(loop, List(a, next, n, f), runtime = false), CType.Boxed)
              )
            )
          )
          val body =
            Expr.Let(done, Rhs.Prim(PrimOp.Ge, List(i, n)), result(Rhs.If(done, Expr.Ret(a), step), CType.Boxed))
          Fn(loop, List(a, i, n, f), CType.Boxed, body)
        }
        instance(name) {
          val (n, f, a) = (fresh("n", u64), fresh("f", CType.Boxed), fresh("a", CType.Boxed))
          val fill = result(Rhs.Call(loop, List(a, Atom.IntC(0, u64), n, f), runtime = false), CType.Boxed)
          val alloc = Rhs.Call("fx_array_new", List(n, Atom.IntC(width, CType.Int(64, signed = true))), runtime = true)
          Fn(name, List(n, f), CType.Boxed, Expr.Let(a, alloc, fill))
        }
        all(s.args.getOrElse(Nil), sc)(as => bind(Rhs.Call(name, as, runtime = false), s, sc)(k))

  /** The failure id of `OutOfBounds`. */
  private def outOfBounds: Atom = effectId(symbols.prelude("OutOfBounds"))

private[backend] object Arrays:

  /** The capabilities whose members [[Arrays.arrayMember]] lowers on an array: positional access and `LittleEndian`.
    * `Sequencing`, `Eq`, `Ord` and `Clone` on an `Array of u8` are a byte string's (`Satisfied.isBytesType`).
    */
  val positional: Set[String] = Set("Indexed", "Sized", "DenseIndexed", "RandomAccess", "Updating", "LittleEndian")

  /** The array's runtime functions that borrow the array: they neither keep nor release it. */
  def borrows(f: String): Boolean =
    f == "fx_array_len" || f.startsWith("fx_array_get_") || f.startsWith("fx_array_put_") ||
      f.startsWith("fx_array_at_") || f == "fx_array_u16le" || f == "fx_array_f32le"

  /** The array's runtime functions that may record an `OutOfBounds` abort. */
  def aborts(f: String): Boolean =
    f.startsWith("fx_array_at_") || f.startsWith("fx_array_set_") || f == "fx_array_u16le" || f == "fx_array_f32le"

  /** Element suffixes of the runtime's access functions. */
  val suffixes: List[String] = List("8", "16", "32", "64", "f32", "f64")
