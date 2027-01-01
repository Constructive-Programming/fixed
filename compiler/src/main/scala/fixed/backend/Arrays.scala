package fixed.backend

import scala.collection.mutable

import fixed.ast.Trees
import fixed.core.{Type, render}
import fixed.source.Span

/** The built-in packed array (`docs/plans/phase-5.1-numeric-arrays.md` §4.2): `Array of A` for an immediate `A` that
  * is no resource, an `fx_array` cell of the runtime whose elements are packed at their width. Reads borrow the cell
  * ([[RuntimeCalls]]); `set` consumes it and writes in place when its count is 1, with no test, since the typer
  * proved its index (Rule S4.16.c); an `at` not proved in range is the prelude's body, lowered at the call ([[Satisfied.bodyInPlace]]); `tabulate` is a generated loop. `u16Le` and `f32Le`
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

  /** An array copies what `at` reads and releases no element. */
  private lazy val singular = fixed.qtt.Ownership.ownershipTracked(symbols, represent(_))

  /** The runtime's name for the element type of array type `t` and what says how an element lies in the cell, or `B005`
    * for a resource, which the array does not hold. Where the layout of the element is not known here, a baseline
    * version reads and writes it in a slot, as its witness says (`spec/compilation_model.md` Rule CM3.6).
    */
  protected def arrayAccess(t: Type, span: Span): Option[Access] =
    arrayElement(t).flatMap { e =>
      val access = ctype(e, span) match
        case _ if singular(e) => None
        case CType.Slot(w)    => Some(Access(Arrays.slot, Left(Atom.Var(w, CType.Witness))))
        case known            => Arrays.access(known).map((sfx, width) => Access(sfx, Right(width)))
      access match
        case Some(Access(_, width)) =>
          arrayLayouts(symbols.render(t)) = "header 16 bytes, len at 16, packed data at offset 24, element width " +
            width.fold(
              _ => "given by the element's witness",
              n => s"${n & 255} from the element type${if n < 256 then "" else ", with references"}"
            )
        case None =>
          problems +=
            problem(fixed.diagnostics.DiagCode.B005, span, s"`Array of ${symbols.render(e)}` is not supported yet")
      access
    }

  /** `t`, a data type at known arguments, holds in a field an array of an element the array does not hold: `B005`. The
    * generic code of the type would build it unseen.
    */
  protected def arrayFields(t: Type, span: Span): Unit =
    for
      (data, args) <- dataOf(t).toList if args.nonEmpty
      v <- symbols.variantsOf(data)
      f <- fieldTypes(data, args, v.id)
      if arrayElement(f).isDefined
    do arrayAccess(f, span)

  /** The access functions' suffix, and what an element is ([[Arrays.element]]) or the witness that gives it. */
  final protected case class Access(sfx: String, width: Either[Atom.Var, Int]):

    /** Whether an element is known to hold no reference. */
    def plain: Boolean = width.exists(_ < 256)

    /** `k` with what an element is. */
    def sized(k: Atom => Expr): Expr =
      width.fold(
        w =>
          val sz = fresh("sz", i64)
          Expr.Let(sz, Rhs.Call(Arrays.Element, List(w), runtime = true), k(sz))
        ,
        n => k(Atom.IntC(n, i64))
      )

    /** The call of access function `f` with `as`, then the witness if the function takes it. */
    def call(f: String, as: List[Atom]): Rhs =
      Rhs.Call(s"fx_array_${f}_$sfx", as ++ width.left.toOption, runtime = true)

  private val i64 = CType.Int(64, signed = true)

  /** `m`, a member of `RandomAccess` or `Updating` on an array of type `t`, if `name` is one. */
  protected def arrayMember(m: Trees.MethodCall, t: Type, name: String, sc: Scope)(k: K): Option[Expr] =
    lazy val at = Atom.StrC(position(m.span))
    def runtime(f: String, as: List[Atom]) = bind(Rhs.Call(f, as, runtime = true), m, sc)(k)
    val args = m.args.getOrElse(Nil)
    arrayAccess(t, m.span).flatMap { access =>
      def element(f: String, as: List[Atom]) = bind(access.call(f, as), m, sc)(k)
      def indexed(i: fixed.ast.Tree)(use: (Atom, Atom) => Expr) =
        Some(expr(m.receiver, sc)(r => expr(i, sc)(use(r, _))))
      (name, args) match
        case ("size", Nil)                     => Some(expr(m.receiver, sc)(r => runtime("fx_array_len", List(r))))
        case ("at", List(i)) if inRange(m, sc) => indexed(i)((r, iv) => element("get", List(r, iv)))
        case ("set", List(i, v))               =>
          indexed(i)((r, iv) => expr(v, sc)(vv => arrayPut(r, iv, vv, access, m.span)(k)))
        case ("get", List(i))                    => indexed(i)(arrayGet(m, _, _, access, sc)(k))
        case (le @ ("u16Le" | "f32Le"), List(i)) =>
          val f = le.toLowerCase
          if inRange(m, sc) && access.plain then indexed(i)((r, iv) => runtime(s"fx_array_get_$f", List(r, iv)))
          else indexed(i)((r, iv) => access.sized(w => littleEndian(f, r, iv, w, at)(bind(_, m, sc)(k))))
        case _ => None
    }

  /** The value of `f` at byte `i` of `r`, whose elements are `element`, or an `OutOfBounds` abort at `pos` where its
    * last byte is past the storage.
    */
  private def littleEndian(f: String, r: Atom, i: Atom, element: Atom, pos: Atom)(k: Rhs => Expr): Expr =
    val (value, size) = if f == "u16le" then (CType.Int(16, signed = false), 2) else (CType.Float(32), 4)
    val (bytes, end) = (fresh("bytes", i.tpe), fresh("end", i.tpe))
    val (in, v, abort) = (fresh("in", CType.Bool), fresh("v", value), fresh("abort", CType.Unit))
    val read = Expr.Let(v, Rhs.Call(s"fx_array_get_$f", List(r, i), runtime = true), Expr.Ret(v))
    val failed = Rhs.Call("fx_abort_arith", List(outOfBounds, Atom.IntC(2, CType.Int(32, signed = true)), pos), true)
    List(
      bytes -> Rhs.Call(Arrays.Storage, List(r, element), runtime = true),
      end -> Rhs.Prim(PrimOp.Saturating(PrimOp.Sub, ""), List(bytes, Atom.IntC(size - 1, i.tpe))),
      in -> Rhs.Prim(PrimOp.Lt, List(i, end))
    ).foldRight(k(Rhs.If(in, read, Expr.Let(abort, failed, Expr.Ret(Atom.UnitC)))))((l, b) => Expr.Let(l._1, l._2, b))

  /** `a`, consumed, with `v` at `i`, which the typer proved in range: written in place where `a` is held alone. */
  private def arrayPut(a: Atom, i: Atom, v: Atom, access: Access, span: Span)(k: Atom => Expr): Expr =
    val (own, put) = (fresh("own", CType.Boxed), fresh("put", CType.Unit))
    List(own, put).foreach(x => spans(x.name) = span)
    access.sized(w =>
      Expr.Let(
        own,
        Rhs.Call(Arrays.Own, List(a, w), runtime = true),
        Expr.Let(put, access.call("put", List(own, i, v)), k(own))
      )
    )

  /** The prelude's `$block` or `$unset` with `as`, whose result is an array of type `t`. */
  protected def arrayMade(name: String, as: List[Atom], t: Type, span: Span)(k: Rhs => Expr): Expr =
    val f = if name == "$block" then Arrays.Part else "fx_array_new"
    arrayAccess(t, span).fold(k(Rhs.Move(as.head)))(_.sized(w => k(Rhs.Call(f, as :+ w, runtime = true))))

  /** `get(i)`: `some` of the element where `i` is below the size, else `none`, built with the constructors the
    * result's representation maps them to.
    */
  protected def arrayGet(m: Trees.MethodCall, r: Atom, i: Atom, access: Access, sc: Scope)(k: K): Expr =
    val result = typeOf(m, sc)
    val optional = capOf(m).orElse(symbols.prelude.get("Optional"))
    (optional.flatMap(capVariant(_, "some", result)), optional.flatMap(capVariant(_, "none", result))) match
      case (Some(some), Some(none)) =>
        val elem = arrayElement(typeOf(m.receiver, sc)).fold(CType.Unit)(ctype(_, m.span))
        tested(r, i, access, elem, (some, none), ctype(result, m.span))(bind(_, m, sc)(k))
      case _ => unsupported(m.span, s"`get` on ${symbols.render(typeOf(m.receiver, sc))} with this result", k)

  /** The element of `r` at `i`, of Core type `elem`, in variant `some` of a value of type `rt` where `i` is below the
    * size, else that value's variant `none`.
    */
  protected def tested(
      r: Atom,
      i: Atom,
      access: Access,
      elem: CType,
      tags: (Int, Int),
      rt: CType
  )(k: Rhs => Expr): Expr =
    val (len, in, v, yes, no) =
      (fresh("len", i.tpe), fresh("in", CType.Bool), fresh("elem", elem), fresh("some", rt), fresh("none", rt))
    val found =
      Expr.Let(v, access.call("get", List(r, i)), Expr.Let(yes, Rhs.Con(tags._1, List(v)), Expr.Ret(yes)))
    val test = k(Rhs.If(in, found, Expr.Let(no, Rhs.Con(tags._2, Nil), Expr.Ret(no))))
    Expr.Let(
      len,
      Rhs.Call("fx_array_len", List(r), runtime = true),
      Expr.Let(in, Rhs.Prim(PrimOp.Lt, List(i, len)), test)
    )

  /** The function for the table entry of `member` on an array, built at `Array`'s own type parameter `own`, if the
    * compiler provides that member. `set` tests nothing: the code that calls it proved the index in range. `get` gives the
    * prelude's `Maybe`, like `find`'s entry.
    */
  protected def arrayFunction(own: List[Type], member: String): Option[String] =
    val t = Type.TypeRef(symbols.prelude("Array"), own)
    val elem = ctype(own.head, Span.NoSpan)
    val u64 = CType.Int(64, signed = false)
    val (self, i, v) = (fresh("self", CType.Boxed), fresh("i", u64), fresh("v", elem))
    def built(params: List[Atom.Var], rt: CType)(body: Expr) =
      val name = s"${symbols.render(t)}.$member"
      Some(instance(name)(Fn(name, hidden(own) ++ params, rt, body)))
    def returned(rt: CType)(rhs: Rhs): Expr =
      val r = fresh("r", rt)
      Expr.Let(r, rhs, Expr.Ret(r))
    arrayAccess(t, Span.NoSpan).flatMap { access =>
      member match
        case "size" =>
          built(List(self), u64)(returned(u64)(Rhs.Call("fx_array_len", List(self), runtime = true)))
        case "set" => built(List(self, i, v), CType.Boxed)(arrayPut(self, i, v, access, Span.NoSpan)(Expr.Ret(_)))
        case "get" =>
          val (maybe, optional) = (Type.TypeRef(symbols.prelude("Maybe"), own), symbols.prelude("Optional"))
          val rt = ctype(maybe, Span.NoSpan)
          capVariant(optional, "some", maybe).zip(capVariant(optional, "none", maybe)).flatMap(tags =>
            built(List(self, i), rt)(tested(self, i, access, elem, tags, rt)(returned(rt)))
          )
        case "tabulate" =>
          val f = fresh("f", CType.Boxed)
          val (name, witness) =
            tabulate(t, access, Span.NoSpan, resumed = unit.packageName.nonEmpty || anyCapturingClause)
          built(List(i, f), CType.Boxed)(
            result(Rhs.Call(name, List(i, f) ++ witness, runtime = false), CType.Boxed)
          )
        case _ => None
    }

  /** `Updating.tabulate(n, f)` at array type `t`: a fresh array of `n` elements, then a loop (a self call in tail
    * position, a jump) that stores `f(i)` at each `i` in place.
    */
  protected def arrayTabulate(s: Trees.StaticCall, t: Type, sc: Scope)(k: K): Expr =
    arrayAccess(t, s.span) match
      case None         => unsupported(s.span, s"`${s.qualifier}.${s.method}` at ${symbols.render(t)}", k)
      case Some(access) =>
        val resumed = !Forks.steps(owner.value) && s.args.exists(_.lastOption.exists(rowMayCapture(_, sc)))
        val (name, witness) = tabulate(t, access, s.span, resumed)
        all(s.args.getOrElse(Nil), sc)(as => bind(Rhs.Call(name, as ++ witness, runtime = false), s, sc)(k))

  /** The function that [[arrayTabulate]] calls, and the element's witness, which it takes last, if it needs one. Where
    * `f` may suspend the loop, each shot of a continuation that is `resumed` more than once goes on with the same array:
    * it writes to one of its own. The steps that a `par` runs in lanes are never suspended (`E113`).
    */
  private def tabulate(t: Type, access: Access, span: Span, resumed: Boolean): (String, List[Atom.Var]) =
    val elem = arrayElement(t).fold(CType.Unit)(ctype(_, span))
    val u64 = CType.Int(64, signed = false)
    val witness = access.width.left.toOption.toList
    val array = if witness.isEmpty then symbols.render(t) else "Array of _"
    val shots = if resumed then "Resumed" else ""
    val name = s"$array${Arrays.tabulate}$shots"
    val loop = s"$array${Arrays.loop}$shots"
    instance(loop) {
      val (a, i, n, f) = (fresh("a", CType.Boxed), fresh("i", u64), fresh("n", u64), fresh("f", CType.Boxed))
      val (done, v, put, next) =
        (fresh("done", CType.Bool), fresh("v", elem), fresh("put", CType.Unit), fresh("i", u64))
      def again(to: Atom) = Expr.Let(
        next,
        Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(i, Atom.IntC(1, u64))),
        result(Rhs.Call(loop, List(to, next, n, f) ++ witness, runtime = false), CType.Boxed)
      )
      val stored =
        if resumed then arrayPut(a, i, v, access, span)(again)
        else Expr.Let(put, access.call("put", List(a, i, v)), again(a))
      val step = Expr.Let(v, Rhs.CallClosure(f, List(i)), stored)
      val body =
        Expr.Let(done, Rhs.Prim(PrimOp.Ge, List(i, n)), result(Rhs.If(done, Expr.Ret(a), step), CType.Boxed))
      Fn(loop, List(a, i, n, f) ++ witness, CType.Boxed, body)
    }
    instance(name) {
      val (n, f, a) = (fresh("n", u64), fresh("f", CType.Boxed), fresh("a", CType.Boxed))
      val fill = result(Rhs.Call(loop, List(a, Atom.IntC(0, u64), n, f) ++ witness, runtime = false), CType.Boxed)
      val body = access.sized(w => Expr.Let(a, Rhs.Call("fx_array_new", List(n, w), runtime = true), fill))
      Fn(name, List(n, f) ++ witness, CType.Boxed, body)
    }
    (name, witness)

  /** The failure id of `OutOfBounds`. */
  private def outOfBounds: Atom = effectId(symbols.prelude("OutOfBounds"))

private[backend] object Arrays:

  /** The capabilities whose members [[Arrays.arrayMember]] lowers on an array: positional access and `LittleEndian`.
    * `Sequencing` is the prelude's; `Eq`, `Ord` and `Clone` on an `Array of u8` are a byte string's
    * (`Satisfied.isBytesType`).
    */
  val positional: Set[String] = Set("Indexed", "Sized", "DenseIndexed", "RandomAccess", "Updating", "LittleEndian")

  /** The suffix of the access functions for an element in a slot, whose witness they take last. */
  val slot: String = "slot"

  /** The suffix of the access functions for an element of a [[CType.Flat]] type, which [[FlatValues]] makes one access
    * for each word ([[EmitArrays.word]]).
    */
  val flat: String = "flat"

  /** Gives what an element of a witness's type is, as [[element]] does for a known type. */
  val Element: String = "fx_w_element"

  /** What an element of type `t`, no immediate, is: the bytes of its words, and from bit 8 on the map of the references
    * among them. An immediate is its bytes alone.
    */
  def element(t: CType): Int = 8 * t.words.size | Layout.refs(t.words).toInt << 8

  /** The suffix of the access functions for an element of type `t`, which is known, and what such an element is. */
  def access(t: CType): Option[(String, Int)] = t match
    case CType.Int(b, _) if Set(8, 16, 32, 64)(b) => Some(b.toString -> b / 8)
    case CType.Float(b)                           => Some(s"f$b" -> b / 8)
    case CType.Bool                               => Some("bool" -> 1)
    case CType.Imm(w, _)                          => Some((8 * w).toString -> w)
    case _: CType.Flat                            => Some(flat -> element(t))
    case CType.Boxed                              => Some("ref" -> element(t))
    case _                                        => None

  /** Gives the bytes of an array that a little-endian read may read. */
  val Storage: String = "fx_array_storage"

  /** Whether `f` reads an element, which is then a part of the array: borrowed, as a field is, if it is counted. */
  def reads(f: String): Boolean = f.startsWith("fx_array_get_")

  /** Whether `f` puts an element, which it takes over. */
  def writes(f: String): Boolean = f.startsWith("fx_array_put_")

  /** Whether `f` reads or writes an array's element in a slot, as its witness says. */
  def inSlot(f: String): Boolean = f.startsWith("fx_array_") && f.endsWith(s"_$slot")

  /** The end of the name of `tabulate` at an array, which calls that loop. */
  val tabulate: String = ".tabulate"

  /** The end of the name of the loop that fills a new array ([[Arrays.arrayTabulate]]). */
  val loop: String = ".tabulateLoop"

  /** Gives a new array of a part of the one it takes, after as many elements that are not set as it is told. */
  val Part: String = "fx_array_part"

  /** Gives an array to write to: the one it takes where that is held alone, else a copy. */
  val Own: String = "fx_array_own"

  /** The same for an array this code owns ([[Versions]]): no test. */
  val Alone: String = "fx_array_alone"

  /** Every read and write: those emitted as a load or a store, and the runtime's of an element in a slot. */
  val accesses: Set[String] = EmitArrays.accesses.keySet ++ Set(s"fx_array_get_$slot", s"fx_array_put_$slot")
