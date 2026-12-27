package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var

/** The IR of several words that travel together ([[CType.Words]], [[FlatValues]]). Between functions that know each other
  * and in a `phi` they are a struct, which LLVM keeps in registers. Code that is called without being known gets the
  * address of storage in its caller's frame, with each word in a slot (`spec/compilation_model.md` Rule CM3.3), and for
  * such a result the address of the storage it writes, as its last argument.
  */
private[backend] trait EmitWords:
  this: EmitLLVM =>

  /** The storage the function being emitted has for words, reserved where it is entered. */
  protected val places: mutable.ListBuffer[String] = mutable.ListBuffer.empty

  /** The parameter with the address of the storage for the result. */
  protected val resultAt = "%fx.result"

  protected def reserved(n: Int): String =
    val p = s"%fx.words.${ids.next()}"
    places += s"  $p = alloca [$n x i64]\n"
    p

  protected def address(place: String): String =
    val at = s"%wa.${ids.next()}"
    line(s"  $at = ptrtoint ptr $place to i64")
    at

  /** `x`, the words `ws` together. */
  protected def joinWords(x: Var, ws: List[Atom]): Unit =
    val CType.Words(ts) = x.ctype: @unchecked
    val values = ws.zip(ts).map((w, t) => if w.tpe == CType.Unit then zeroIfUnit("0", t) else operand(w))
    inserted(x, ts, values)

  private def inserted(x: Var, ts: List[CType], values: List[String]): Unit =
    val all = EmitLLVM.llType(x.ctype)
    val names = ts.indices.map(i => if i == ts.size - 1 then s"%${x.name}" else s"%${x.name}.i$i")
    ts.indices.foreach { i =>
      val from = if i == 0 then "poison" else names(i - 1)
      line(s"  ${names(i)} = insertvalue $all $from, ${EmitLLVM.llType(ts(i))} ${values(i)}, $i")
    }

  protected def takeWord(x: Var, of: Atom, i: Int): Unit =
    line(s"  %${x.name} = extractvalue ${EmitLLVM.llType(of.tpe)} ${zeroIfUnit(operand(of), of.tpe)}, $i")

  /** `x = f(as)`, one of [[Variants.operations]] on marks, whose cells are 16 bytes each. */
  protected def marking(x: Var, f: String, as: List[Atom]): Unit =
    val v = s"%${x.name}"
    (f, as) match
      case (Variants.mark, List(Atom.IntC(n, _))) => aliases(x.name) = EmitWords.markAt(n.toInt)
      case (Variants.mark, List(n))               =>
        line(s"  $v.w = zext i8 ${operand(n)} to i64")
        line(s"  $v = getelementptr inbounds { i64, i16, i16, i32 }, ptr @fx_marks, i64 $v.w")
      case _ =>
        line(s"  $v.p = ptrtoint ptr ${operand(as.head)} to i64")
        line(s"  $v.o = sub i64 $v.p, ptrtoint (ptr @fx_marks to i64)")
        line(s"  $v.n = lshr i64 $v.o, 4")
        as.drop(1) match
          case List(Atom.IntC(from, _)) =>
            line(s"  $v.d = sub i64 $v.n, $from")
            line(s"  $v = icmp ult i64 $v.d, ${256 - from}")
          case _ => line(s"  $v = trunc i64 $v.n to i8")

  /** The address of storage that holds `v`, words of types `ts`. */
  protected def stored(v: String, ts: List[CType]): String =
    val place = reserved(ts.size)
    write(v, ts, place)
    address(place)

  /** Write the result `v`, words of types `ts`, where the caller asked for it: their address. */
  protected def giveWords(v: String, ts: List[CType]): String =
    val to = s"%wr.${ids.next()}"
    line(s"  $to = inttoptr i64 $resultAt to ptr")
    write(v, ts, to)
    s"i64 $resultAt"

  private def write(v: String, ts: List[CType], place: String): Unit =
    val all = EmitLLVM.llType(CType.Words(ts))
    ts.zipWithIndex.foreach { (t, i) =>
      val n = ids.next()
      line(s"  %wx.$n = extractvalue $all $v, $i")
      val slot = slotted(s"%wx.$n", t, n.toString)
      line(s"  %wq.$n = getelementptr inbounds i64, ptr $place, i64 $i")
      line(s"  store $slot, ptr %wq.$n")
    }

  /** `x`, words of types `ts`, from the storage at address `at`. */
  protected def loadWords(x: Var, ts: List[CType], at: String): Unit =
    line(s"  %${x.name}.p = inttoptr i64 $at to ptr")
    val values = ts.zipWithIndex.map { (t, i) =>
      val w: Var = Var(s"${x.name}.l$i", t)
      line(s"  %${w.name}.q = getelementptr inbounds i64, ptr %${x.name}.p, i64 $i")
      line(s"  %${w.name}.v = load i64, ptr %${w.name}.q")
      narrow(w, s"%${w.name}.v")
      operand(w)
    }
    inserted(x, ts, values)

  /** `v` of type `t` as an `i64` operand in slot form: a pointer as its address, else [[widen]]. */
  protected def slotted(v: String, t: CType, n: String): String =
    if pointer(t) then
      line(s"  %wd.$n = ptrtoint ptr $v to i64")
      s"i64 %wd.$n"
    else
      t match
        case CType.Words(ts) => s"i64 ${stored(v, ts)}"
        case _               => widen(v, t, n)

  /** The value `v` of type `t` in its canonical slot form (Rule CM3.3), as a typed operand: a
    * narrower integer sign- or zero-extended, `bool` 0 or 1, a float its bits (`f32` zero-extended),
    * `()` 0. `n` makes the names of the instructions it emits unique.
    */
  private def widen(v: String, t: CType, n: String): String =
    val ty = EmitLLVM.llType(t)
    t match
      case CType.Int(64, _) | _: CType.Slot | _: CType.Imm => s"i64 $v"
      case CType.Unit                                      => "i64 0"
      case CType.Float(64)                                 =>
        line(s"  %wd.$n = bitcast double $v to i64")
        s"i64 %wd.$n"
      case CType.Float(_) =>
        line(s"  %wb.$n = bitcast float $v to i32")
        line(s"  %wd.$n = zext i32 %wb.$n to i64")
        s"i64 %wd.$n"
      case t =>
        val ext = t match
          case CType.Int(_, true) => "sext"
          case _                  => "zext"
        line(s"  %wd.$n = $ext $ty $v to i64")
        s"i64 %wd.$n"

  /** Define `x` from `slot`, an `i64` in canonical slot form (Rule CM3.3), narrowed to `x`'s type. */
  protected def narrow(x: Var, slot: String): Unit =
    val v = s"%${x.name}"
    x.ctype match
      case CType.Int(64, _) | _: CType.Slot | _: CType.Imm            => aliases(x.name) = slot
      case CType.Boxed | CType.Witness | CType.Table | CType.Position => line(s"  $v = inttoptr i64 $slot to ptr")
      case CType.Float(64)                                            => line(s"  $v = bitcast i64 $slot to double")
      case CType.Float(_)                                             =>
        line(s"  $v.b = trunc i64 $slot to i32")
        line(s"  $v = bitcast i32 $v.b to float")
      case CType.Words(ts) => loadWords(x, ts, slot)
      case t               => line(s"  $v = trunc i64 $slot to ${EmitLLVM.llType(t)}")

private[backend] object EmitWords:

  /** The address of mark `n` ([[Variants.mark]]). */
  def markAt(n: Int): String = s"getelementptr (i8, ptr @fx_marks, i64 ${16 * n})"

  def several(t: CType): Boolean =
    t match
      case _: CType.Words => true
      case _              => false
