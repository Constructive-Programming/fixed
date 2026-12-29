package fixed.backend

import fixed.backend.Atom.Var

/** The reads and writes of an array's storage ([[Arrays]]) as the loads and stores they are: the cell is an `fx_array`
  * (`runtime/fixed_rt.c`), its length at byte 16 and its elements from byte 24. No access tests its index.
  *
  * An element's address is counted in elements, not in bytes: LLVM then splits the index of a neighbourhood into its row
  * and its column. The address is named after the access, `%array.get_64.7`, which is how a reader of the IR finds it.
  */
private[backend] trait EmitArrays:
  this: EmitLLVM =>

  private val i64 = CType.Int(64, signed = false)

  /** `x = f(as)`, where `f` is one of [[EmitArrays.accesses]]. */
  protected def arrayAccess(x: Var, f: String, as: List[Atom]): Unit =
    val access = f.stripPrefix("fx_array_")
    val (ty, unit) = EmitArrays.accesses(f)
    val at = s"%array.$access.${ids.next()}"
    def typed(a: Atom, t: CType) = argument(a, t, EmitLLVM.llType)
    def inSlot(v: Atom) = slotted(operand(v), v.tpe, s"$access.${ids.next()}")
    as match
      case List(a)     => line(s"  $at = getelementptr inbounds i8, ${typed(a, CType.Boxed)}, i64 16")
      case a :: i :: _ =>
        line(s"  $at.0 = getelementptr inbounds i8, ${typed(a, CType.Boxed)}, i64 24")
        line(s"  $at = getelementptr inbounds $unit, ptr $at.0, ${typed(i, i64)}")
      case Nil => sys.error(s"internal: `$f` of nothing")
    val align = if unit == ty then "" else ", align 1"
    as.lift(2) match
      case Some(v) if access == "put_ref" =>
        line(s"  $at.old = load ptr, ptr $at")
        line(s"  store ${inSlot(v)}, ptr $at")
        line(s"  call void @fx_drop(ptr $at.old)")
        aliases(x.name) = "0"
      case Some(v) =>
        val stored = v.tpe match
          case CType.Bool if ty == "i8" =>
            line(s"  $at.v = zext i1 ${operand(v)} to i8")
            s"$at.v"
          case _ if access == "put_word"   => inSlot(v).stripPrefix("i64 ")
          case _: CType.Imm if ty != "i64" =>
            line(s"  $at.v = trunc i64 ${operand(v)} to $ty")
            s"$at.v"
          case _ => zeroIfUnit(operand(v), v.tpe)
        line(s"  store $ty $stored, ptr $at$align")
        aliases(x.name) = "0"
      case None if access == "get_word" =>
        line(s"  $at.v = load i64, ptr $at")
        narrow(x, s"$at.v")
      case None if x.ctype == CType.Bool =>
        line(s"  $at.v = load i8, ptr $at")
        line(s"  %${x.name} = icmp ne i8 $at.v, 0")
      case None => x.ctype match
          case _: CType.Imm if ty != "i64" =>
            line(s"  $at.v = load $ty, ptr $at")
            line(s"  %${x.name} = zext $ty $at.v to i64")
          case _ => line(s"  %${x.name} = load $ty, ptr $at$align")

private[backend] object EmitArrays:

  /** The suffix of the access functions for a word of type `t` of an element that has several: it is stored as in a
    * cell's slot, zero-extended.
    */
  def word(t: CType): String =
    t match
      case CType.Float(64) => "f64"
      case CType.Boxed     => "ref"
      case _               => "word"

  /** Each access emitted here, with the type it loads or stores and the type its index counts: the elements of a type
    * the code knows, and the little-endian values at any byte. An element in a slot, whose width a witness gives, is
    * the runtime's (`fixed_rt_shared.h`).
    */
  val accesses: Map[String, (String, String)] =
    val elements = List(
      "8" -> "i8",
      "16" -> "i16",
      "32" -> "i32",
      "64" -> "i64",
      "f32" -> "float",
      "f64" -> "double",
      "bool" -> "i8",
      "word" -> "i64",
      "ref" -> "ptr"
    )
    elements.flatMap((s, t) => List(s"fx_array_get_$s" -> (t, t), s"fx_array_put_$s" -> (t, t))).toMap ++
      Map(
        "fx_array_len" -> ("i64", "i64"),
        "fx_array_get_u16le" -> ("i16", "i8"),
        "fx_array_get_f32le" -> ("float", "i8")
      )

  /** Those that only read: pure, as a field's read is. */
  val reads: Set[String] = accesses.keySet.filterNot(_.startsWith("fx_array_put_"))
