package fixed.backend

import scala.collection.mutable

/** A constant's value in the program's static data (`spec/memory_management.md` Rule PR3.2.b): a cell with an immortal
  * count, an array, or what one of its fields holds: the 64 bits of a slot (Rule CM3.3), or a string.
  */
enum Static:
  case Cell(tag: Int, fields: List[Static])
  case Bits(slot: Long)
  case Text(value: String)

  /** An array of `size` elements: the bits of its words, each `width` bytes long; an element is one of them or several. */
  case Packed(width: Int, elements: Vector[Long], size: Int)

  /** A small variant's number in the place of a reference ([[Variants.mark]]). */
  case Mark(number: Int)

/** The globals of the constants' cells ([[Rhs.Static]], `spec/memory_management.md` Rule PR3.2.b), one for equal ones;
  * `text` is the global of a string.
  */
final private[backend] class StaticCells(text: String => String):
  private val names = mutable.LinkedHashMap.empty[String, String]

  /** The definitions of the cells asked for so far, a cell after those in its fields. */
  def lines: String = names.map((cell, name) => s"$name = private unnamed_addr constant $cell, align 8\n").mkString

  /** The global that holds `cell`, laid out as `fx_alloc` lays out one of the heap, its count immortal. A reference is
    * a pointer followed by nothing at the alignment of a slot, so that it takes a slot whatever the target's pointer
    * width is.
    */
  def apply(value: Static.Cell | Static.Packed): String = value match
    case c: Static.Cell   => named(cell(c))
    case a: Static.Packed => named(array(a))

  private def named(value: String): String = names.getOrElseUpdate(value, s"@static.${names.size}")

  /** An array, laid out as `fx_array_new` lays one out. */
  private def array(a: Static.Packed): String =
    val element = s"i${8 * a.width}"
    val all = s"[${a.elements.size} x $element]"
    s"<{ i64, i16, i16, i32, i64, $all, i8 }> <{ i64 -1, i16 0, i16 0, i32 0, i64 ${a.size}, " +
      s"$all [${a.elements.map(e => s"$element $e").mkString(", ")}], i8 0 }>"

  private def cell(cell: Static.Cell): String =
    val fields = cell.fields.map {
      case Static.Bits(slot) => (false, s"i64 $slot")
      case Static.Text(s)    => (true, pointer(text(s)))
      case c: Static.Cell    => (true, pointer(apply(c)))
      case a: Static.Packed  => (true, pointer(apply(a)))
      case Static.Mark(n)    => (true, pointer(EmitWords.markAt(n)))
    }
    val refs = fields.map(_._1).zipWithIndex.collect { case (true, slot) => 1L << slot }.sum
    require(refs <= 0xffffffffL && cell.tag < 0x10000, "a constant's cell does not fit its header")
    val types = fields.map((ref, _) => if ref then StaticCells.reference else "i64")
    val header = List("i64 -1", s"i16 ${cell.tag}", "i16 0", s"i32 ${refs.toInt}")
    s"{ ${(List("i64", "i16", "i16", "i32") ++ types).mkString(", ")} } " +
      s"{ ${(header ++ fields.map(_._2)).mkString(", ")} }"

  private def pointer(global: String): String =
    s"${StaticCells.reference} { ptr $global, [0 x i64] zeroinitializer }"

private[backend] object StaticCells:
  private val reference = "{ ptr, [0 x i64] }"
