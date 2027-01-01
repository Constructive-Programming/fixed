package fixed.backend

/** The bit patterns that no value of a type has: in the byte at `at`, the `free` numbers from `first` on. Where that byte
  * is in a word that is a reference they are marks, static cells of the runtime whose addresses no other value has.
  */
final case class Spare(at: Int, first: Int, free: Int):
  def shift(bytes: Int): Spare = copy(at = bytes + at)

  def less(n: Int): Spare = copy(first = first + n, free = free - n)

/** How many words a value takes and which of them are counted references (`spec/compilation_model.md` Rules CM3.8 and
  * CM3.9). The runtime computes the same from witnesses (`fixed_rt_shared.h`), and `formal/Fixed/Layout.lean` has the
  * reasons and the proofs; `SizeSuite` compares the three.
  */
enum Size:

  /** One word of which it uses `bytes` (1, 2, 4 or 8), none of it a reference: an immediate (Rule CM3.5). */
  case Packed(bytes: Int, patterns: Spare)

  /** Its words, each with whether it is a counted reference. */
  case Words(counted: List[Boolean], patterns: Spare)

  def spare: Spare = this match
    case Packed(_, s) => s
    case Words(_, s)  => s

  def map: List[Boolean] = this match
    case Packed(_, _) => List(false)
    case Words(m, _)  => m

  def count: Int = map.size

  /** The name of a static witness with these numbers ([[FlatValues.witness]]). */
  def name: String =
    val bytes = this match
      case Packed(b, _) => b
      case _: Words     => 0
    val bits = map.zipWithIndex.collect { case (true, i) => 1 << i }.sum
    List(bytes, count, bits, spare.at, spare.first, spare.free).mkString(FlatValues.witness, ".", "")

  private def less(n: Int): Size = this match
    case Packed(b, s) => Packed(b, s.less(n))
    case Words(m, s)  => Words(m, s.less(n))

/** How a value of a data type says which variant it is. */
enum Form:

  /** Every variant has few values: the value is the number of one of them, `firsts` giving each variant's first. */
  case Numbers(firsts: List[Int])

  /** The value is one of variant `large`, or in its spare patterns the number of a value of another. A type with one
    * variant that is not of the form [[Numbers]] is of this one.
    */
  case Among(large: Int, firsts: List[Int])

  /** A tag in the lowest byte, then the fields in the bytes after it. */
  case TagByte

  /** A tag in the first word, and the word of each field of each variant. */
  case TagWord(places: List[List[Int]])

  /** A reference to a cell that has the tag and the fields. */
  case Cell

object Size:

  /** The most words of data that is not a cell. */
  val most = 8

  /** A value behind a pointer: a string, a closure, an array, data that contains itself. */
  val reference: Size = Words(List(true), Spare(0, 0, 256))

  /** A primitive type of `bytes` bytes whose values are the numbers below `limit`. */
  def primitive(bytes: Int, limit: BigInt): Size =
    val used = ((limit - 1) / BigInt(256).pow(bytes - 1)).toInt + 1
    Packed(bytes, Spare(bytes - 1, used, 256 - used))

  /** The runtime's own witnesses of primitive types whose size says more than their bytes. */
  private val named =
    List("unit" -> primitive(1, 1), "bool" -> primitive(1, 2), "char" -> primitive(4, 0x110000), "ref" -> reference)

  /** The name of the static witness of a type of `size`: the runtime's of a primitive type or of a reference, else the
    * numbers of its size, in the order of the runtime's record.
    */
  def witness(size: Size): String =
    size match
      case Packed(bytes, Spare(_, _, 0)) => s"imm$bytes"
      case _                             => named.collectFirst { case (name, `size`) => name }.getOrElse(size.name)

  /** The size that [[witness]] gives `name`. */
  def of(name: String): Option[Size] =
    named.toMap.get(name).orElse(name match
      case s"imm$n"                          => n.toIntOption.map(b => primitive(b, BigInt(256).pow(b)))
      case s"flat:$b.$n.$m.$at.$first.$free" =>
        val numbers = List(b, n, m, at, first, free).flatMap(_.toIntOption)
        Option.when(numbers.sizeIs == 6) {
          val spare = Spare(numbers(3), numbers(4), numbers(5))
          if numbers.head > 0 then Packed(numbers.head, spare)
          else Words(List.tabulate(numbers(1))(i => (numbers(2) >> i & 1) == 1), spare)
        }
      case _ => None)

  private def fit(bytes: Int): Int = List(1, 2, 4).find(_ >= bytes).getOrElse(8)

  /** The bytes `fields` take together, if each is an immediate. */
  private def bytes(fields: List[Size]): Option[Int] =
    val each = fields.collect { case Packed(b, _) => b }
    Option.when(each.sizeIs == fields.size)(each.sum)

  /** A product adds: an immediate if its fields fit one, else their words, else a reference to a cell. */
  def product(fields: List[Size]): Size =
    def spare(width: Size => Int): Spare =
      fields.zip(fields.scanLeft(0)(_ + width(_))).map((f, at) => f.spare.shift(at))
        .reduceOption((a, b) => if a.free < b.free then b else a).getOrElse(Spare(0, 0, 0))
    bytes(fields).filter(_ <= 8) match
      case Some(b)                                 => Packed(fit(b), spare(f => bytes(List(f)).getOrElse(0)))
      case None if fields.map(_.count).sum <= most => Words(fields.flatMap(_.map), spare(8 * _.count))
      case None                                    => reference

  /** The number of values of a variant if they are the numbers from 0 on in one byte. */
  private def few(fields: List[Size]): Option[Int] =
    if fields.isEmpty then Some(1)
    else
      product(fields) match
        case Packed(1, Spare(0, used, free)) if used + free == 256 => Some(used)
        case _                                                     => None

  /** A sum: its variants are numbered in one byte, or in the spare patterns of the one that has many values; only where
    * there is no room for that is there a tag.
    */
  def sum(variants: List[List[Size]]): (Size, Form) =
    val values = variants.map(few)
    val firsts = values.scanLeft(0)(_ + _.getOrElse(0))
    val small = firsts.last
    val large = values.zipWithIndex.collect { case (None, i) => (i, product(variants(i))) }
    large match
      case Nil if small <= 256 => (Packed(1, Spare(0, small, 256 - small)), Form.Numbers(firsts.init))
      case List((i, size)) if small <= size.spare.free => (size.less(small), Form.Among(i, firsts.init))
      case _                                           => tagged(variants)

  private def tagged(variants: List[List[Size]]): (Size, Form) =
    val spare = Spare(0, variants.size, 256 - variants.size)
    val widths = variants.map(bytes)
    val (words, places) = variants.foldLeft((List(false), List.empty[List[Int]])) { case ((laid, places), fields) =>
      val (all, at) = place(laid, fields)
      (all, places :+ at)
    }
    if variants.sizeIs > 256 then (reference, Form.Cell)
    else if widths.forall(_.exists(_ < 8)) then (Packed(fit(1 + widths.flatten.max), spare), Form.TagByte)
    else if words.sizeIs <= most then (Words(words, spare), Form.TagWord(places))
    else (reference, Form.Cell)

  /** One variant's `fields` laid from the word after the tag on over the words `laid`: the words then, and the word of
    * each field. A field goes to the first place where it lies on words of its own kinds, or at the end.
    */
  private def place(laid: List[Boolean], fields: List[Size]): (List[Boolean], List[Int]) =
    val (all, _, places) = fields.foldLeft((laid, 1, List.empty[Int])) { case ((laid, from, places), f) =>
      val over = laid.drop(from).tails.indexWhere(rest => rest.zip(f.map).forall(_ == _))
      val at = from + over
      (laid ++ f.map.drop(laid.size - at), at + f.count, places :+ at)
    }
    (all, places)
