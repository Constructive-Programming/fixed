package fixed.backend

import java.nio.file.{Files, Path}

/** [[Size]] against `formal/Fixed/Layout.lean`: `layouts.txt` is what `formal/Layouts.lean` prints, which says how to
  * read a line, and `formal/conformance/run.sh` compares the runtime with the same list.
  */
class SizeSuite extends munit.FunSuite:

  private val leaves = List(
    Size.primitive(1, 1),
    Size.primitive(1, 2),
    Size.primitive(1, 256),
    Size.primitive(2, 65536),
    Size.primitive(4, BigInt(1) << 32),
    Size.primitive(4, 0x110000),
    Size.primitive(8, BigInt(1) << 64),
    Size.reference
  )

  /** The type at the head of `line`: its size, the words of its fields if it has a tag word, and the rest of the line. */
  private def read(line: List[Int]): (Size, List[Int], List[Int]) =
    line match
      case 8 :: variants :: rest =>
        val (sizes, after) = repeat(variants, rest) {
          case fields :: rest => repeat(fields, rest)(l => { val (s, _, r) = read(l); (s, r) })
          case Nil            => fail("a line ends early")
        }
        Size.sum(sizes) match
          case (size, Form.TagWord(places)) => (size, places.flatten, after)
          case (size, _)                    => (size, Nil, after)
      case leaf :: rest => (leaves(leaf), Nil, rest)
      case Nil          => fail("a line ends early")

  private def repeat[A](n: Int, line: List[Int])(one: List[Int] => (A, List[Int])): (List[A], List[Int]) =
    (1 to n).foldLeft((List.empty[A], line)) { case ((as, rest), _) =>
      val (a, after) = one(rest)
      (as :+ a, after)
    }

  test("every type has the size that the Lean model gives it"):
    val lines = Files.readString(Path.of("compiler", "src", "test", "fixed", "layouts.txt")).linesIterator.toList
    assert(lines.sizeIs > 500, lines.size)
    lines.foreach { line =>
      val (size, places, model) = read(line.split(' ').toList.map(_.toInt))
      val bytes = size match
        case Size.Packed(b, _) => b
        case Size.Words(_, _)  => 0
      val map = size.map.foldRight(0)((counted, bits) => 2 * bits + (if counted then 1 else 0))
      val Spare(at, first, free) = size.spare
      assertEquals(List(bytes, size.count, map, at, first, free) ++ places, model, line)
    }
