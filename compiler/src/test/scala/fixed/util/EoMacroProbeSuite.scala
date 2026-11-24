package fixed.util

import dev.constructive.eo.generics.{lens, plate, prism}
import dev.constructive.eo.optics.Plated

/** cats-eo-generics is built with Scala 3.9; this pins that its macros expand and run on ours. */
class EoMacroProbeSuite extends munit.FunSuite:
  import EoMacroProbeSuite.*

  test("lens, prism and plate expand and run"):
    given Plated[E] = plate[E]
    val e = E.Add(E.Lit(1), E.Neg(E.Lit(2)))
    assertEquals(Plated.universe(e).size, 4)
    assertEquals(lens[Box](_.n).replace(3)(Box(1, "a")), Box(3, "a"))
    assertEquals(prism[E, E.Lit].getOption(E.Lit(5)), Option(E.Lit(5)))
    assertEquals(prism[E, E.Lit].getOption(E.Neg(E.Lit(5))), None)

object EoMacroProbeSuite:
  enum E:
    case Lit(n: Int)
    case Neg(e: E)
    case Add(l: E, r: E)
  final case class Box(n: Int, s: String)
