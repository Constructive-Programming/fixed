package fixed.backend

/** Which bodies the order operators run (`spec/stdlib.md` §4.8): a written `lt` beside `compare`, and the `le` derived
  * from `lt` as `a == b || a < b`, the equality first. A lawful program prints the same either way, so the calls are
  * read from the IR.
  */
class OrderEmitSuite extends munit.FunSuite, EmitHarness:

  private val src = "data T:\n    T(n: u64)\nT satisfies Ord:\n    fn lt(other: T) = self.n < other.n\n" +
    "    fn compare(other: T) = self.n.compare(other.n)\nfn main() -> bool = T.T(1) < T.T(2) && T.T(1) <= T.T(2)\n"

  /** The body of the function `name` in `code`. */
  private def body(code: String, name: String): String =
    val start = code.linesIterator.find(l => l.startsWith("define") && l.contains(s"@\"$name\"(")).map(code.indexOf)
    assert(start.isDefined, s"no function $name")
    code.substring(start.get, code.indexOf("\n}", start.get))

  test("`<` runs a written lt beside compare, `<=` the le derived from it, the equality first"):
    modes.foreach { mode =>
      val code = ir("lt_beside_compare", src, mode)
      val main = body(code, "fx_u_main")
      assert(main.contains("@\"fx_u_T satisfies Ord: lt\"("), s"$mode: < calls the written lt\n$main")
      assert(main.contains("@\"fx_u_T.le[lt][]\"("), s"$mode: <= calls the derived le\n$main")
      assert(!code.contains("[compare]"), s"$mode: neither operator is read from compare")
      val le = body(code, "fx_u_T.le[lt][]")
      val (eq, lt) = (le.indexOf("@\"fx_u_T.eq[]\"("), le.indexOf("@\"fx_u_T satisfies Ord: lt\"("))
      assert(eq >= 0 && lt > eq, s"$mode: the equality before lt\n$le")
      assert(
        le.indexOf("then.") < le.indexOf("else.") && le.indexOf("else.") < lt,
        s"$mode: lt on the else branch\n$le"
      )
    }
