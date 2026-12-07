package fixed.backend

import fixed.util.DiagCode

/** Refutable patterns in a `let` (`spec/pattern_matching.md` M6.1): a `match` tests them, a `let` does not yet. */
class LetPatternSuite extends munit.FunSuite, EmitHarness:

  test("a variant pattern of several variants in a `let` is B005, not a binding that reads another variant"):
    val src = "data Mb:\n    No\n    Yes(v: u64)\n\nfn f(p: (Mb, u64)) -> u64 =\n    let (Mb.Yes(v), _) = p\n    v\n" +
      "fn main() -> u64 = f((Mb.No, 3))\n"
    val ds = lowered("let_variant", src).fold(identity, _ => fail("lowered"))
    val first = ds.headOption.map(d => (d.code, d.span.start, d.message))
    assertEquals(
      first,
      Some((
        DiagCode.B005,
        src.indexOf("Mb.Yes(v)"),
        "pattern DataVariantPat is not supported by the backend slice yet"
      ))
    )
