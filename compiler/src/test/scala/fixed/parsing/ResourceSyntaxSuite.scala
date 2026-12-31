package fixed.parsing

import fixed.ast.Trees
import fixed.diagnostics.DiagCode
import munit.FunSuite

/** Parser: the resource-ownership surface (`docs/plans/resource-ownership.md`): `singular cap`, `consume`
  * parameters and an effect row as an `of` argument.
  */
class ResourceSyntaxSuite extends FunSuite with ParserTestSupport:

  test("`singular cap` and `pub singular cap` mark the capability singular; a plain cap is not"):
    topItems(
      parseClean("singular cap A\npub singular cap B of E extends A:\n    fn release -> () with E\ncap C\n")
    ) match
      case List(a: Trees.CapDecl, b: Trees.CapDecl, c: Trees.CapDecl) =>
        assert(a.isSingular && !a.isPublic)
        assert(b.isSingular && b.isPublic && b.name == "B")
        assert(!c.isSingular)
      case other => fail(s"expected three caps, got $other")

  test("`singular` and `consume` stay ordinary identifiers elsewhere"):
    parseClean("fn singular(consume: u64) -> u64 = consume\n")

  test("`consume` marks a parameter as owning; the extractor is unchanged"):
    single(parseClean("fn discard(consume x: T, y: u64) -> () = ()\n")) match
      case Trees.FnDecl(
            _,
            _,
            List(x @ Trees.FnParam("x", _, None, _), y @ Trees.FnParam("y", _, None, _)),
            _,
            _,
            _,
            _
          ) =>
        assert(x.binding.isConsume)
        assert(!y.binding.isConsume)
      case other => fail(s"expected a fn with two parameters, got $other")

  test("an effect row is one `of` argument"):
    single(parseClean("A satisfies Resource of (Console + Fail of IOError)\n")) match
      case Trees.SatisfiesDecl(_, Trees.CapRef("Resource", Some(row: Trees.EffectRow), _), _, _) =>
        row.effects match
          case List(Trees.EffectBound("Console", None, _), Trees.EffectBound("Fail", Some(_), _)) => ()
          case other => fail(s"expected two effects, got $other")
      case other => fail(s"expected a satisfaction with a row argument, got $other")

  test("`+` after a non-name `of` argument is still an error"):
    assert(errorsAt(parseResult("A satisfies Resource of (u64 + Log)\n")).exists(_._1 == DiagCode.P001))
