package fixed.parsing

import fixed.ast.{ResumptionKind, Trees}
import fixed.diagnostics.DiagCode
import munit.FunSuite

class MultishotParserSuite extends FunSuite with ParserTestSupport:

  private def effectOf(src: String): Trees.EffectDecl =
    single(parseClean(src)) match
      case e: Trees.EffectDecl => e
      case other               => fail(s"expected EffectDecl, got $other")

  test("parses `multishot effect` and `affine effect` and `linear effect`"):
    val multi = effectOf("multishot effect Choice:\n    fn choose() -> bool\n")
    assertEquals(multi.modifier, Some(ResumptionKind.Multishot))
    assert(multi.isMultishot && !multi.isLinear && !multi.isAffine)
    assertEquals(multi.name, "Choice")
    assertEquals(multi.members.size, 1)
    val affine = effectOf("affine effect Ask:\n    fn ask -> u64\n")
    assertEquals(affine.modifier, Some(ResumptionKind.Affine))
    assert(affine.isAffine)
    val linear = effectOf("linear effect File:\n    fn open(path: String) -> ()\n")
    assertEquals(linear.modifier, Some(ResumptionKind.Linear))
    assert(linear.isLinear)

  test("parses `pub` before all four effect forms"):
    assertEquals(effectOf("pub effect E:\n    fn op -> ()\n").modifier, None)
    assert(effectOf("pub effect E:\n    fn op -> ()\n").isPublic)
    val lin = effectOf("pub linear effect E:\n    fn op -> ()\n")
    assert(lin.isPublic && lin.isLinear)
    val aff = effectOf("pub affine effect E:\n    fn op -> ()\n")
    assert(aff.isPublic && aff.isAffine)
    val multi = effectOf("pub multishot effect E:\n    fn op -> ()\n")
    assert(multi.isPublic && multi.isMultishot)

  test("parses a parametrized effect and per-operation modifiers"):
    val e = effectOf(
      "multishot effect Choice of A:\n    linear fn visited(node: A) -> ()\n" +
        "    affine fn hint() -> u64\n    multishot fn choose() -> bool\n" +
        "    fn defaultAffine() -> u64\n    fn prune() -> !\n"
    )
    assertEquals(e.modifier, Some(ResumptionKind.Multishot))
    assertEquals(e.ofParams.size, 1)
    val ops = e.members.collect { case m: Trees.InstanceMethod => m.name -> m.resumption }
    assertEquals(
      ops,
      List(
        "visited" -> Some(ResumptionKind.Linear),
        "hint" -> Some(ResumptionKind.Affine),
        "choose" -> Some(ResumptionKind.Multishot),
        "defaultAffine" -> None,
        "prune" -> None
      )
    )

  test("rejects stacked conflicting effect modifiers"):
    List(
      "linear multishot effect Bad:\n    fn op() -> ()\n",
      "multishot linear effect Bad:\n    fn op() -> ()\n",
      "affine linear effect Bad:\n    fn op() -> ()\n",
      "pub linear multishot effect Bad:\n    fn op() -> ()\n"
    ).foreach { src =>
      val pr = parseResult(src)
      val errors = pr.diagnostics.filter(_.isError)
      assert(errors.nonEmpty, src)
      assertEquals(errors.head.code, DiagCode.P002, src)
      assert(errors.head.message.contains("both"), errors.head.message)
      assert(errors.head.message.contains("linear") || errors.head.message.contains("affine"), errors.head.message)
      assert(
        errors.head.message.contains("multishot") || errors.head.message.contains("linear") ||
          errors.head.message.contains("affine"),
        errors.head.message
      )
    }

  test("rejects stacked conflicting operation modifiers"):
    List(
      "effect E:\n    linear multishot fn op -> ()\n",
      "effect E:\n    affine linear fn op -> ()\n"
    ).foreach { src =>
      val pr = parseResult(src)
      val errors = pr.diagnostics.filter(_.isError)
      assert(errors.nonEmpty, src)
      assertEquals(errors.head.code, DiagCode.P002, src)
      assert(errors.head.message.contains("both"), errors.head.message)
    }

  test("`pub` and P017 diagnostics mention the resumption modifiers"):
    val pub = parseResult("pub 123\n")
    val message = pub.diagnostics.find(_.code == DiagCode.P002).map(_.message).getOrElse("")
    assert(message.contains("multishot effect") && message.contains("affine effect"), message)
    val badMember = parseResult("effect E:\n    junk\n")
    val p017 = badMember.diagnostics.find(_.code == DiagCode.P017).map(_.message).getOrElse("")
    assert(p017.contains("linear") && p017.contains("affine") && p017.contains("multishot"), p017)
