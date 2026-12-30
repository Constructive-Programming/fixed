package fixed.qtt

import fixed.ast.{ResumptionKind, Trees}
import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Per-operation resumption contracts, multi-shot `resume` relaxation, handler classification, and unchanged
  * single-shot / linear checks.
  */
class MultishotQttSuite extends munit.FunSuite:

  private def codes(code: String): List[DiagCode] = compileCode(code).diagnostics.map(_.code)

  private def compiled(code: String): CompilationUnit =
    val unit = compileCode(code)
    assert(!unit.hasErrors, unit.diagnostics)
    unit

  private def handlersOf(u: CompilationUnit): List[Trees.HandleExpr] =
    Trees.subtrees(u.tree.get).collect { case h: Trees.HandleExpr => h }.toList

  private def clausesOf(u: CompilationUnit): List[Trees.OperationClause] =
    Trees.subtrees(u.tree.get).collect { case c: Trees.OperationClause => c }.toList

  private def kinds(code: String): List[HandlerKind] =
    val u = compiled(code)
    handlersOf(u).map(h => u.quantities.get.handler(h)).flatten

  private val choice = "multishot effect Choice:\n    fn choose -> u64\n"

  private val search =
    "effect Search:\n" +
      "    linear fn visited(node: u64) -> ()\n" +
      "    multishot fn choose() -> bool\n" +
      "    affine fn hint() -> u64\n" +
      "    fn defaultAffine() -> u64\n" +
      "    fn prune() -> !\n"

  test("multi-shot effect allows two resumes, captured closure calls, and escaping captures"):
    val twice = choice +
      "fn f() -> u64 with Overflow =\n    handle Choice.choose:\n        Choice.choose => resume(1) + resume(2)\n"
    assertEquals(codes(twice), Nil)
    val captured = choice +
      "fn f() -> u64 with Overflow =\n    handle Choice.choose:\n        Choice.choose =>\n" +
      "            let r = () -> resume(1)\n            r() + r()\n"
    assertEquals(codes(captured), Nil)
    val escaped = "data Box of T:\n    Box(v: T)\n" + choice +
      "fn f() -> u64 =\n    handle Choice.choose:\n        Choice.choose =>\n" +
      "            let r = () -> resume(1)\n            let _b = Box.Box(r)\n            resume(0)\n"
    assertEquals(codes(escaped), Nil)

  test("multi-shot handler kinds: tail, local capture, escaping capture"):
    val tail = choice + "fn f() -> u64 =\n    handle Choice.choose:\n        Choice.choose => resume(1)\n"
    assertEquals(kinds(tail), List(HandlerKind.TailResumptive))
    val twice = choice +
      "fn f() -> u64 with Overflow =\n    handle Choice.choose:\n        Choice.choose => resume(1) + resume(2)\n"
    assertEquals(kinds(twice), List(HandlerKind.CapturingLocal))
    val captured = choice +
      "fn f() -> u64 with Overflow =\n    handle Choice.choose:\n        Choice.choose =>\n" +
      "            let r = () -> resume(1)\n            r() + r()\n"
    assertEquals(kinds(captured), List(HandlerKind.CapturingLocal))
    val escaping = "data Box of T:\n    Box(v: T)\n" + choice +
      "fn f() -> u64 =\n    handle Choice.choose:\n        Choice.choose =>\n" +
      "            let r = () -> resume(1)\n            let _b = Box.Box(r)\n            resume(0)\n"
    assertEquals(kinds(escaping), List(HandlerKind.CapturingEscaping))

  test("multi-shot clauses are not verified linear unless they happen to be a direct tail resume"):
    val nonTail = choice +
      "fn f() -> u64 with Overflow =\n    handle Choice.choose:\n        Choice.choose => resume(1) + resume(2)\n"
    val u1 = compiled(nonTail)
    assertEquals(clausesOf(u1).map(u1.quantities.get.clauseVerified), List(false))
    assertEquals(codes(nonTail).filter(_ == DiagCode.E083), Nil)

    val tail = choice + "fn f() -> u64 =\n    handle Choice.choose:\n        Choice.choose => resume(1)\n"
    val u2 = compiled(tail)
    assertEquals(clausesOf(u2).map(u2.quantities.get.clauseVerified), List(true))
    assertEquals(u2.quantities.get.operationContract(u2.symbols.scope("Choice"), "choose"), ResumptionKind.Multishot)

  private def handled(
      resultType: String,
      subject: String,
      visited: List[String],
      choose: List[String],
      hint: List[String],
      default: List[String],
      prune: List[String],
      row: String = ""
  ): String =
    def clause(head: String, body: List[String]): String =
      s"        $head =>\n" + body.map("            " + _).mkString("\n")
    val clauses = List(
      clause("Search.visited(_n)", visited),
      clause("Search.choose()", choose),
      clause("Search.hint()", hint),
      clause("Search.defaultAffine()", default),
      clause("Search.prune()", prune)
    ).mkString("\n")
    search + s"fn f() -> $resultType$row =\n    handle $subject:\n$clauses\n"

  test("mixed plain effect: every operation uses its own declared contract"):
    val base = search + "fn touch() -> bool with Search = Search.choose()\n"
    val u = compiled(base)
    val q = u.quantities.get
    val sym = u.symbols.scope("Search")
    assertEquals(q.operationContract(sym, "visited"), ResumptionKind.Linear)
    assertEquals(q.operationContract(sym, "choose"), ResumptionKind.Multishot)
    assertEquals(q.operationContract(sym, "hint"), ResumptionKind.Affine)
    assertEquals(q.operationContract(sym, "defaultAffine"), ResumptionKind.Affine)
    assert(q.isOperationDeclaredLinear(sym, "visited"))
    assert(!q.isOperationDeclaredLinear(sym, "defaultAffine"))
    assert(q.isOperationMultishot(sym, "choose"))
    assert(q.effectHasMultishotOp(sym))
    assert(!q.isMultishot(sym), "the effect itself is plain")

    val plainBodies = (
      List("resume(())"),
      List("resume(false)"),
      List("resume(0)"),
      List("resume(0)"),
      List("()")
    )
    val visitedBad = handled(
      "()",
      "Search.visited(0)",
      List("resume(())", "()"),
      plainBodies._2,
      plainBodies._3,
      plainBodies._4,
      plainBodies._5
    )
    assert(codes(visitedBad).contains(DiagCode.E083), codes(visitedBad))
    val visitedGood =
      handled("()", "Search.visited(0)", plainBodies._1, plainBodies._2, plainBodies._3, plainBodies._4, plainBodies._5)
    assertEquals(codes(visitedGood), Nil)
    val uGood = compiled(visitedGood)
    val visitedClause = clausesOf(uGood).find(_.op == "visited").get
    assert(uGood.quantities.get.clauseVerified(visitedClause))

    val chooseGood = handled(
      "bool",
      "Search.choose()",
      List("resume(())"),
      List("resume(true) && resume(false)"),
      List("resume(0)"),
      List("resume(0)"),
      List("false")
    )
    assertEquals(codes(chooseGood), Nil)

    val hintBad = handled(
      "u64",
      "Search.hint()",
      List("resume(())"),
      List("resume(false)"),
      List("resume(1) + resume(2)"),
      List("resume(0)"),
      List("0"),
      " with Overflow"
    )
    assertEquals(codes(hintBad), List(DiagCode.E072))

    val defaultBad = handled(
      "u64",
      "Search.defaultAffine()",
      List("resume(())"),
      List("resume(false)"),
      List("resume(0)"),
      List("resume(1) + resume(2)"),
      List("0"),
      " with Overflow"
    )
    assertEquals(codes(defaultBad), List(DiagCode.E072))

  test("mixed plain effect: abortive operation stays non-resumable"):
    val abortive = handled(
      "bool",
      "Search.prune()",
      List("resume(())"),
      List("resume(false)"),
      List("resume(0)"),
      List("resume(0)"),
      List("resume(())")
    )
    val cs = codes(abortive)
    assert(cs.contains(DiagCode.T019), cs)
    assert(!cs.contains(DiagCode.E083), cs)

  test("uniform effects: redundant matching modifiers accepted, conflicts rejected"):
    for src <- List(
        "linear effect E:\n    linear fn op -> ()\n",
        "affine effect E:\n    affine fn op -> ()\n",
        "multishot effect E:\n    multishot fn op -> ()\n"
      )
    do assertEquals(codes(src), Nil, src)

    for src <- List(
        "linear effect E:\n    affine fn op -> ()\n",
        "linear effect E:\n    multishot fn op -> ()\n",
        "affine effect E:\n    linear fn op -> ()\n",
        "affine effect E:\n    multishot fn op -> ()\n",
        "multishot effect E:\n    linear fn op -> ()\n",
        "multishot effect E:\n    affine fn op -> ()\n"
      )
    do assert(codes(src).contains(DiagCode.E083), s"$src -> ${codes(src)}")

  test("abortive operations: explicit modifiers are E083; unmarked is valid except in a linear effect"):
    for src <- List(
        "effect E:\n    fn prune -> !\n",
        "affine effect E:\n    fn prune -> !\n",
        "multishot effect E:\n    fn prune -> !\n"
      )
    do assertEquals(codes(src), Nil, src)
    for src <- List(
        "linear effect E:\n    fn prune -> !\n",
        "effect E:\n    linear fn prune -> !\n",
        "effect E:\n    affine fn prune -> !\n",
        "effect E:\n    multishot fn prune -> !\n",
        "affine effect E:\n    affine fn prune -> !\n",
        "multishot effect E:\n    multishot fn prune -> !\n"
      )
    do assert(codes(src).contains(DiagCode.E083), s"$src -> ${codes(src)}")

  test("affine operations still reject two resumes and infer local tail linearity without changing the contract"):
    val affine = "affine effect Ask:\n    fn ask -> u64\n"
    val twice = affine +
      "fn f() -> u64 with Overflow =\n    handle Ask.ask:\n        Ask.ask => resume(1) + resume(2)\n"
    assertEquals(codes(twice), List(DiagCode.E072))
    val tail = affine + "fn f() -> u64 =\n    handle Ask.ask:\n        Ask.ask => resume(1)\n"
    val u = compiled(tail)
    assertEquals(clausesOf(u).map(u.quantities.get.clauseVerified), List(true))
    assertEquals(u.quantities.get.operationContract(u.symbols.scope("Ask"), "ask"), ResumptionKind.Affine)

  test("ordinary effects still reject two resumes with E072; linear effects still reject with E083"):
    val ordinary = "effect Ask:\n    fn ask -> u64\n" +
      "fn f() -> u64 with Overflow =\n    handle Ask.ask:\n        Ask.ask => resume(1) + resume(2)\n"
    assertEquals(codes(ordinary), List(DiagCode.E072))
    val linear = "linear effect Tick:\n    fn tick -> ()\n" +
      "fn f() -> () =\n    handle Tick.tick():\n        Tick.tick() =>\n            resume(())\n            ()\n"
    assert(codes(linear).contains(DiagCode.E083), codes(linear))
