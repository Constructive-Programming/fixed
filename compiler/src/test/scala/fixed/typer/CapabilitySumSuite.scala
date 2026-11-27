package fixed.typer

import fixed.ast.Trees
import fixed.core.render
import fixed.util.DiagCode

/** The sum of capabilities (`spec/type_system.md` Rule 6.2): member identity, and the resolution of
  * a name that several members answer to.
  */
class CapabilitySumSuite extends munit.FunSuite, TyperTestSupport:

  private val stackAndQueue =
    "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n" +
      "cap TaskQueue:\n    fn push(v: String) -> Self\n    fn front -> u8\n"

  private def diags(code: String): List[(DiagCode, Int, String)] =
    typedUnit(code).diags.map(d => (d.code, d.span.start, d.message))

  /** The capability and member each member or static call of `code` resolved to, in source order, with the
    * instantiation where the receiver reaches the capability at two (`Holder.put[u8]`).
    */
  private def resolved(code: String): List[String] =
    val (tree, table) = indexed(code)
    val s = TyperPhase.typeBodies(tree, table)
    assertEquals(s.diags, Nil)
    Trees.subtrees(tree).collect { case m: (Trees.MethodCall | Trees.StaticCall) => m }.sortBy(_.span.start).flatMap {
      m =>
        s.types.resolution(m).collect { case Resolution.CapMember(cap, member) =>
          val at =
            s.types.instanceOf(m).fold("")(_.map(t => s.symbols.render(s.unifier.zonk(t))).mkString("[", ", ", "]"))
          s"${s.symbols(cap).name}.${s.symbols(member).name}$at"
        }
    }

  /** The E067 of a use of `push` on `Stack` and `TaskQueue` at `code`'s first `at`. */
  private def pushTwice(code: String, at: String) = List((
    DiagCode.E067,
    code.indexOf(at),
    "`push` names 2 members here, and the arguments do not choose between them: Stack.push, TaskQueue.push"
  ))

  test("the arguments choose among members of one name, in either order of the sum"):
    List("Stack + TaskQueue", "TaskQueue + Stack").foreach { sum =>
      val code = stackAndQueue + s"fn f(x: is $sum) -> u8 = x.push(1).top\n" +
        s"fn g(x: is $sum) -> u8 = x.push(\"a\").front\n"
      assertEquals(resolved(code), List("Stack.top", "Stack.push", "TaskQueue.front", "TaskQueue.push"), sum)
    }

  test("a name the arguments do not decide is E067 in either order, with its ways out"):
    val caps = "cap Stack:\n    fn push(v: u8) -> Self\ncap TaskQueue:\n    fn push(v: u8) -> Self\n"
    List("Stack + TaskQueue", "TaskQueue + Stack").foreach { sum =>
      val code = caps + s"fn f(x: is $sum) -> is $sum = x.push(1)\n"
      val s = typedUnit(code)
      assertEquals(
        s.diags.map(d => (d.code, d.span.start, d.message, d.suggestion)),
        List((
          DiagCode.E067,
          code.indexOf("x.push"),
          "`push` names 2 members here, and the arguments do not choose between them: Stack.push, TaskQueue.push",
          Some(
            "qualify the call (`Stack.push(x, …)`), or rename one in a block of the bound (`{Stack push -> other}`); " +
              "a merge item (`push == Stack.push`) is not built yet"
          )
        )),
        sum
      )
    }

  test("a sum written in extends or in a type alias resolves as a bound does, in either order"):
    val caps = "cap Stack:\n    fn push(v: u8) -> Self\ncap TaskQueue:\n    fn push(v: u8) -> Self\n"
    List("TaskQueue + Stack", "Stack + TaskQueue").foreach { sum =>
      val viaExtends = caps + s"cap Both extends $sum\nfn f(x: is Both) -> is Both = x.push(1)\n"
      assertEquals(diags(viaExtends), pushTwice(viaExtends, "x.push"), sum)
      val viaAlias = caps + s"type Both = $sum\nfn f(x: T is Both) -> T = x.push(1)\n"
      assertEquals(diags(viaAlias), pushTwice(viaAlias, "x.push"), sum)
    }

  test("a use no member accepts reports the first declared member's errors, in either order"):
    List("Stack + TaskQueue", "TaskQueue + Stack").foreach { sum =>
      val code = stackAndQueue + s"fn f(x: is $sum) -> u8 = x.push(true).top\n"
      assertEquals(diags(code), List((DiagCode.T002, code.indexOf("true"), "expected u8, got bool")), sum)
    }

  test("the expected result type does not choose: members that differ only in their result are E067"):
    val caps = "cap A:\n    fn m -> u8\ncap B:\n    fn m -> String\n"
    for sum <- List("A + B", "B + A"); result <- List("u8", "String") do
      val code = caps + s"fn f(x: is $sum) -> $result = x.m\n"
      assertEquals(
        diags(code),
        List((
          DiagCode.E067,
          code.indexOf("x.m"),
          "`m` names 2 members here, and the arguments do not choose between them: A.m, B.m"
        )),
        s"$sum -> $result"
      )

  test("a member reached by two extends paths is one member"):
    val diamond = "cap Base:\n    fn m -> u8\ncap L extends Base\ncap R extends Base\ncap D extends L + R\n"
    assertEquals(
      resolved(diamond + "fn f(x: is L + R) -> u8 = x.m\nfn g(x: is D) -> u8 = x.m\n"),
      List("Base.m", "Base.m")
    )

  test("a type parameter's member is chosen where the function is defined, not at its instance"):
    val code = stackAndQueue.replace("v: String", "v: u8") +
      "data Q:\n    Q(a: u8)\nQ satisfies Stack:\n    fn push(v: u8) = self\n    fn top = self.a\n" +
      "Q satisfies TaskQueue:\n    fn push(v: u8) = self\n    fn front = self.a\n" +
      "fn viaStack(x: T is Stack) -> u8 = x.push(7).top\nfn main() -> u8 = viaStack(Q.Q(1))\n"

    /** Only the definition's calls resolve; the instance at `Q`, which has `TaskQueue.push` too, adds none, and
      * `EmitSuite` runs the program ("Rule 6.2: a type parameter's member is the one its bound names").
      */
    assertEquals(resolved(code), List("Stack.top", "Stack.push"))

  test("one capability at two instantiations is two summands: the arguments choose, or E067"):
    val holder = "cap Holder of A:\n    fn held -> A\n    fn put(a: A) -> u8\n"
    val chosen = holder + "fn f(x: is Holder of u8 + Holder of String) -> (u8, u8) = (x.put(\"s\"), x.put(1))\n"
    assertEquals(resolved(chosen), List("Holder.put[String]", "Holder.put[u8]"))
    assertEquals(resolved(holder + "fn f(x: is Holder of u8) -> u8 = x.put(1)\n"), List("Holder.put"), "one instance")
    val code = holder + "fn g(x: is Holder of u8 + Holder of String) -> u8 = x.held\n"
    assertEquals(
      diags(code),
      List((
        DiagCode.E067,
        code.indexOf("x.held"),
        "`held` names 2 members here, and the arguments do not choose between them: (Holder of u8).held, " +
          "(Holder of String).held"
      ))
    )
    assertEquals(codes(typedUnit(holder + "fn h(x: is Holder of u8 + Holder of u8) -> u8 = x.held\n")), Nil)

  test("a child's member of a parent's name and signature restates it: one member"):
    val caps = "cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get -> u8\n"
    assertEquals(resolved(caps + "fn f(x: is Sub) -> u8 = x.get\n"), List("Base.get"))
    assertEquals(resolved(caps + "fn g(x: is Base + Sub) -> u8 = x.get\n"), List("Base.get"))

  test("W069: a child's member that takes a parent's parameter types with another result"):
    val code = "cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get -> String\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.severity, d.code, d.span.start, d.message)),
      List((
        fixed.util.Severity.Warning,
        DiagCode.W069,
        code.indexOf("fn get -> String"),
        "Sub.get takes the parameter types of Base.get with another result: no argument tells them apart, " +
          "so a use of `get` that reaches both is ambiguous"
      ))
    )
    assertEquals(codes(typedUnit("cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get(n: u8) -> u8\n")), Nil)

  test("E068: one type gets two bodies for one restated member"):
    val defaults = "cap Base:\n    fn get -> u8 = 1\ncap Sub extends Base:\n    fn get -> u8 = 2\ndata D:\n    D\n"
    val code = defaults + "D satisfies Sub\n"
    assertEquals(
      diags(code),
      List((
        DiagCode.E068,
        code.indexOf("D satisfies Sub"),
        "D gets 2 bodies for Base.get: the default of Base.get, the default of Sub.get; " +
          "a proof that they are equivalent is required, which is not built yet"
      ))
    )
    assertEquals(codes(typedUnit(defaults + "D satisfies Sub:\n    fn get = 3\n")), Nil)
    val caps = "cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get -> u8\ndata D:\n    D\n"
    val twice = caps + "D satisfies Base:\n    fn get = 1\nD satisfies Sub:\n    fn get = 2\n"
    val both = "D gets 2 bodies for Base.get: the body in `D satisfies Base`, the body in `D satisfies Sub`; " +
      "a proof that they are equivalent is required, which is not built yet"
    assertEquals(
      diags(twice),
      List(
        (DiagCode.E068, twice.indexOf("D satisfies Base"), both),
        (DiagCode.E068, twice.indexOf("D satisfies Sub"), both)
      )
    )
    assertEquals(
      codes(typedUnit(caps + "D satisfies Base:\n    fn get = 1\nD satisfies Sub\n")),
      Nil,
      "Base's body serves Sub"
    )
    assertEquals(codes(typedUnit(defaults + "D satisfies Base\nD satisfies Sub:\n    fn get = 3\n")), Nil)

  test("a body whose name several members of the capability answer to is E067"):
    val code = stackAndQueue.replace("v: String", "v: u8") + "cap Both extends Stack + TaskQueue\n" +
      "data Q:\n    Q(a: u8)\nQ satisfies Both:\n    fn push(v: u8) = self\n    fn top = self.a\n    fn front = self.a\n"
    assertEquals(
      diags(code),
      List((
        DiagCode.E067,
        code.indexOf("fn push(v: u8) = self"),
        "this body of `push` may define 2 members of Both: Stack.push, TaskQueue.push"
      ))
    )

  test("a satisfaction of Optional defines Folding.fold apart from Optional.fold"):
    val opt = "data Opt of A:\n    No\n    Yes(v: A)\nOpt satisfies Optional:\n    Yes as some\n    No as none\n"
    val folding = "    fn foldRight(init: R, f: (Part, R) -> R) = init\n    fn find(pred: Part -> bool) = self\n"
    val missing = List((DiagCode.T010, 0, "Opt does not satisfy Optional: missing fold"))
    assertEquals(diags(opt + folding).map(d => d.copy(_2 = d._2 - opt.indexOf("Opt satisfies"))), missing)

    /** A body named `fold` there is `Optional`'s own `fold`, and leaves `Folding.fold` undefined. */
    val ownFold = opt + "    fn fold(onSome: Part -> R, onNone: () -> R) = onNone()\n" + folding
    assertEquals(diags(ownFold).map(d => d.copy(_2 = d._2 - opt.indexOf("Opt satisfies"))), missing)
    val own = opt + "Opt satisfies Folding:\n    fn fold(init: R, f: (R, Part) -> R) = init\n" + folding
    assertEquals(codes(typedUnit(own)), Nil)
    assertEquals(resolved(own + "fn f(o: Opt of u8) -> u8 = o.fold(0, (a, x) -> x)\n").last, "Folding.fold")

  test("a static member of a type parameter is resolved as a member call is"):
    val caps = "cap A:\n    Self.fn make(n: u8) -> Self\ncap B:\n    Self.fn make(s: String) -> Self\n"
    assertEquals(
      resolved(caps + "fn f(x: T is A + B) -> (T, T) = (T.make(1), T.make(\"s\"))\n"),
      List("A.make", "B.make")
    )
    val both = "fn g(x: T is Sequencing + Empty) -> T = T.empty\n"
    assertEquals(
      diags(both),
      List((
        DiagCode.E067,
        both.indexOf("T.empty"),
        "`empty` names 2 members here, and the arguments do not choose between them: Sequencing.empty, Empty.empty"
      ))
    )
