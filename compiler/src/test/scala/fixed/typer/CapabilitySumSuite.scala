package fixed.typer

import fixed.ast.Trees
import fixed.core.render
import fixed.diagnostics.DiagCode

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
    assertEquals(s.diags.filterNot(_.code == DiagCode.W060), Nil)
    val calls = Trees.subtrees(tree).collect {
      case m: Trees.MethodCall => m
      case q: Trees.StaticCall => s.types.qualified(q).getOrElse(q)
    }
    calls.sortBy(_.span.start).flatMap {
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
            "qualify the call (`Stack.push(x, …)` or `TaskQueue.push(x, …)`), or rename one in a block of the bound " +
              "(`{Stack push -> other}`), or merge them in a block of the bound (`{TaskQueue push == Stack.push}`) " +
              "where they are equivalent"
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
        fixed.diagnostics.Severity.Warning,
        DiagCode.W069,
        code.indexOf("fn get -> String"),
        "Sub.get takes the parameter types of Base.get with another result: no argument tells them apart, " +
          "so a use of `get` that reaches both is ambiguous"
      ))
    )
    assertEquals(codes(typedUnit("cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get(n: u8) -> u8\n")), Nil)

  test("Rule 6.2.d: a constructor call takes the instantiation of the expected sum that its argument fits"):
    val conv = "cap Conv of A:\n    Self.fn make(a: A) -> Self\n"
    val made = (sum: String, arg: String) => conv + s"fn f() -> is $sum = Conv.make(1 is $arg)\n"
    for sum <- List("Conv of u8 + Conv of u16", "Conv of u16 + Conv of u8"); arg <- List("u8", "u16") do
      assert(!codes(typedUnit(made(sum, arg))).contains(DiagCode.T002), s"$sum from $arg")
    assert(codes(typedUnit(made("Conv of u8 + Conv of u16", "u32"))).contains(DiagCode.T002))

  test("E068: one type gets two bodies for one restated member"):
    val defaults = "cap Base:\n    fn get -> u8 = 1\ncap Sub extends Base:\n    fn get -> u8 = 2\ndata D:\n    D\n"
    val code = defaults + "D satisfies Sub\n"
    assertEquals(
      diags(code),
      List((
        DiagCode.E068,
        code.indexOf("D satisfies Sub"),
        "D gets 2 bodies for Base.get: the default of Base.get, the default of Sub.get; " +
          "a proof that they are equivalent is required"
      ))
    )
    assertEquals(codes(typedUnit(defaults + "D satisfies Sub:\n    fn get = 3\n")), Nil)
    val caps = "cap Base:\n    fn get -> u8\ncap Sub extends Base:\n    fn get -> u8\ndata D:\n    D\n"
    val twice = caps + "D satisfies Base:\n    fn get = 1\nD satisfies Sub:\n    fn get = 2\n"
    val both = "D gets 2 bodies for Base.get: the body in `D satisfies Base`, the body in `D satisfies Sub`; " +
      "a proof that they are equivalent is required"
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

  test("Rule 6.2.e: a qualified call names the member of its capability on its first argument"):
    val caps =
      "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\ncap TaskQueue:\n    fn push(v: u8) -> Self\n" +
        "    fn front -> u8\n"
    val code = caps + "fn f(x: is Stack + TaskQueue) -> (u8, u8) =\n" +
      "    (Stack.top(Stack.push(x, 1)), TaskQueue.front(TaskQueue.push(x, 2)))\n"
    assertEquals(resolved(code), List("Stack.top", "Stack.push", "TaskQueue.front", "TaskQueue.push"))
    val prelude = "cap Show:\n    fn show -> String\nu64 satisfies Show:\n    fn show = \"mine\"\n" +
      "fn f(x: u64) -> String = Show.show(x)\n"
    val (tree, table) = indexed(prelude)
    val s = TyperPhase.typeBodies(tree, table)
    val call = Trees.subtrees(tree).collectFirst { case q: Trees.StaticCall => q }.flatMap(s.types.qualified)
    assertEquals(
      call.flatMap(s.types.resolution).collect { case Resolution.CapMember(cap, _) => cap },
      Some(table.scope("Show")),
      "the program's Show, not the prelude's"
    )
    val child = caps + "cap Child extends Stack\nfn g(x: is Child) -> u8 = Child.top(Child.push(x, 1))\n"
    assertEquals(resolved(child), List("Stack.top", "Stack.push"), "a parent's member through a child")

  test("Rule 6.2.e: a qualified call chooses among the members its capability's chain reaches"):
    val opt =
      "fn f(o: is Optional of u8) -> (u8, u8) =\n    (Optional.fold(o, (x) -> x, () -> 0), Folding.fold(o, 0, (a, x) -> x))\n"
    assertEquals(resolved(opt), List("Optional.fold", "Folding.fold"))
    val caps =
      "cap Stack:\n    fn push(v: u8) -> Self\ncap TaskQueue:\n    fn push(v: u8) -> Self\ncap Both extends Stack + TaskQueue\n"
    val both = caps + "fn g(x: is Both) -> is Both = Both.push(x, 1)\n"
    assertEquals(diags(both), pushTwice(both, "Both.push"))

  test("Rule 6.2.e: a static member of the name comes before an instance member"):
    val code = "cap Maker:\n    Self.fn mk(v: u8) -> Self\ncap Sub extends Maker:\n    fn mk(v: u8) -> Self\n" +
      "fn f(x: T is Sub) -> T = T.mk(1)\nfn g(x: is Sub) -> is Sub = Sub.mk(x, 1)\n"
    val (tree, table) = indexed(code)
    val s = TyperPhase.typeBodies(tree, table)
    assertEquals(s.diags.map(_.code), List(DiagCode.T006), "Sub.mk is the static member: it takes one argument")
    assert(Trees.subtrees(tree).collect { case q: Trees.StaticCall => q }.forall(s.types.qualified(_).isEmpty))

  test("Rule 6.2.e: a qualified call without a receiver, or on a receiver that lacks the capability, is an error"):
    val caps = "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n"
    val bare = caps + "fn f(x: is Stack) -> u8 = Stack.top()\n"
    assertEquals(
      diags(bare),
      List((
        DiagCode.T006,
        bare.indexOf("Stack.top()"),
        "`Stack.top` is an instance member: its first argument is the receiver"
      ))
    )
    val lacking = caps + "fn g(x: u8) -> u8 = Stack.top(x)\n"
    assertEquals(diags(lacking), List((DiagCode.T010, lacking.indexOf("Stack.top(x)"), "u8 does not satisfy Stack")))
    val generic = caps + "fn h(x: T) -> u8 = Stack.top(x)\n"
    assertEquals(
      diags(generic),
      List((DiagCode.T022, generic.indexOf("Stack.top(x)"), "`Stack.top` on a value of type T needs the bound `Stack`"))
    )
    val unit = caps + "fn k() -> u8 = Stack.top(())\n"
    assertEquals(diags(unit), List((DiagCode.T001, unit.indexOf("Stack.top(())"), "not found: `Stack.top` on ()")))

  test("Rule 6.2.e: default bodies that call each other through qualified calls are T028"):
    def codesOf(code: String) = fixed.compileCode(code + "fn main() -> () = ()\n").diagnostics.map(_.code)
    assertEquals(codesOf("cap Sz:\n    fn a -> u64 = Sz.b(self)\n    fn b -> u64 = Sz.a(self)\n"), List(DiagCode.T028))
    assertEquals(codesOf("cap Sz:\n    fn a -> u64 = Sz.b(self)\n    fn b -> u64 = 1\n"), Nil, "no cycle")

  private val blockCaps = "cap Stack:\n    fn push(v: u8) -> Self\n    fn top -> u8\n    fn depth -> u8\n" +
    "cap TaskQueue:\n    fn push(v: u8) -> Self\n    fn front -> u8\n    fn depth -> u8\ncap One:\n    fn only -> u8\n"

  test("Rule 6.2.f: an alias names the member anew, and the old name no longer names it"):
    val alias = "is Stack + {TaskQueue push -> enqueue}"
    val code = blockCaps + s"fn f(x: $alias) -> ($alias, $alias) = (x.push(1), x.enqueue(2))\n"
    assertEquals(resolved(code), List("Stack.push", "TaskQueue.push"))
    val old = blockCaps + "fn g(x: is {TaskQueue push -> enqueue}) -> is TaskQueue = x.push(1)\n"
    assertEquals(
      diags(old),
      List((DiagCode.T001, old.indexOf("x.push"), "not found: member push of is {TaskQueue push -> enqueue}"))
    )

  test("Rule 6.2.f: an excluded member has no name, and the value still passes where the whole capability is wanted"):
    val code = blockCaps + "fn whole(x: T is TaskQueue) -> u8 = x.depth\n" +
      "fn f(x: is Stack + {TaskQueue -depth}) -> (u8, u8) = (x.depth, whole(x))\n"
    assertEquals(resolved(code), List("TaskQueue.depth", "Stack.depth"))
    val none = blockCaps + "fn g(x: is {TaskQueue -depth}) -> u8 = x.depth\n"
    assertEquals(
      diags(none),
      List((DiagCode.T001, none.indexOf("x.depth"), "not found: member depth of is {TaskQueue -depth}"))
    )

  test("Rule 6.2.f: the short form names a capability's one member"):
    assertEquals(resolved(blockCaps + "fn f(x: is {One -> single}) -> u8 = x.single\n"), List("One.only"))

  test("Rule 6.2.f: a block in extends and in a type alias renames there, in either order of the sum"):
    for sum <- List("Stack + {TaskQueue push -> enqueue}", "{TaskQueue push -> enqueue} + Stack") do
      val viaExtends = blockCaps +
        s"cap Both extends $sum\nfn f(x: is Both) -> (is Both, is Both) = (x.push(1), x.enqueue(2))\n"
      assertEquals(resolved(viaExtends), List("Stack.push", "TaskQueue.push"), sum)
      val viaAlias = blockCaps + s"type Both = $sum\nfn f(x: T is Both) -> (T, T) = (x.push(1), x.enqueue(2))\n"
      assertEquals(resolved(viaAlias), List("Stack.push", "TaskQueue.push"), sum)

  test("Rule 6.2.f: a block leaves the bound set as it is"):
    val code = blockCaps + "fn whole(x: T is Stack + TaskQueue) -> u8 = Stack.top(x)\n" +
      "fn f(x: is Stack + {TaskQueue push -> enqueue, -depth}) -> u8 = whole(x)\n"
    assertEquals(codes(typedUnit(code)), Nil)

  test("Rule 6.2.f: a block's items name members of the capability, the short form one with one, each once"):
    def check(bound: String, at: String, code: DiagCode, msg: String) =
      val src = blockCaps + s"fn f(x: is $bound) -> u8 = 0\n"
      assertEquals(diags(src), List((code, src.indexOf(at), msg)), bound)
    check("{TaskQueue nope -> x}", "nope -> x", DiagCode.T001, "`nope` is not a member of TaskQueue")
    check(
      "{TaskQueue -> one}",
      "-> one",
      DiagCode.T001,
      "`-> one` renames the one instance method of a capability, and TaskQueue has 3"
    )
    check("{TaskQueue push -> a, -push}", "-push", DiagCode.T003, "`push` is named twice in this block")
    val twice = blockCaps + "fn f(x: is TaskQueue + {TaskQueue -front}) -> u8 = 0\n"
    assertEquals(
      Namer.index(parsed(fixed.source.SourceFile.fromString("<unit>", twice)))._2.map(d =>
        (d.code, d.span.start, d.message)
      ),
      List((
        DiagCode.T003,
        twice.indexOf("{TaskQueue -front}"),
        "TaskQueue is written twice in this sum, with a block: write one"
      ))
    )

  test("Rule 6.2.f: a block on one of two instantiations names its members apart"):
    val code = "cap Holder of A:\n    fn held -> A\n" +
      "fn f(x: is {Holder of u8 held -> h8} + Holder of String) -> (u8, String) = (x.h8, x.held)\n"
    assertEquals(resolved(code), List("Holder.held[u8]", "Holder.held[String]"))

  test("Rule 6.2.f: blocks compose through two extends levels, and a block survives an alias's arguments"):
    val chain = blockCaps + "cap B extends {TaskQueue push -> enqueue}\ncap C extends {B enqueue -> add}\n"
    assertEquals(resolved(chain + "fn f(x: is C) -> is C = x.add(1)\n"), List("TaskQueue.push"))
    val old = chain + "fn g(x: is C) -> is C = x.enqueue(1)\n"
    assertEquals(diags(old).map(d => (d._1, d._3)), List((DiagCode.T001, "not found: member enqueue of is C")))
    val generic = "cap Holder of A:\n    fn held -> A\ntype H = {Holder held -> h}\nfn f(x: T is H of u8) -> u8 = x.h\n"
    assertEquals(resolved(generic), List("Holder.held"))

  test("Rule 6.2.f: a satisfaction writes bodies under the names its capability's extends block gives"):
    val sized = "cap Sized:\n    fn size -> u8\ndata Q:\n    Q(n: u8)\n"
    val renamed = sized + "cap C extends {Sized size -> count}\n"
    assertEquals(codes(typedUnit(renamed + "Q satisfies C:\n    fn count = 3\n")), Nil)
    val missing = renamed + "Q satisfies C\n"
    assertEquals(diags(missing).map(d => (d._1, d._3)), List((DiagCode.T010, "Q does not satisfy C: missing count")))
    val oldName = renamed + "Q satisfies C:\n    fn count = 3\n    fn size = 3\n"
    assertEquals(diags(oldName).map(d => (d._1, d._3)), List((DiagCode.T014, "C has no member size")))
    val excluded = sized + "cap C extends {Sized -size}\n"
    assertEquals(
      diags(excluded + "Q satisfies C\n").map(d => (d._1, d._3)),
      List((DiagCode.T010, "Q does not satisfy C: missing Sized.size")),
      "an excluded member is still required"
    )
    assertEquals(codes(typedUnit(excluded + "Q satisfies Sized:\n    fn size = 1\nQ satisfies C\n")), Nil)
    val restated = renamed.replace(
      "cap C extends {Sized size -> count}\n",
      "cap C extends {Sized size -> count}:\n    fn count -> u8\n"
    )
    assertEquals(
      resolved(restated + "fn f(x: is C) -> u8 = x.count\n"),
      List("Sized.size"),
      "a restatement by the block's name"
    )

  test("Rule 6.2.f: a block is not written after satisfies, nor on a name that is not a capability"):
    val code = blockCaps + "data Q:\n    Q(a: u8)\nQ satisfies {TaskQueue -front}\n"
    assertEquals(
      Namer.index(parsed(fixed.source.SourceFile.fromString("<unit>", code)))._2.map(d =>
        (d.code, d.span.start, d.message)
      ),
      List((
        DiagCode.T005,
        code.indexOf("{TaskQueue -front}"),
        "a block names members through a bound; `satisfies` names the capability"
      ))
    )
    val data = "data D:\n    D\nfn f(x: is {D m -> n}) -> u8 = 0\n"
    assertEquals(
      Namer.index(parsed(fixed.source.SourceFile.fromString("<unit>", data)))._2.map(d =>
        (d.code, d.span.start, d.message)
      ),
      List((DiagCode.T005, data.indexOf("{D m -> n}"), "a block of D, which is not a capability"))
    )

  test("Rule 6.2.f: a qualified call names the member by its capability's name, whatever the bound's block"):
    val code = blockCaps +
      "fn f(x: is Stack + {TaskQueue push -> enqueue}) -> is Stack + {TaskQueue push -> enqueue} =\n" +
      "    TaskQueue.push(x, 1)\n"
    assertEquals(resolved(code), List("TaskQueue.push"))

  test("Rule 6.2.f: a capability written twice with a block is T003 in extends and in an alias too"):
    for decl <- List("cap B extends TaskQueue + {TaskQueue -front}\n", "type B = TaskQueue + {TaskQueue -front}\n") do
      val code = blockCaps + decl
      assertEquals(
        Namer.index(parsed(fixed.source.SourceFile.fromString("<unit>", code)))._2.map(d => (d.code, d.span.start)),
        List((DiagCode.T003, code.indexOf("{TaskQueue -front}"))),
        decl
      )

  test("W062: a qualified call of a member the receiver's bound excludes warns; one it renames does not"):
    val caps = "cap Stack:\n    fn push(v: u8) -> Self\ncap TaskQueue:\n    fn push(v: u8) -> Self\n    fn size -> u8\n"
    val excluded = caps +
      "fn f(x: is Stack + {TaskQueue -push}) -> is Stack + {TaskQueue -push} = TaskQueue.push(x, 1)\n"
    assertEquals(
      diags(excluded),
      List(
        (
          DiagCode.W062,
          excluded.indexOf("TaskQueue.push(x"),
          "`TaskQueue.push` calls a member the receiver's bound excludes (`-push` on TaskQueue): drop the exclusion " +
            "from the bound, or drop the call"
        )
      )
    )
    val renamed = excluded.replace("{TaskQueue -push}", "{TaskQueue push -> enqueue}")
    assertEquals(diags(renamed), Nil, "a renamed member is called by its own qualified name")
    val other = caps + "fn h(x: is Stack + {TaskQueue -push}) -> u8 = TaskQueue.size(x)\n"
    assertEquals(diags(other), Nil, "a member the block keeps")
    val w062 = (code: String) => diags(code).collect { case (DiagCode.W062, _, m) => m.drop(m.indexOf("(`")) }
    val param = caps + "fn f(x: N is Stack + {TaskQueue -push}) -> N = TaskQueue.push(x, 1)\n"
    assertEquals(w062(param).size, 1, "a type parameter's bound")
    val both = "cap Q2 extends TaskQueue:\n    fn q -> u8\n" +
      param.replace("N is Stack + {TaskQueue -push}", "N is Stack + {TaskQueue -push} + Q2")
    assertEquals(w062(both), Nil, "another summand keeps the member")

  test("Rule 6.2.f: the short form counts instance methods, own and inherited, not static members"):
    val made = "cap Made:\n    Self.fn make() -> Self\n    fn value -> u8\n"
    val ok = made + "fn f(x: is {Made -> v}) -> u8 = x.v()\n"
    assertEquals(diags(ok), Nil, "`make` is static: `value` is the one instance method")
    val inExtends = made + "cap Made2 extends {Made -> v}:\n    fn w -> u8\nfn f(x: is Made2) -> u8 = x.v()\n"
    assertEquals(diags(inExtends), Nil, "the same in an extends block")
    val two = "cap Base:\n    fn base -> u8\ncap Kid extends Base:\n    fn own -> u8\n" +
      "fn g(x: is {Kid -> k}) -> u8 = 0\n"
    assertEquals(
      diags(two).map(d => (d._1, d._3)),
      List(DiagCode.T001 -> "`-> k` renames the one instance method of a capability, and Kid has 2"),
      "an own and an inherited instance method are two"
    )
