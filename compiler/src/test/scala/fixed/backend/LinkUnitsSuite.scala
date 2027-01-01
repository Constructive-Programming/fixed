package fixed.backend

/** How the LLVM IR of a program is divided by package (`spec/compilation_model.md` Rule CM8.9). */
class LinkUnitsSuite extends munit.FunSuite:

  private val types = "%fx.codes = type { ptr, ptr }\n"

  private def program(before: String = "", k: Int = 1) = types +
    "@str.07 = private constant [9 x i8] c\"@str.03 !7\"\n" +
    "@table = private constant [1 x ptr] [ptr @\"fx_u_show\"]\n" +
    "declare void @fx_print(ptr)\n" +
    s"define i8 @\"fx_u_main\"() {\nentry.$k:\n$before  %r.$k = call i64 @\"fx_u_sum:lib\"(ptr @str.07)\n  ret i8 0\n}\n" +
    "define internal i64 @\"fx_u_show\"() {\n  ret i64 1\n}\n" +
    s"define internal i64 @\"fx_u_sum:lib\"(ptr %x.$k) {\nentry.$k:\n  call void @fx_print(ptr @table), !fx !$k\n  ret i64 2\n}\n" +
    "define internal void @\"fx_u_own:lib\"() {\n  ret void\n}\n" + s"!$k = !{!\"!9 %x @y\"}\n"

  private val packages = List("app", "lib")

  test("Rule CM8.9: a unit has the functions of its package and what they name"):
    assertEquals(
      LinkUnits(program(), packages),
      List(
        "app" ->
          (types +
            "define i8 @\"fx_u_main\"() {\nv0:\n  %v1 = call i64 @\"fx_u_sum:lib\"(ptr @str.0)\n  ret i8 0\n}\n" +
            "define hidden i64 @\"fx_u_show\"() {\n  ret i64 1\n}\n" +
            "declare hidden i64 @\"fx_u_sum:lib\"(ptr %v0)\n@str.0 = private constant [9 x i8] c\"@str.03 !7\"\n"),
        "lib" ->
          (types +
            "define hidden i64 @\"fx_u_sum:lib\"(ptr %v0) {\nv1:\n  call void @fx_print(ptr @table), !fx !0\n  ret i64 2\n}\n" +
            "define internal void @\"fx_u_own:lib\"() {\n  ret void\n}\n" +
            "declare void @fx_print(ptr)\n@table = private constant [1 x ptr] [ptr @\"fx_u_show\"]\n" +
            "!0 = !{!\"!9 %x @y\"}\ndeclare hidden i64 @\"fx_u_show\"()\n")
      )
    )

  test("Rule CM8.9: an edit of one package changes no name in the unit of another"):
    val edited = LinkUnits(program("  call void @fx_print(ptr @str.07)\n", k = 5), packages).toMap
    val before = LinkUnits(program(), packages).toMap
    assertEquals(edited("lib"), before("lib"))
    assertNotEquals(edited("app"), before("app"))

  test("Rule CM8.9: a constant cell more in one package renumbers none in the unit of another"):
    def cells(ks: Int*) = ks.map(k => s"@static.$k = private constant [1 x i64] [i64 7]\n").mkString
    def one(own: Int, before: String) =
      program(before).replace("  ret i64 2", s"  call void @fx_print(ptr @static.$own)\n  ret i64 2")
    val edited = one(1, "  call void @fx_print(ptr @static.0)\n") + cells(0, 1)
    assertEquals(
      LinkUnits(edited, packages).toMap.apply("lib"),
      LinkUnits(one(0, "") + cells(0), packages).toMap.apply("lib")
    )

  test("Rule CM8.9: a package whose name ends in that of another has its own functions"):
    val ir = types + List("app::a", "my_lib::b", "my.lib::c", "lib::d").map(n =>
      s"define i64 @\"$n\"() {\n  ret i64 1\n}\n"
    ).mkString
    val units = LinkUnits(ir, List("app", "lib", "my_lib", "my.lib"))
    assertEquals(
      units.map((p, text) => p -> text.linesIterator.count(_.startsWith("define"))).toSet,
      Set("app" -> 1, "lib" -> 1, "my_lib" -> 1, "my.lib" -> 1)
    )
    assert(units.toMap.apply("lib").contains("lib::d"))

  test("Rule CM8.9: a program is one unit if two would have the same variable"):
    val both = program("  store i8 1, ptr @once\n").replace("  ret i64 2", "  store i8 1, ptr @once\n  ret i64 2") +
      "@once = internal global i8 0\n"
    assertEquals(LinkUnits(both, packages), List("app" -> both))
