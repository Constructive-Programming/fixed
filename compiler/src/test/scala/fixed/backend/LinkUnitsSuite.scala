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

  test("Rule CM8.9: a program is one unit if two would have the same variable"):
    val both = program("  store i8 1, ptr @once\n").replace("  ret i64 2", "  store i8 1, ptr @once\n  ret i64 2") +
      "@once = internal global i8 0\n"
    assertEquals(LinkUnits(both, packages), List("app" -> both))
