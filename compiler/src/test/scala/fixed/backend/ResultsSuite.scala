package fixed.backend

/** Which functions lend their result, and what that spares ([[Results]], `spec/memory_management.md` Rule PR8.5).
  * `modes/lent_results` runs such functions in every mode, and `formal/Fixed/Counting` checks the counts.
  */
class ResultsSuite extends munit.FunSuite, EmitHarness:

  private val data = header + "data Person(name: String, age: u64)\n\n" +
    "data Names:\n    Nobody\n    Somebody(name: String, others: Names)\n\n" +
    "fn words(n: u64) -> Array of String = Updating.tabulate(n, (i) -> i.show())\n\n" +
    "fn people(n: u64) -> Array of Person = Updating.tabulate(n, (i) -> Person.Person(i.show(), i))\n\n" +
    "fn same(a: String, b: String) -> u64 = if a == b: 1 else: 0\n\n"

  private def program(before: String, lines: String*): String =
    data + before +
      "\n\nfn main() -> () with Console =\n    let ns = Names.Somebody(\"a\".concat(1.show()), Names.Nobody)\n" +
      lines.map(l => s"    $l\n").mkString

  private def built(src: String, clones: Boolean = true): Lending.Prepared =
    Lending(
      Backend.analyse(
        Native.compiled("<unit>", src),
        budget = if clones then Versions.budget else 0,
        scalar = clones
      ).fold(ds => fail(s"lowering failed: $ds"), identity),
      frames = true
    )

  /** The parameters that `f` lends its result out of, where `main` reads the result, and goes on using the argument. */
  private def lends(f: String): Set[Int] =
    val name = f.stripPrefix("rec ").stripPrefix("fn ").takeWhile(_ != '(')
    built(program(f, s"Console.printLine($name(ns, \"b\").concat($name(ns, \"c\")))"), clones = false).lends(name)

  test("Rule PR8.5: a function lends its result where every path gives a part of what it borrows, or a constant"):
    val of = (some: String, none: String) =>
      s"(ns: Names, s: String) -> String =\n    match ns:\n        Names.Somebody(n, _) => $some\n" +
        s"        Names.Nobody => $none"
    assertEquals(lends("fn name" + of("n", "\"none\"")), Set(0))
    assertEquals(lends("fn name" + of("if s == \"b\": n else: \"other\"", "\"none\"")), Set(0))
    assertEquals(
      lends("rec fn name(ns: Names, s: String) -> String =\n    match ns:\n" +
        "        Names.Somebody(n, more) => if n == s: name(more, s) else: n\n        Names.Nobody => \"none\""),
      Set(0)
    )
    assertEquals(lends("fn name" + of("n.concat(\"!\")", "\"none\"")), Set.empty[Int])
    assertEquals(lends("fn name" + of("n", "s.concat(\"!\")")), Set.empty[Int])
    assertEquals(lends("fn name" + of("n", "s")), Set.empty[Int], "it owns what it returns whole")

  private val words = "let xs = words(1000)"
  private val people = "let xs = people(1000)"
  private val (inWords, inPeople) =
    ("xs.fold(0, (n, x) -> n.wrappingAdd(same(x, \"7\")))", "xs.fold(0, (n, x) -> n.wrappingAdd(same(x.name, \"7\")))")
  private def shown(e: String): String = s"Console.printLine($e.show())"

  test("Rule PR8.5: a fold over an array of strings, or of records with strings, counts none of them"):
    val mode = Mode.Default.copy(parallel = false)
    List("words" -> (words, inWords), "people" -> (people, inPeople)).foreach { case (name, (made, read)) =>
      val (fold, size) = List(read, "xs.size()").map(e =>
        val (code, _, err) = run(s"results_$name", program("", made, shown(e)), "", mode)
        assertEquals(code, 0, err)
        val counts = Native.counters(err)
        (counts("dups"), counts("drops"))
      ) match
        case List(a, b) => (a, b)
        case other      => fail(s"two runs expected: $other")
      assertEquals(fold, size, name)
    }

  test("Rule PR8.5: a fold, a map and the members of `Parallel` run in lanes over what holds references"):
    List(words -> inWords, people -> inPeople).foreach((made, read) =>
      assert(ir("results_cut", program("", made, shown(read)), Mode.Default).contains("#runs"), read)
    )
    List(
      words -> "xs.map((x) -> x.concat(\"!\")).size()",
      people -> "xs.map((x) -> x.age).size()",
      words -> "xs.parMap((x) -> x.concat(\"!\")).size()",
      people -> "xs.parFoldMap((x) -> x.name.concat(\"!\"))",
      words -> "xs.parFoldMap((x) -> if x == \"7\": \"seven\" else: \"\")"
    ).foreach { (made, e) =>
      val p = built(program("", made, shown(e)))
      assertEquals(Lanes.calls(p).values.flatten.flatMap(_.refused).toList, Nil, e)
      assertEquals(Forks.refusals(p).map(_.message), Nil, e)
    }

  test("Rule PR8.5: a part that a lane keeps in what it makes is still counted, so the site is refused"):
    val kept = built(program("", words, shown("xs.parFoldMap((x) -> x)")))
    assert(Forks.refusals(kept).exists(_.message.contains("changes the count of a value of type `String`")))

  /** The text grows in place only where its last owner gives it to the `concat`: never what another value still holds. */
  test("Rules PR8.5, PR8.2.b: a part that is lent does not grow in the value it is a part of"):
    val dotted = "fn dotted(s: String) -> String = s.concat(\".\")\n\n" +
      "fn name(ns: Names) -> String =\n    match ns:\n        Names.Somebody(n, _) => n\n        Names.Nobody => \"\"\n\n" +
      "rec fn dots(s: String, n: u64) -> String = if n == 0: s else: dots(dotted(s), n.wrappingSub(1))"
    val src = program(
      dotted,
      "Console.printLine(dotted(name(ns)))",
      "Console.printLine(dots(name(ns), 3).concat(name(ns)))",
      "Console.printLine(words(9).map((w) -> dotted(w)).fold(\"\", (t, w) -> t.concat(w)))"
    )
    val _ = check("results_grow", src, "a1.\na1...a1\n0.1.2.3.4.5.6.7.8.\n", in = modes ++ cellModes)
