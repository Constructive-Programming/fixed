package fixed.backend

import fixed.backend.Atom.Var

/** How deep in loops each function is ([[Versions.depths]], `spec/compilation_model.md` Rule CM5.4), against a model that
  * follows every way to a function, of which the last counts.
  */
class DepthsSuite extends munit.FunSuite:

  /** Code that holds the closures of `codes`, and calls each of `calls` with the last of them. */
  private def fn(name: String, steps: List[Either[String, String]]): Fn =
    def cell(i: Int): Var = Var(s"x$i", CType.Boxed)
    val lets = steps.zipWithIndex.map[(Var, Rhs)] {
      case (Left(code), i)  => cell(i) -> Rhs.Closure(code, Nil)
      case (Right(call), i) => cell(i) -> Rhs.Call(call, List(cell(i - 1)), false)
    }
    Fn(name, Nil, CType.Unit, lets.foldRight(Expr.Ret(Atom.UnitC): Expr)((l, e) => Expr.Let(l._1, l._2, e)))

  /** The depths below each of `roots` over every simple path. */
  private def model(fns: List[Fn], roots: List[String]): Map[String, Int] =
    val lets = fns.map(f => f.name -> Core.lets(f.body)).toMap
    def from(f: String, k: Int, seen: Set[String]): Map[String, Int] =
      val own = lets.getOrElse(f, Nil)
      val steps = own.collect { case (_, Rhs.Call(g, as, _)) if g.contains(".fold[") => as }.flatten.toSet
      own.collect {
        case (x, Rhs.Closure(code, _, _)) if !seen(code) => from(code, if steps(x) then k + 1 else k, seen + code)
        case (_, Rhs.Call(h, _, _)) if Steps.isExplicit(h) && !seen(h) =>
          from(h, if f.contains(".fold[") then k + 1 else k, seen + h)
        case (_, Rhs.Call(g, _, _)) if Fusion.loop(g, f) && !FirstStep.isLater(g) && !seen(g) =>
          from(g, if g.startsWith(s"$f.") || Steps.origin(g) == Steps.origin(f) then k else k + 1, seen + g)
      }.foldLeft(Map(f -> k))(_ ++ _)
    roots.foldLeft(Map.empty)((m, f) => m ++ from(f, 0, Set(f)))

  test("Rule CM5.4: of several ways to a function the last in the code gives its depth"):
    val random = scala.util.Random(5)
    val codes = List("lambda.1", "lambda.2", "lambda.3")
    val loops = List("fused.1", "fused.1.up", "fused.2", "fused.2@1:lambda.1")
    val inlined = List("lambda.1@explicit", "lambda.2@explicit")
    val roots = List("main", "List of u64.fold[u64]", "other")
    val others = List(FirstStep.later("fused.1"), "List of u64.fold[u64]", "List of u64.fold[u64]")
    val deep =
      for _ <- 1 to 20000 yield
        val fns = (roots ++ codes ++ loops ++ inlined).map { name =>
          fn(
            name,
            List.fill(random.nextInt(4))(random.nextInt(3)).zipWithIndex.map {
              case (kind, i) if kind == 0 || i == 0 => Left(codes(random.nextInt(codes.size)))
              case (1, _)                           => Right((loops ++ inlined)(random.nextInt(6)))
              case _                                => Right(others(random.nextInt(others.size)))
            }
          )
        }
        val reached = fns.flatMap(f => Core.lets(f.body)).collect { case (_, Rhs.Closure(c, _, _)) => c }.toSet
        val called = fns.flatMap(f => Core.callees(f.body).filter(Fusion.loop(_, f.name))).toSet
        val starts = fns.map(_.name).filterNot(f => reached(f) || called(f) || Steps.isExplicit(f))
        val (want, got) = (model(fns, starts), Versions.depths(fns))
        assertEquals(got.filter((f, _) => want.contains(f)), want, fns.mkString("\n"))
        assert((got -- want.keys).keys.forall(_.contains('@')), "the others are copies")
        want.values.maxOption.getOrElse(0)
    assert(deep.exists(_ > 2) && deep.contains(0), "the graphs are of several depths")

  test("Rule CM5.4: closures that share code take no longer than their number"):
    val last = 2000
    val fns = fn("main", List(Left("lambda.0"))) ::
      (0 until last).toList.map(i => fn(s"lambda.$i", List(1, 2).map(d => Left(s"lambda.${math.min(i + d, last)}"))))
    assertEquals(Versions.depths(fns).size, 1 + 2 * (last + 1), "each closure has a direct copy")
