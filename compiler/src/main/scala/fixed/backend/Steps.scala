package fixed.backend

import scala.collection.mutable

/** Direct calls of known closures. Where a function passes a closure it builds (its code known)
  * to a parameter that the callee only calls, or passes on to such a parameter, and the callee
  * calls it in a loop, the call goes to a copy of the callee for those codes, `g@k:code,…`, in
  * which each call of the closure is a direct call of a copy of its code, `code@direct`: an
  * ordinary function, which `clang` may inline, whose parameters may be borrowed ([[Consume]]).
  * The closure is still built and passed: the copy reads its captures from it. A fold's step
  * called through its closure per element so becomes a direct call. Copies are of the original
  * functions, keyed by function and codes, so there are finitely many; a copy keeps its function's
  * parameters and name as a prefix (`Memory` reads it). A `fip fn` is not copied: its versions
  * are fixed by its check (Rule CM5.5).
  *
  * A loop is copied only where its function has at most `maxSize` Core lets; with none, nothing is
  * copied. Copies are not charged to the clone budget (Rule CM5.3).
  */
object Steps:

  /** The default `--max-step-inline-size`, above the largest loop measured (`spec/memory_management.md` §10.6). */
  val defaultSize = 32

  /** The direct copy of closure code `code`. */
  def direct(code: String): String = s"$code@direct"

  /** The function a copy (`f@…`) copies, or `f` itself. */
  def origin(f: String): String = f.takeWhile(_ != '@')

  def apply(fns: List[Fn], fip: String => Boolean = _ => false, maxSize: Option[Int] = Some(defaultSize)): List[Fn] =
    val byName = fns.map(f => f.name -> f).toMap
    val small = (g: String) => maxSize.exists(Core.lets(byName(g).body).size <= _) && !fip(g)
    val only = looping(calledOnly(fns, byName).filter((g, _) => small(g)), byName)
    val made = mutable.LinkedHashMap.empty[String, Fn]
    val ids = Iterator.from(1)

    /** `name`, a copy of `f` with body `body`, made once; `f` stands in while `body` is made, so
      * that a copy reaching itself names itself.
      */
    def once(name: String, f: Fn)(body: => Expr): String =
      if !made.contains(name) then
        made(name) = f
        made(name) = f.copy(name = name, body = body)
      name

    /** The direct copy of `code`: the one lowering made for a nested function that calls itself, else made here. */
    def directCopy(code: Fn): String =
      if byName.contains(direct(code.name)) then direct(code.name)
      else once(direct(code.name), code)(rewrite(code.body, Map.empty))

    def copy(g: String, spec: List[(Int, String)]): String =
      val f = byName(g)
      once(s"$g@${spec.map((k, c) => s"$k:$c").mkString(",")}", f)(
        rewrite(f.body, spec.map((k, c) => f.params(k) -> c).toMap)
      )

    /** `x = cc` then `rest`, with the closure call `cc` replaced by a direct call of
      * `directCopy(code)`. A slot passed where the code takes a known type, or returned where the
      * caller expects one, is moved into that type first (Rule CM3.3); a known type passed or
      * returned as a slot is widened or narrowed by the call itself ([[EmitLLVM]]); a slot meets
      * a slot unchanged. Fresh names carry `$`, which no lowered variable has.
      */
    def call(x: Atom.Var, code: Fn, cc: Rhs.CallClosure, rest: Expr): Expr =
      def fresh(t: CType): Atom.Var = Atom.Var(s"step$$${ids.next()}", t)
      def narrowed(a: CType, p: CType) = a.slot && !p.slot
      val moved: List[(Atom, Option[(Atom.Var, Atom)])] = cc.args.zip(code.params.tail).map((a, p) =>
        if !narrowed(a.tpe, p.ctype) then (a, None)
        else
          val v = fresh(p.ctype)
          (v, Some(v -> a))
      )
      val r = if narrowed(x.ctype, code.ret) then fresh(code.ret) else x
      val after = if r == x then rest else Expr.Let(x, Rhs.Move(r), rest)
      val called = Expr.Let(r, Rhs.Call(directCopy(code), cc.closure :: moved.map(_._1), runtime = false), after)
      moved.flatMap(_._2).foldRight(called)((va, e) => Expr.Let(va._1, Rhs.Move(va._2), e))

    def rewrite(e: Expr, known: Map[Atom.Var, String]): Expr =
      e match
        case Expr.Let(x, cc @ Rhs.CallClosure(c: Atom.Var, _, _), body) if known.contains(c) =>
          call(x, byName(known(c)), cc, rewrite(body, known))
        case Expr.Let(x, rhs, body) =>
          val inner = known ++
            (rhs match
              case Rhs.Closure(code, _, _) if byName.contains(code) => Map(x -> code)
              case _                                                => Map.empty)
          val rhs2 = rhs match
            case Rhs.Call(g, as, false) if byName.contains(g) =>
              val spec =
                as.zipWithIndex.collect { case (v: Atom.Var, k) if known.contains(v) && only((g, k)) => k -> known(v) }
              if spec.isEmpty then rhs else Rhs.Call(copy(g, spec), as, runtime = false)
            case other => other.mapBranches(rewrite(_, known))
          Expr.Let(x, rhs2, rewrite(body, inner))
        case Expr.Dup(x, b)  => Expr.Dup(x, rewrite(b, known))
        case Expr.Drop(x, b) => Expr.Drop(x, rewrite(b, known))
        case Expr.Ret(_)     => e

    val rewritten = fns.map(f => f.copy(body = rewrite(f.body, Map.empty)))
    rewritten ++ made.values

  private type Pairs = Set[(String, Int)]

  /** The (function, parameter index) pairs whose parameter is a reference that the function only
    * calls as a closure, or passes on to such a parameter: the greatest such set.
    */
  private def calledOnly(fns: List[Fn], byName: Map[String, Fn]): Pairs =
    Core.fix(fns.flatMap(f => f.params.zipWithIndex.collect { case (p, k) if p.ctype.boxed => (f.name, k) }).toSet)(
      set => set.filter((g, k) => fits(byName(g), byName(g).params(k), set))
    )

  /** Those of `only` whose closure is called in a loop: the function calls itself, or passes the
    * closure on to such a parameter. Elsewhere it is called once per call, so it is left alone.
    */
  private def looping(only: Pairs, byName: Map[String, Fn]): Pairs =
    Core.fix(Set.empty: Pairs)(set =>
      only.filter { (g, k) =>
        val f = byName(g)
        Core.lets(f.body).exists {
          case (_, Rhs.Call(h, as, false)) => h == g ||
            as.zipWithIndex.exists((a, j) => a == f.params(k) && set((h, j)))
          case _ => false
        }
      }
    )

  private def fits(f: Fn, p: Atom.Var, set: Pairs): Boolean =
    val all = Core.operands(f.body).flatMap(Core.vars).count(_ == p)
    val fine = Core.lets(f.body).map(_._2).map {
      case Rhs.CallClosure(c, as, _) if c == p && !as.contains(p) => 1
      case Rhs.Call(g, as, false) => as.zipWithIndex.count((a, k) => a == p && set((g, k)))
      case _                      => 0
    }.sum
    all == fine
