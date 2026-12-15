package fixed.backend

import fixed.ast.Trees
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The `fip` contract (`spec/memory_management.md` §18; `docs/plans/phase-3.4-qtt.md` 3.4.M5),
  * checked on what M10 inferred for each `fip fn` and every function it reaches:
  *
  *   1. no `Heap` or `Region` allocation (Rule MM18.1(1));
  *   2. no reference-count operation: no call of a shared version, no call of a closure the
  *      compiler cannot see or through a capability table, and no `dup` or `drop` of a value of
  *      parameter type, which goes through its witness (Rule MM18.1(2), Rule CM4.7);
  *   3. no evacuation: no copy (Rule MM18.1(3));
  *   4. no drop list: none exists before Phase 4 region lowering, so nothing to check;
  *   5. bounded scratch: no `Frame` allocation in a function that calls itself, other than a
  *      derived loop, whose step resets per step (Rule MM18.1(5)).
  *
  * `fip(strict)` adds: every allocation reuses a consumed cell (Rule MM18.2(1)), and no tree fold,
  * which is not a loop (Rule MM18.2(2)).
  *
  * A reused parameter is `exclusive` by construction of demand inference, so Rule MM18.3's `E071`
  * cannot arise from inference; a caller holding a shared value calls the `fip fn`'s shared entry
  * (`spec/compilation_model.md` Rule CM5.5), whose copy is an evacuation reached from the caller.
  */
object FipCheck:

  def apply(a: Analysed): List[Diagnostic] =
    a.fips.toList.sortBy(_._1).flatMap((fn, level) => violations(a, fn, level)).distinct

  private def violations(a: Analysed, fn: String, level: Trees.Fip): List[Diagnostic] =
    val byName = a.fns.map(f => f.name -> f).toMap
    val reached = Core.reach(Set(fn), byName)
    val named = (v: String) => a.described(v).getOrElse(s"`$v`")
    def error(item: String, at: Span, why: String) =
      Diagnostic(Severity.Error, DiagCode.E110, at, s"fip contract of `$fn` violated: $item: $why")
    val allocations = reached.toList.sorted.flatMap(f => a.memory.allocations.getOrElse(f, Nil).map(f -> _))
    val calls = reached.toList.sorted.flatMap(f =>
      byName.get(f).toList.flatMap(g => Core.lets(g.body).map((x, rhs) => f -> (x.name, rhs)))
    )

    /** A cell built unconditionally in the memory of a consumed one allocates nothing (Rule MM18.1(1)). */
    val inPlace = calls.collect { case (f, (x, Rhs.Reuse(_, _, _, true))) => (f, x) }.toSet
    val heap = allocations.collect {
      case (f, x)
          if !inPlace((f, x.name)) &&
            (x.cls match {
              case LifetimeClass.Heap | _: LifetimeClass.Region => true; case _ => false
            }) =>
        error(
          "heap allocation (Rule MM18.1(1))",
          x.span,
          s"${named(x.name)} in `$f` is ${x.cls.show}; ${x.reasons.mkString("; ")}"
        )
    }
    val rc = calls.collect {
      case (f, (x, Rhs.Call(g, _, false))) if g.contains(".copy[") =>
        error("evacuation (Rule MM18.1(3))", a.spans(x), s"`$f` copies a shared value with `$g`")
      case (f, (x, Rhs.Call(g, _, false))) if byName.get(g).flatMap(_.version).exists(_.conditional) =>
        error(
          "reference-count operation (Rule MM18.1(2))",
          a.spans(x),
          s"`$f` calls `$g`, which reuses only after a count test"
        )
      case (f, (x, _: Rhs.CallClosure)) =>
        error("reference-count operation (Rule MM18.1(2))", a.spans(x), s"`$f` calls a closure the compiler cannot see")
      case (f, (x, _: Rhs.CallTable)) =>
        error("reference-count operation (Rule CM4.7)", a.spans(x), s"`$f` calls a member through a capability table")
    }
    val witnessed = reached.toList.sorted.flatMap(f => byName.get(f).toList).flatMap { g =>
      Core.witnessOps(Rc(g).body).map(v =>
        error(
          "reference-count operation (Rule CM4.7)",
          a.spans(v.name),
          s"`${g.name}` duplicates or drops ${named(v.name)}"
        )
      )
    }
    val scratch = allocations.collect {
      case (f, x @ Allocation(_, _: LifetimeClass.Frame, _, _, _))
          if !loop(f) && Core.reach(Core.callees(byName(f).body), byName)(f) =>
        error(
          "unbounded scratch (Rule MM18.1(5))",
          x.span,
          s"${named(x.name)} is allocated on every call of recursive `$f`"
        )
    }
    val strict =
      if level != Trees.Fip.Strict then Nil
      else
        val reused = (f: String) => a.demands.reuses.getOrElse(byName.get(f).fold(f)(_.instance), Map.empty).keySet
        allocations.collect {
          case (f, x) if !reused(f)(x.name) =>
            error(
              "allocation without reuse (Rule MM18.2(1))",
              x.span,
              s"${named(x.name)} in `$f` reuses no consumed cell"
            )
        } ++ reached.toList.sorted.flatMap(f => a.memory.forks.getOrElse(f, Nil)).collect {
          case k if k.tree =>
            error("not a loop (Rule MM18.2(2))", k.span, s"`${k.loop}` is a tree fold")
        }
    heap ++ rc ++ witnessed ++ scratch ++ strict

  /** The count operations left in the reference-counted code `fns` of each `fip fn` and of every
    * function it reaches (Rule MM18.1(2), the owner's decision "E17. A"): a `dup` or `drop` of a
    * reference, and the end of a cell a `match` took apart that releases a counted field it did not
    * move ([[Rc]]'s `fx_drop_moved` and reuse tokens). The free of that cell is allowed; a static
    * value takes none. A `dup` or `drop` through a witness is [[violations]]'.
    */
  def counts(a: Analysed, fns: List[Fn]): List[Diagnostic] =
    val byName = fns.map(f => f.name -> f).toMap
    a.fips.toList.sortBy(_._1).flatMap { (fip, _) =>
      val reached = Core.reach(Set(fip), byName).toList.sorted.flatMap(byName.get)
      Counted(a, fip, fip).erased(byName.get(fip)) ++
        reached.flatMap(g => Counted(a, fip, g.name).ops(g.body, Map.empty))
    }.distinct

  private val ends = Set("fx_drop_moved", "fx_reuse_moved", "fx_reuse_excl_moved", "fx_reuse", "fx_reuse_excl")

  /** The count operations of function `g`, which `fip fn` `fip` reaches. */
  final private case class Counted(a: Analysed, fip: String, g: String):

    /** The reference parameters of `fip` that erasure removed from its code `f`: its callers drop them. */
    def erased(f: Option[Fn]): List[Diagnostic] =
      val kept = f.fold(Set.empty[Atom.Var])(_.params.toSet)
      a.fns.find(_.name == fip).toList.flatMap(_.params.filter(p => p.ctype == CType.Boxed && !kept(p)))
        .map(p => error(p, s"drops ${name(p)}: it is not used"))

    /** The count operations of `e`; `tags`: the variant each enclosing `Switch` took for its scrutinee; `read`: the
      * fields read so far that nothing after uses, each with its cell and slot.
      */
    def ops(e: Expr, tags: Map[String, Int], read: Map[Atom.Var, (Atom.Var, Int)] = Map.empty): List[Diagnostic] =
      e match
        case Expr.Dup(v, b) if v.ctype == CType.Boxed =>
          error(v, s"duplicates ${name(v)}: it is used more than once") :: ops(b, tags, read)
        case Expr.Drop(v, b) if v.ctype == CType.Boxed && !Rc.token(v) =>
          val unused = read.get(v).flatMap((x, slot) => field(x, tags, slot).map(error(x, _)))
          unused.getOrElse(error(v, s"drops ${name(v)}: it is not used")) :: ops(b, tags, read)
        case Expr.Dup(_, b)                                                          => ops(b, tags, read)
        case Expr.Drop(_, b)                                                         => ops(b, tags, read)
        case Expr.Ret(_)                                                             => Nil
        case Expr.Let(_, Rhs.Call(end, (x: Atom.Var) :: rest, true), b) if ends(end) =>
          val moved = rest.collectFirst { case Atom.IntC(m, _) => m.toInt }.getOrElse(0)
          val dropped = a.fields(x.name, tags.get(x.name)).getOrElse(Nil).filter((slot, _) => (moved & 1 << slot) == 0)
          dropped.flatMap((slot, _) => field(x, tags, slot)).map(error(x, _)) ++ ops(b, tags, read)
        case Expr.Let(_, Rhs.Switch(s: Atom.Var, cases), b) =>
          cases.flatMap((tag, c) => ops(c, tags.updated(s.name, tag), read)) ++ ops(b, tags, read)
        case Expr.Let(f, Rhs.Field(x: Atom.Var, slot), b) =>
          ops(b, tags, if Core.operands(b).contains(f) then read else read.updated(f, (x, slot)))
        case Expr.Let(_, rhs, b) => Core.branches(rhs).flatMap(ops(_, tags, read)) ++ ops(b, tags, read)

    /** What is wrong with the counted field in `slot` of cell `x` being released with it; none for a slot not counted. */
    private def field(x: Atom.Var, tags: Map[String, Int], slot: Int): Option[String] =
      a.fields(x.name, tags.get(x.name)).flatMap(_.collectFirst { case (`slot`, f) =>
        s"drops the field `$f` of ${name(x)}, which it took apart without using it"
      })

    /** `E110` for count operation `what` on `v`. */
    private def error(v: Atom.Var, what: String) =
      val where = if g == fip then s"`$fip`" else s"`$fip` reaches `$g`, which"
      Diagnostic(
        Severity.Error,
        DiagCode.E110,
        a.spans(v.name),
        s"fip contract of `$fip` violated: reference-count operation (Rule MM18.1(2)): $where $what",
        Some("use the value exactly once, take it apart with `match`, or drop `fip`")
      )

    /** `v` in a message: its name where the program wrote it, and what it is. */
    private def name(v: Atom.Var): String =
      val base = v.name.takeWhile(_ != '.')
      a.described(v.name).fold(s"`$base`")(d => if compilerMade(base) then d else s"`$base`, $d")

  /** The bases of the variables the compiler makes, which a message does not name. */
  private val compilerMade = Set("t", "f", "copy", "cell", "case", "res", "r", "y", "env", "s")

  /** A derived loop: its recursion is structural, and its step's scratch resets per step. */
  private def loop(f: String): Boolean = Seq(".fold[", ".unfold[", ".foldLeft[", ".map[", ".copy[").exists(f.contains)
