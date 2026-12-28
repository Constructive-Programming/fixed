package fixed.backend

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.SymbolId
import fixed.typer.{Resolution, Stdlib}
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
  * cannot arise from inference; a caller that cannot give the `fip fn` the value exclusively is
  * refused at the call (Rule MM18.3, `FipCalls`).
  */
object FipCheck:

  /** A `fip fn` the program declares: its name, position, whether it is generic (with a type parameter or an
    * anonymously bounded parameter, it has code only as an instance), and the top-level function it is nested in.
    */
  final case class Declared(name: String, at: Span, generic: Boolean, in: Option[String])

  /** The `fip fn`s `unit` declares, at top level or nested, in source order. */
  def declared(unit: CompilationUnit): List[Declared] =
    val symbols = unit.symbols
    val generic = TypeOps.polymorphic(symbols, _)
    Stdlib.functions(unit.tree, symbols).toList.flatMap { (id, d) =>
      val outer = symbols(id).name
      val nested = d.body.toList.flatMap(Trees.subtrees).collect {
        case f: Trees.FnDecl if f.fip.isDefined =>
          val ids = unit.resolutionOf(f).collect { case Resolution.NestedFn(n) => n }
          Declared(f.name, f.span, ids.exists(generic), Some(outer))
      }
      Option.when(d.fip.isDefined)(Declared(outer, d.span, generic(id), None)).toList ++ nested
    }.sortBy(_.at.start)

  /** `W114` at each `fip fn` of `declared` that `a`, the analysis the check read, has no code of: a generic one with
    * no instance, an extra root that did not lower ([[Analysed.unlowered]]), a nested one whose enclosing function
    * was not lowered, or a generic nested one.
    */
  def unchecked(declared: List[Declared], a: Analysed): List[Diagnostic] =
    declared.flatMap { d =>
      val why = d match
        case Declared(f, _, false, None) => a.unlowered.get(f)
        case Declared(f, _, true, None)  =>
          Option.unless(a.fips.keys.exists(k => k == f || k.startsWith(s"$f[")))("the program has no instance of it")
        case Declared(_, at, _, Some(_)) if a.nested.values.exists(_._2 == at) => None
        case Declared(_, _, true, Some(_))      => Some("a generic nested function has no instance of its own")
        case Declared(_, _, false, Some(outer)) =>
          val lowered = a.fns.exists(f => f.name == outer || f.name.startsWith(s"$outer["))
          Some(a.unlowered.getOrElse(
            outer,
            if lowered then s"`$outer` is lowered only at its type parameters" else s"nothing calls `$outer`"
          ))
      why.map(w => Diagnostic(Severity.Warning, DiagCode.W114, d.at, s"`${d.name}` is `fip` and was not checked: $w"))
    }

  def apply(a: Analysed): List[Diagnostic] =
    a.fips.toList.sortBy(_._1).flatMap((fn, level) => violations(a, fn, level)).distinct

  private def violations(a: Analysed, fn: String, level: Trees.Fip): List[Diagnostic] =
    val byName = a.fns.map(f => f.name -> f).toMap
    val judgeable = (g: String) => !DiagnosticRuntime.isPrinter(g) && !Dispatch.calls(g)
    val reached = Core.reach(Set(fn), byName.view.filterKeys(judgeable).toMap).filter(judgeable)
    judged(a, byName, fn, reached)(violationsIn(a, fn, level, byName, _))

  /** The violations in the functions `reached`, which `fip fn` `fn` reaches. */
  private def violationsIn(
      a: Analysed,
      fn: String,
      level: Trees.Fip,
      byName: Map[String, Fn],
      reached: Set[String]
  ): List[Diagnostic] =
    val named = (v: String) => a.described(v).getOrElse(s"`$v`")
    val fnName = (f: String) => s"`${a.shown(f)}`"
    def error(item: String, at: Span, why: String) = broken(a, fn, at, s"$item: $why")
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
              case LifetimeClass.Heap | _: LifetimeClass.Region | _: LifetimeClass.DestOf => true; case _ => false
            }) =>
        error(
          "heap allocation (Rule MM18.1(1))",
          x.span,
          s"${named(x.name)} in ${fnName(f)} is ${x.cls.show}; ${x.reasons.mkString("; ")}"
        )
    }
    val unseen = (rhs: Rhs) =>
      rhs match
        case Rhs.Call(g, _, false) => Dispatch.calls(g)
        case _: Rhs.CallClosure    => true
        case _                     => false
    val rc = calls.collect {
      case (f, (x, rhs)) if unseen(rhs) =>
        error(
          "reference-count operation (Rule MM18.1(2))",
          a.spans(x),
          s"${fnName(f)} calls a closure the compiler cannot see"
        )
      case (f, (x, Rhs.Call(g, _, false))) if byName.get(g).flatMap(_.version).exists(_.conditional) =>
        error(
          "reference-count operation (Rule MM18.1(2))",
          a.spans(x),
          s"${fnName(f)} calls ${fnName(g)}, which reuses only after a count test"
        )
      case (f, (x, _: Rhs.CallTable)) =>
        error(
          "reference-count operation (Rule CM4.7)",
          a.spans(x),
          s"${fnName(f)} calls a member through a capability table"
        )
    }
    val witnessed = reached.toList.sorted.flatMap(f => byName.get(f).toList).flatMap { g =>
      Core.witnessOps(Rc(g).body).map(v =>
        error(
          "reference-count operation (Rule CM4.7)",
          a.spans(v.name),
          s"${fnName(g.name)} duplicates or drops ${named(v.name)}"
        )
      )
    }
    val scratch = allocations.collect {
      case (f, x @ Allocation(_, _: LifetimeClass.Frame, _, _, _))
          if !loop(f) && Core.reach(Core.callees(byName(f).body), byName)(f) =>
        error(
          "unbounded scratch (Rule MM18.1(5))",
          x.span,
          s"${named(x.name)} is allocated on every call of recursive ${fnName(f)}"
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
              s"${named(x.name)} in ${fnName(f)} reuses no consumed cell"
            )
        } ++ reached.toList.sorted.flatMap(f => a.memory.forks.getOrElse(f, Nil)).collect {
          case k if k.tree =>
            error("not a loop (Rule MM18.2(2))", k.span, s"`${k.loop}` is a tree fold")
        }
    heap ++ rc ++ witnessed ++ scratch ++ strict

  /** `E110` for `fip fn` `fn` at `at`, `what` naming the rule item and the reason; at the declaration of a nested one
    * when the code has no position.
    */
  private[backend] def broken(a: Analysed, fn: String, at: Span, what: String): Diagnostic =
    val where = if at == Span.NoSpan then a.nested.get(Steps.origin(fn)).map(_._2).getOrElse(at) else at
    Diagnostic(Severity.Error, DiagCode.E110, where, s"fip contract of `${a.shown(fn)}` violated: $what")

  /** Variable `v` in a message: its name where the program wrote it (a variable lowering made, by the name a `let` or
    * a pattern gave it), and what it is ("`l`, a value of type `L`"); "a value" if neither is known.
    */
  private[backend] def value(a: Analysed, v: Atom.Var): String =
    val base = v.name.takeWhile(_ != '.')
    val named = (if compilerMade(base) then a.named(v.name) else Some(base)).map(n => s"`$n`")
    (named ++ a.valued(v.name)).mkString(", ") match
      case "" => "a value"
      case s  => s

  /** Where variable `x` of function `f` is bound, else where `f`'s body is, else `fip fn` `fip`'s: compiler-made
    * variables and functions have no position.
    */
  private[backend] def at(a: Analysed, x: Atom.Var, f: Fn, fip: String): Span =
    List(x.name, Steps.origin(f.instance), fip).map(a.spans).find(_ != Span.NoSpan).getOrElse(Span.NoSpan)

  /** Whether `c` is the closure that `f`, the code of a nested `fip fn` or its direct copy, receives. */
  private def receives(a: Analysed, f: String, c: Atom): Boolean =
    a.nested.contains(Steps.origin(f)) &&
      a.fns.find(_.name == Regions.origin(f)).exists(_.params.headOption.contains(c))

  /** The count operations left in the reference-counted code `fns` of each `fip fn` and of every
    * function it reaches (Rule MM18.1(2), the owner's decision "E17. A"): a `dup` or `drop` of a
    * reference, and the end of a cell a `match` took apart that releases a counted field it did not
    * move ([[Rc]]'s `fx_drop_moved` and reuse tokens). The free of that cell is allowed; a static
    * value takes none. A `dup` or `drop` through a witness is [[violations]]'.
    */
  def counts(a: Analysed, fns: List[Fn]): List[Diagnostic] =
    val statics = StaticStrings(fns)
    a.fips.keys.toList.sorted.flatMap(fip => Counted(a, fip, fip).erased(fns.find(_.name == fip))) ++
      eachFip(a, fns)((fip, _, reached) =>
        reached.flatMap(g => Counted(a, fip, g.name, statics).ops(g.body, Map.empty))
      )

  /** What `check` finds for each `fip fn` of `a`, given the functions `fns` by name and those the `fip fn` reaches. */
  private[backend] def eachFip(a: Analysed, fns: List[Fn])(
      check: (String, Map[String, Fn], List[Fn]) => List[Diagnostic]
  ): List[Diagnostic] =
    val byName = fns.map(f => f.name -> f).toMap
    val judgeable = byName.filterNot((g, _) => DiagnosticRuntime.isPrinter(g))
    a.fips.keys.toList.sorted.flatMap(fip =>
      judged(a, byName, fip, Core.reach(Set(fip), judgeable).filterNot(DiagnosticRuntime.isPrinter))(among =>
        check(fip, byName, among.toList.sorted.flatMap(byName.get))
      )
    ).distinct

  /** What `check` finds in the functions `reached` of `fip`. What it finds in the prelude's code is one error, at the
    * program's call of it: that code is not the program's to change, and its names say nothing to it.
    */
  private def judged(a: Analysed, byName: Map[String, Fn], fip: String, reached: Set[String])(
      check: Set[String] => List[Diagnostic]
  ): List[Diagnostic] =
    val placed = reached.map(f => f -> byName.get(f).fold(Span.NoSpan)(g => a.spans(Steps.origin(g.instance))))
      .filter(_._2 != Span.NoSpan)
    val (library, own) = placed.partition(_._2.file.exists(_.library))
    val prelude = library.map(_._1) - fip
    val ours = Core.reach(own.map(_._1) + fip, byName -- prelude) & reached -- prelude
    val inPrelude =
      for
        f <- ours.toList.sorted.flatMap(byName.get)
        (x, rhs) <- Core.lets(f.body) if Core.branches(rhs).isEmpty
        g <- Core.callees(Expr.Let(x, rhs, Expr.Ret(Atom.UnitC))).filter(prelude)
        if check((Core.reach(Set(g), byName) & reached) -- ours).nonEmpty
      yield broken(
        a,
        fip,
        at(a, x, f, fip),
        s"`${a.shown(f.name)}` calls the prelude's `${g.split(": ").last.takeWhile(_.isLetterOrDigit)}`, which allocates or " +
          "counts references (Rule MM18.1)"
      )
    check(ours) ++ inPrelude

  private val ends = Rc.moving ++ Set("fx_reuse", "fx_reuse_excl")

  /** The count operations of function `g`, which `fip fn` `fip` reaches. */
  final private case class Counted(a: Analysed, fip: String, g: String, statics: Map[String, Set[String]] = Map.empty):

    /** The reference parameters of `fip` that erasure removed from its code `f`: its callers drop them. */
    def erased(f: Option[Fn]): List[Diagnostic] =
      val kept = f.fold(Set.empty[Atom.Var])(_.params.toSet)
      a.fns.find(_.name == fip).toList.flatMap(_.params.filter(p => p.ctype == CType.Boxed && !kept(p))).flatMap {
        case p if receives(a, fip, p) =>
          Option.when(holds(p))(error(p, "drops its closure, which holds what it captures"))
        case p => Some(error(p, s"drops ${name(p)}: it is not used"))
      }

    /** Whether closure `env`, which `fip` receives, holds captures: one with none is static (Rule PR3.2.a). */
    private def holds(env: Atom.Var): Boolean =
      a.fns.find(_.name == fip).exists(f =>
        Core.lets(f.body).exists {
          case (_, Rhs.Field(`env`, _, _)) => true
          case _                           => false
        }
      )

    /** The count operations of `e`, on the paths that return: what the way out of an abort ([[Aborts]]) releases is
      * not counted (Rule MM18.1); `tags`: the variant each enclosing `Switch` took for its scrutinee; `read`: the
      * fields read so far that nothing after uses, each with its cell and slot.
      */
    def ops(e: Expr, tags: Map[String, Int], read: Map[Atom.Var, (Atom.Var, Int)] = Map.empty): List[Diagnostic] =
      e match
        case Expr.Dup(v, b) if v.ctype == CType.Boxed =>
          error(v, s"duplicates ${name(v)}: it is used more than once") :: ops(b, tags, read)
        case Expr.Drop(v, b) if v.ctype == CType.Boxed && !Rc.token(v) && !literal(v) =>
          val unused = read.get(v).flatMap((x, slot) => field(x, tags, slot).map(error(x, _)))
          val closure = receives(a, g, v)
          val what =
            if closure then "drops its closure, which holds what it captures" else s"drops ${name(v)}: it is not used"
          unused.getOrElse(error(v, what)) :: ops(b, tags, read)
        case Expr.Dup(_, b)                                                          => ops(b, tags, read)
        case Expr.Drop(_, b)                                                         => ops(b, tags, read)
        case Expr.Ret(_)                                                             => Nil
        case Expr.Let(_, Rhs.Call(end, (x: Atom.Var) :: rest, true), b) if ends(end) =>
          val (still, placed) = Rc.places(rest)
          val moved = (slot: Int) => still.testBit(slot) || placed.exists(_._1 == slot)
          val known = a.fields(x.name, tags.get(x.name)).left.map(why => fault(s"$why for the cell `${x.name}`"))
          val dropped = known.merge.filter((slot, _) => !moved(slot))

          /** Also where it takes each capture out: who calls it by name may hold its closure more than once. */
          val what =
            if receives(a, g, x) then known.merge.take(1).map(_ => "drops its closure, which holds what it captures")
            else dropped.flatMap((slot, _) => field(x, tags, slot))
          what.map(error(x, _)) ++ ops(b, tags, read)
        case Expr.Let(x, Rhs.Call(f, as, true), b) if !ends(f) && RuntimeCalls(f, as, x.ctype).by.nonEmpty =>
          val call = RuntimeCalls(f, as, x.ctype)
          val counted = as.zipWithIndex.flatMap((a, i) => Core.countedVar(a).filterNot(literal).map(_ -> call.owns(i)))
          val (after, rest) = dropped(b, counted.collect { case (v, false) => v }.toSet)
          counted.collect { case (v, true) => error(v, s"gives ${handed(v)} to ${call.by}, which drops it") } ++
            after.map(v => error(v, s"drops ${handed(v)} after ${call.by}, its last use")) ++ ops(rest, tags, read)
        case Expr.Let(flag, Rhs.Call(Aborts.test, Nil, true), Expr.Let(_, Rhs.If(c, _, rest), b)) if c == flag =>
          ops(rest, tags, read) ++ ops(b, tags, read)
        case Expr.Let(_, Rhs.Switch(s: Atom.Var, cases), b) =>
          cases.filterNot((_, c) => Aborts.stops(c)).flatMap((tag, c) => ops(c, tags.updated(s.name, tag), read)) ++
            ops(b, tags, read)
        case Expr.Let(f, Rhs.Field(x: Atom.Var, slot, _), b) =>
          ops(b, tags, if Core.operands(b).contains(f) then read else read.updated(f, (x, slot)))
        case Expr.Let(_, rhs, b) => Core.branches(rhs).filterNot(Aborts.stops).flatMap(ops(_, tags, read)) ++
            ops(b, tags, read)

    /** The drops of `vs` that `e` starts with, and `e` without them. */
    private def dropped(e: Expr, vs: Set[Atom.Var]): (List[Atom.Var], Expr) =
      e match
        case Expr.Drop(v, b) =>
          val (found, rest) = dropped(b, vs)
          if vs(v) then (v :: found, rest) else (found, Expr.Drop(v, rest))
        case _ => (Nil, e)

    /** Where `g`'s body is, else `fip`'s, for a value the compiler made. */
    private def body: Option[Span] = (a.fns.find(_.name == code).map(f => Steps.origin(f.instance)).toList :+ fip).map(
      a.spans
    ).find(_ != Span.NoSpan)

    /** Whether `v` always holds a string literal, a static value that takes no count operation (Rule PR3.2.a). */
    private def literal(v: Atom.Var): Boolean = statics.getOrElse(g, Set.empty)(v.name)

    /** `v` in a message: what the runtime built, if it did ("a string with `show`"), else as [[name]] has it. */
    private def handed(v: Atom.Var): String =
      lets.collectFirst {
        case (`v`, Rhs.Call(f, as, true)) if RuntimeCalls(f, as, v.ctype).fresh => RuntimeCalls(f, as, v.ctype).built
      }.getOrElse(name(v))

    private lazy val lets = a.fns.find(_.name == code).toList.flatMap(f => Core.lets(f.body))

    /** The function `g`'s code is, a copy [[Regions]] made of it included. */
    private def code: String = Regions.origin(g)

    /** What is wrong with the counted field in `slot` of cell `x` being released with it; none for a slot not counted. */
    private def field(x: Atom.Var, tags: Map[String, Int], slot: Int): Option[String] =
      a.fields(x.name, tags.get(x.name)).toOption.flatMap(_.collectFirst { case (`slot`, f) =>
        s"drops the field `$f` of ${name(x)}, which it took apart without using it"
      })

    /** A fault of the compiler, not of the program: the check cannot read what `g` does. */
    private def fault(what: String): Nothing = sys.error(s"internal: fip check: $what that `$g` ends")

    /** `E110` for count operation `what` on `v`. */
    private def error(v: Atom.Var, what: String) =
      val where =
        if a.shown(g) == a.shown(fip) then s"`${a.shown(fip)}`" else s"`${a.shown(fip)}` reaches `${a.shown(g)}`, which"
      val nested = List(g, fip).map(Steps.origin).flatMap(a.nested.get).headOption.map(_._2)
      val at = Option(a.spans(v.name)).filter(_ != Span.NoSpan).orElse(nested).orElse(body)
      Diagnostic(
        Severity.Error,
        DiagCode.E110,
        at.getOrElse(Span.NoSpan),
        s"fip contract of `${a.shown(fip)}` violated: reference-count operation (Rule MM18.1(2)): $where $what",
        Some("use the value exactly once, take it apart with `match`, or drop `fip`")
      )

    /** `v` in a message: its name where the program wrote it, and what it is. */
    private def name(v: Atom.Var): String =
      val base = v.name.takeWhile(_ != '.')
      val shown = a.described(v.name).fold(s"`$base`")(d =>
        if compilerMade(base) || d.contains(s" of `$base`, ") then d else s"`$base`, $d"
      )
      if captured(v) then s"$shown, captured from its enclosing function" else shown

    /** Whether `v` is a capture `g`, the code of a nested `fip fn`, loads from its closure. */
    private def captured(v: Atom.Var): Boolean =
      a.fns.find(_.name == code).exists(f =>
        Core.lets(f.body).exists {
          case (x, Rhs.Field(e, _, _)) => x == v && receives(a, g, e)
          case _                       => false
        }
      )

  /** The bases of the variables the compiler makes, which a message does not name. */
  private[backend] val compilerMade = Set("t", "f", "copy", "cell", "case", "res", "r", "y", "env", "s")

  /** A derived loop: its recursion is structural, and its step's scratch resets per step. */
  private def loop(f: String): Boolean =
    Seq(".fold[", ".unfold[", ".unfoldN[", ".foldLeft[", ".map[").exists(f.contains)
