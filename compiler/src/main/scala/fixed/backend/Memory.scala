package fixed.backend

import scala.collection.mutable

import fixed.backend.Expr.{Let, Ret}
import fixed.util.Span

/** Where a value flows (`spec/memory_management.md` Rule MM20.1): the escapes built so far ([[Memory]]). */
enum Escape:
  case Result
  case Field(into: String)
  case Closure(by: String)
  case Carried(loop: String)

  /** Into the hole that parameter `param` is: the cell with the hole is a caller's. */
  case Filled(param: String)
  case Unbounded(why: String)

/** A lifetime class (Rule MM3.1). `Inline` is M11's; `Erased` values are not allocations. `DestOf(p)`: `Dest(p)`, where
  * the cell with the hole `p` is.
  */
enum LifetimeClass:
  case Frame(scope: String)
  case Dest
  case DestOf(param: String)
  case Region(root: String)
  case Heap

  def show: String = this match
    case Frame(s)  => s"Frame($s)"
    case Dest      => "Dest(result)"
    case DestOf(p) => s"Dest($p)"
    case Region(r) => s"Region($r)"
    case Heap      => "Heap"

/** One allocation site: a constructor or a closure with captures, bound to `name`. */
final case class Allocation(name: String, cls: LifetimeClass, escapes: Set[Escape], reasons: List[String], span: Span)

/** A parameter's escape in a signature (Rule MM20.2). */
enum ParamEscape:
  case None, IntoResult, Unbounded

/** Whether a `fold` / `unfold` call may fork (Rule Q5.13.a, d), and why not if it may not. */
final case class ForkFact(call: String, loop: String, tree: Boolean, admissible: Boolean, reason: String, span: Span)

/** @param framed per function, the counted variables that are `Frame` of it: neither returned, nor filled
  *   into a caller's hole, nor long-lived (Rule MM5.2), allocations and call results alike.
  */
final class MemoryTable(
    val allocations: Map[String, List[Allocation]],
    val escapes: Map[String, List[ParamEscape]],
    val forks: Map[String, List[ForkFact]],
    val framed: Map[String, Set[String]]
)

/** Escape sets, lifetime classes, cohesive groups, garbage-free carry and fork facts over
  * versioned Core (`docs/plans/phase-3.4-qtt.md` 3.4.M4).
  *
  * '''Soundness for frames.''' `Frame(f)` promises that no reference to the value, or to a part
  * of it, is live once the activation of `f` that built it ends: when `f` returns, or jumps to its
  * own start by a self call in tail position (Rule MM5.1). The code may end the scope earlier, where nothing
  * that follows uses it: [[Frames.scope]]. The escapes below
  * over-approximate every flow that could keep one, so a part escaping makes the whole escape.
  * `Frame` says nothing about ownership: a frame value may still be counted, reused or stored by
  * code that does not know its class, which [[Frames]] rules out where it places one.
  *
  * Escapes are found by one backward walk per function, repeated over the call graph until no
  * parameter's escape changes (`None < IntoResult < Unbounded`). A value stored into another
  * escapes wherever that one does, so a field's escape set contains its container's; a value read
  * from another, or returned by a call of a closure, may be a part of it, so the container's
  * escape set contains the part's. A value filled into a hole of a cell this function builds is stored
  * into that cell; the walk binds the cell only after the fill, so the cell's escapes are those of the walk before. One
  * filled into a hole that is a parameter goes where the callers' cell goes.
  *
  * Classes follow Rule MM5.3 in order: a long-lived allocation (Rule MM5.2: unbounded escape, or
  * carried by a loop whose step is not garbage-free) is `Region` if it belongs to a cohesive group
  * of this function (Rule MM5.4; the search stays within one function, OQ-MM4), else `Heap`; one
  * that escapes only into the result is `Dest`, one that goes only into the hole of a parameter
  * `DestOf` it, and one that does both is `Heap`; any other is `Frame` of its function. A lambda's
  * body is its own function, so a fold step's temporaries are `Frame` of that step.
  *
  * ponytail: escape detail through Core only; continuation escapes do not occur until capturing
  * handlers lower (B002), nor lane-shared ones (Rule MM20.1) until forks are built, and fork
  * facts treat any closure call inside a step as impure.
  */
final class Memory(fns: List[Fn], demands: DemandTable, spans: String => Span):
  private val signatures = mutable.HashMap.empty[String, List[ParamEscape]]
  private val byName = fns.map(f => f.name -> f).toMap
  private val escapeOf = mutable.HashMap.empty[String, Map[String, Set[Escape]]]

  /** The runtime functions with no effect and no shared state; any other, a new one included, is impure. */
  private val pureRuntime =
    Set(
      "fx_show_bool",
      "fx_show_char",
      "fx_show_f64",
      "fx_show_i64",
      "fx_show_u64",
      "fx_str_cmp",
      "fx_str_concat",
      "fx_str_eq",
      "fx_bytes_empty",
      "fx_bytes_cons",
      "fx_bytes_tail",
      "fx_bytes_len",
      "fx_bytes_is_empty",
      "fx_bytes_head"
    ) ++ Accessors.runtime

  def run(): MemoryTable =
    fixpoint()
    MemoryTable(
      fns.map(f => f.name -> classes(f)).toMap,
      signatures.toMap,
      fns.map(f => f.name -> forks(f)).toMap,
      fns.map(f => f.name -> framed(f)).toMap
    )

  private def fixpoint(): Unit =
    val before = escapeOf.toMap
    fns.foreach { f =>
      val esc = Escapes(f).walk(f.body, Set(Escape.Result), tail = true)
      escapeOf(f.name) = esc
      signatures(f.name) = f.params.map(p => summary(esc.getOrElse(p.name, Set.empty)))
    }
    if escapeOf.toMap != before then fixpoint()

  /** A parameter that a hole of a caller takes is `Unbounded`: no fact of a signature names that cell. */
  private def summary(es: Set[Escape]): ParamEscape =
    if es.exists { case _: Escape.Unbounded | _: Escape.Filled => true; case _ => false } then ParamEscape.Unbounded
    else if es(Escape.Result) then ParamEscape.IntoResult
    else ParamEscape.None

  private def param(f: String, i: Int): ParamEscape =
    if byName.contains(f) then signatures.get(f).flatMap(_.lift(i)).getOrElse(ParamEscape.None)
    else ParamEscape.Unbounded

  private def merge(a: Map[String, Set[Escape]], b: Map[String, Set[Escape]]): Map[String, Set[Escape]] =
    Core.merge(a, b)(_ ++ _)

  private def flows(as: List[Atom], es: Set[Escape]): Map[String, Set[Escape]] =
    as.flatMap(Core.countedVar).map(v => v.name -> es).toMap

  /** The escapes in function `fn`, found by one backward walk over its body. */
  final private class Escapes(fn: Fn):
    private val before = escapeOf.getOrElse(fn.name, Map.empty)
    private val lets = Core.lets(fn.body)
    private val built = lets.collect { case (x, _: Rhs.Con | _: Rhs.Reuse) => x.name }.toSet
    private val cells =
      lets.collect { case (h, Rhs.Hole(c: Atom.Var, _)) if built(c.name) => h -> c.name }.toMap[Atom, String]

    /** The escapes of every variable `e` uses; a `Ret` flows to `target`, and `tail` says whether
      * `e`'s result is `fn`'s. Bound variables keep their entries, so the result also gives each
      * allocation's escape set.
      */
    def walk(e: Expr, target: Set[Escape], tail: Boolean): Map[String, Set[Escape]] =
      e match
        case Ret(a)            => flows(List(a), target)
        case Let(x, rhs, body) =>
          val inner = walk(body, target, tail)
          merge(inner, right(x, rhs, inner.getOrElse(x.name, Set.empty), tail && body == Ret(x)))
        case Expr.Dup(_, b)  => walk(b, target, tail)
        case Expr.Drop(_, b) => walk(b, target, tail)

    /** What `let x = rhs` contributes, given `x`'s own escapes `ex`; `last` says whether `x` is
      * `fn`'s result. A counted field read, and the result of a closure's call (which may be one of
      * its captures), may be a part of the value read or called, so that value escapes where `x`
      * does: a part escaping makes the whole escape.
      */
    private def right(x: Atom.Var, rhs: Rhs, ex: Set[Escape], last: Boolean): Map[String, Set[Escape]] =
      val where = spans(x.name)
      rhs match
        case Rhs.Move(a)                               => flows(List(a), ex)
        case Rhs.Field(o, _)                           => flows(List(o), ex)
        case Rhs.Call(Accessors.openGet, o :: _, true) => flows(List(o), ex)
        case Rhs.Con(_, fs)                            => flows(fs, ex + Escape.Field(x.name))
        case Rhs.Reuse(cell, _, fs, _)        => merge(flows(List(cell), ex), flows(fs, ex + Escape.Field(x.name)))
        case Rhs.Closure(code, cs, exclusive) =>
          val keeps = List(code, exclusive).filter(_.nonEmpty).exists(param(_, 0) == ParamEscape.Unbounded)
          val kept = Option.when(keeps)(Escape.Unbounded(s"kept by the code of closure `${x.name}`, at ${where.start}"))
          flows(cs, ex + Escape.Closure(x.name) ++ kept)
        case Rhs.CallClosure(c, as, _) =>
          val unseen = Escape.Unbounded(s"passed to a closure the compiler cannot see, at ${where.start}")
          merge(flows(List(c), ex), flows(as, Set(unseen)))
        case Rhs.CallTable(_, _, as, _) =>
          flows(as, Set(Escape.Unbounded(s"passed through a capability table, at ${where.start}")))
        case Rhs.Fill(h, v)                                                    => flows(List(v), filled(h))
        case Rhs.Call(f, as, true) if f == "fx_abort" || f == "fx_abort_owned" =>
          flows(as, Set(Escape.Unbounded(s"an abort payload, at ${where.start}")))
        case Rhs.Call(Methods.cloneCell, as, true) =>
          flows(as, Set(Escape.Unbounded(s"cloned, at ${where.start} (Rule MM5.5.a)")))
        case Rhs.Call(f, as, false) if last && f == fn.name =>
          merge(call(f, as, ex, where), flows(as, Set(Escape.Carried(fn.name))))
        case Rhs.Call(f, as, false) => call(f, as, ex, where)
        case Rhs.Catch(f, as)       => call(f, as, ex, where)
        case Rhs.If(_, t, e)        => merge(walk(t, ex, last), walk(e, ex, last))
        case Rhs.Switch(_, cases)   => cases.map(c => walk(c._2, ex, last)).foldLeft(Map.empty)(merge)
        case _                      => Map.empty

    /** Where a value filled into `h` goes. */
    private def filled(h: Atom): Set[Escape] =
      (cells.get(h), fn.params.find(_ == h)) match
        case (Some(c), _) => before.getOrElse(c, Set.empty) + Escape.Field(c)
        case (_, Some(p)) => Set(Escape.Filled(p.name))
        case _            => Set(Escape.Unbounded("stored into a hole"))

    /** A call's arguments escape as `f`'s parameters do. A loop's carried value instead escapes as
      * its step's parameter does, when the step is a closure built here: the loop itself only hands
      * it to the step and returns what the step returns, or, a left fold on an empty input, the
      * initial value itself. A loop [[Steps]] compiled for its step takes no closure: its own
      * signature already holds the step's.
      */
    private def call(f: String, as: List[Atom], ex: Set[Escape], where: Span): Map[String, Set[Escape]] =
      def by(e: ParamEscape, who: String) = e match
        case ParamEscape.None       => Set.empty[Escape]
        case ParamEscape.IntoResult => ex
        case ParamEscape.Unbounded  =>
          Set[Escape](Escape.Unbounded(s"kept by `$who` beyond the call, at ${where.start}"))
      as.zipWithIndex.collect {
        case (v: Atom.Var, i) if v.ctype.counted =>
          if !carried(f, i) then Map(v.name -> by(param(f, i), f))
          else
            val step = as.drop(i + 1).flatMap(Core.countedVar).flatMap(s => closureMap(fn).get(s.name)).headOption
            val returned = if f.contains(".foldLeft[") then ex else Set.empty
            val viaStep = step.fold(by(param(f, i), f))(code => by(param(code, 1), code))
            Map(v.name -> (viaStep ++ returned + Escape.Carried(f)))
      }.foldLeft(Map.empty[String, Set[Escape]])(merge)

  private val closureMaps = mutable.HashMap.empty[String, Map[String, String]]

  /** The closures function `f` builds: variable to code function. */
  private def closureMap(f: Fn): Map[String, String] =
    closureMaps.getOrElseUpdate(
      f.name,
      Core.lets(f.body).collect { case (x, Rhs.Closure(code, _, _)) => x.name -> code }.toMap
    )

  /** The seed of a derived `unfold` and the accumulator of a left fold are carried by the loop. */
  private def carried(f: String, i: Int): Boolean =
    (f.contains(".unfold[") && i == 0) || (f.contains(".unfoldN[") && i == 1) || (f.contains(".foldLeft[") && i == 1)

  private def classes(f: Fn): List[Allocation] =
    val all = Core.lets(f.body)
    val esc = escapeOf.getOrElse(f.name, Map.empty)
    val sites = all.collect {
      case (x, Rhs.Con(_, fs)) if fs.nonEmpty && x.ctype.boxed => x.name
      case (x, _: Rhs.Reuse)                                   => x.name
      case (x, Rhs.Closure(_, cs, _)) if cs.nonEmpty           => x.name
    }
    val frame = framed(f)
    val longLived = sites.flatMap(x => long(x, esc.getOrElse(x, Set.empty), f).map(x -> _)).toMap
    val group = groups(longLived.keySet, esc)
    sites.map { x =>
      val es = esc.getOrElse(x, Set.empty)
      val (cls, why) = longLived.get(x) match
        case Some(reason) =>
          group.get(x).fold((LifetimeClass.Heap, reason))(r =>
            (LifetimeClass.Region(r), s"$reason; in the cohesive group of `$r`")
          )
        case None if frame(x) => (LifetimeClass.Frame(f.name), "")
        case None             =>
          es.collect { case Escape.Filled(h) => h }.toList match
            case Nil                           => (LifetimeClass.Dest, "returned")
            case List(h) if !es(Escape.Result) =>
              (LifetimeClass.DestOf(h), s"filled into `$h`, a hole of a caller's cell")
            case _ => (LifetimeClass.Heap, "goes to more than one destination")
      Allocation(x, cls, es, Option(why).filter(_.nonEmpty).toList, spans(x))
    }

  /** The counted variables of `f` that are `Frame` of it: neither returned, nor filled into a caller's hole, nor
    * long-lived.
    */
  private def framed(f: Fn): Set[String] =
    val esc = escapeOf.getOrElse(f.name, Map.empty)
    Core.lets(f.body).collect {
      case (x, _)
          if x.ctype.counted && !esc.getOrElse(x.name, Set.empty).exists {
            case Escape.Result | _: Escape.Filled => true; case _ => false
          } &&
            long(x.name, esc.getOrElse(x.name, Set.empty), f).isEmpty =>
        x.name
    }.toSet

  /** Why allocation `x` is long-lived (Rule MM5.2), if it is. A value passed to a self call in
    * tail position is carried by that loop past the scope that built it (Rule MM5.1).
    */
  private def long(x: String, es: Set[Escape], f: Fn): Option[String] =
    es.collectFirst { case Escape.Unbounded(why) => why }.orElse(
      es.collectFirst {
        case Escape.Carried(loop) if loop == f.name =>
          "passed to a self call in tail position, a jump that ends this scope (Rule MM5.1)"
        case Escape.Carried(loop) if !garbageFree(loop, x, f) =>
          s"carried by `$loop`, whose step is not garbage-free for it (Rule MM5.2(b))"
      }
    )

  /** A step is garbage-free for its carried value (its parameter 1, after the closure itself) if
    * it reuses it (`exclusive`) or keeps it in its result; an unknown step is not. A loop
    * [[Steps]] compiled for its step calls that step's explicit helpers instead, each of which
    * must keep the carried parameter where it passes it.
    */
  private def garbageFree(loop: String, x: String, f: Fn): Boolean =
    val calls = Core.lets(f.body).collect { case (_, Rhs.Call(g, as, false)) => (g, as) }
    calls.find((g, as) => g == loop && as.exists(Core.countedVar(_).exists(_.name == x))).exists { (_, as) =>
      val i = as.indexWhere(Core.countedVar(_).exists(_.name == x))
      val viaSteps = byName.get(loop).flatMap(_.params.lift(i)).toList.flatMap(p => stepUses(byName(loop), p.name))
      as.flatMap(Core.countedVar).flatMap(v => closureMap(f).get(v.name)).map(_ -> 1).exists(keeps) ||
      viaSteps.nonEmpty && viaSteps.forall(keeps)
    }

  /** Whether function `code` reuses or returns its parameter `i`. A version (`code#…`) has the
    * demands of the code it is a version of.
    */
  private def keeps(code: String, i: Int): Boolean =
    demands.params.get(code).orElse(demands.params.get(code.takeWhile(_ != '#'))).flatMap(_.lift(i))
      .exists(_.root == Demand.Excl) ||
      signatures.get(code).flatMap(_.lift(i)).contains(ParamEscape.IntoResult)

  /** The explicit step helpers `loop` passes variable `v` to, with its position in each. */
  private def stepUses(loop: Fn, v: String): List[(String, Int)] =
    Core.lets(loop.body).collect {
      case (_, Rhs.Call(h, as, false)) if Steps.isExplicit(h) =>
        as.zipWithIndex.collect {
          case (a, j) if Core.countedVar(a).exists(_.name == v) => (h, j)
        }
    }.flatten

  /** Cohesive groups (Rule MM5.4) among this function's long-lived allocations: a root stored in
    * nothing, and the allocations stored only into the group. Groups of one are not regions. An
    * escape set inherits its container's `Field`s, so the direct container is the one whose own set
    * accounts for all the others.
    */
  private def groups(longLived: Set[String], esc: Map[String, Set[Escape]]): Map[String, String] =
    val into = esc.map((x, es) => x -> es.collect { case Escape.Field(b) => b }).withDefaultValue(Set.empty)
    val carriedIn =
      esc.collect { case (x, es) if es.exists { case _: Escape.Carried => true; case _ => false } => x }.toSet
    def rootOf(x: String, seen: Set[String]): Option[String] =
      into(x).filter(b => into(x) - b == into(b)).toList match
        case Nil                                                  => Some(x)
        case List(b) if longLived(b) && !seen(b) && !carriedIn(x) => rootOf(b, seen + x)
        case _                                                    => None
    val roots = longLived.toList.flatMap(x => rootOf(x, Set.empty).map(x -> _)).toMap
    roots.filter((_, r) => roots.values.count(_ == r) >= 2)

  /** Fork facts for each derived `fold` / `unfold` and left fold `f` calls (Rule Q5.13). A loop's
    * calls of itself are its lanes, not fork sites of their own.
    */
  private def forks(f: Fn): List[ForkFact] =
    val closures = closureMap(f)
    Core.lets(f.body).collect {
      case (x, Rhs.Call(g, as, false))
          if g != f.name &&
            (g.contains(".fold[") || g.contains(".unfold[") || g.contains(".unfoldN[") || g.contains(".foldLeft[")) =>
        val steps = as.drop(1).flatMap(Core.countedVar)
        val isTree = !g.contains(".foldLeft[") && byName.get(g).exists(tree)
        val (ok, why) =
          if g.contains(".foldLeft[") then
            (false, "a sequence fold: needs a proved associative operation (Rule Q5.13.a.3, M9)")
          else if !isTree then (false, "one recursive position: not a tree")
          else
            impureStep(byName(g), steps, closures) match
              case Some(v) => (false, s"`$v` may perform an effect or is not known")
              case None    => (true, "tree with pure steps")
        ForkFact(x.name, g, isTree, ok, why, spans(x.name))
    }

  /** A step of `loop` that may not be pure: a closure argument whose code is not pure, or, for a
    * loop [[Steps]] compiled for its steps (one that calls no closure), a function other than
    * itself that it calls, a step's explicit helper or the callee a named step was inlined to,
    * that is not.
    */
  private def impureStep(loop: Fn, steps: List[Atom.Var], closures: Map[String, String]): Option[String] =
    val lets = Core.lets(loop.body)
    if lets.exists { case (_, _: Rhs.CallClosure) => true; case _ => false } then
      steps.find(v => !closures.get(v.name).flatMap(byName.get).exists(pure(_, Set.empty))).map(_.name)
    else
      lets.collect { case (_, Rhs.Call(h, _, false)) if h != loop.name => h; case (_, Rhs.Catch(h, _)) => h }
        .find(h => !byName.get(h).exists(pure(_, Set.empty)))

  /** Some branch of `loop` calls it twice or more. */
  private def tree(loop: Fn): Boolean =
    Core.lets(loop.body).exists {
      case (_, Rhs.Switch(_, cases)) => cases.exists(c => selfCalls(c._2, loop) >= 2)
      case _                         => false
    }

  private def selfCalls(e: Expr, loop: Fn): Int =
    Core.lets(e).count { case (_, Rhs.Call(g, _, false)) => g == loop.name; case _ => false }

  /** A function that performs no effect (a checked integer operation performs `Overflow` or
    * `DivideByZero`), calls no closure it cannot see, and calls only pure functions.
    */
  private def pure(f: Fn, seen: Set[String]): Boolean =
    val lets = Core.lets(f.body)
    val callees = lets.collect { case (_, Rhs.Call(g, _, false)) => g; case (_, Rhs.Catch(g, _)) => g }
    seen(f.name) ||
    (lets.forall {
      case (_, Rhs.Call(g, _, true))                                              => pureRuntime(g)
      case (_, _: Rhs.CallClosure | _: Rhs.CallTable)                             => false
      case (_, Rhs.Prim(_: PrimOp.Checked | PrimOp.Saturating(PrimOp.Div, _), _)) => false
      case _                                                                      => true
    } && callees.forall(g => byName.get(g).exists(pure(_, seen + f.name))))
