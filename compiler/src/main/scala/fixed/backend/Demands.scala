package fixed.backend

import scala.collection.mutable

import fixed.backend.Expr.{Let, Ret}

/** What a function does with a value it receives (`spec/quantities.md` Rule Q4.1), ordered
  * `Zero < Read < Own < Excl`.
  */
enum Demand:
  case Zero, Read, Own, Excl

  infix def join(that: Demand): Demand = if ordinal >= that.ordinal then this else that

  def show: String = this match
    case Zero => "0"
    case Read => "read"
    case Own  => "own"
    case Excl => "exclusive"

/** A demand on a value and on its parts (Rule Q4.1.a). A part is a field slot of a type, keyed by
  * the type's rendering, so every cell of a recursive type shares its slots' demands.
  */
final case class Need(root: Demand, parts: Map[Need.Part, Demand]):
  infix def join(that: Need): Need =
    Need(root join that.root, Core.merge(parts, that.parts)(_ join _))

  def part(k: Need.Part): Demand = parts.getOrElse(k, Demand.Zero)

  /** This need where the caller cannot hand over exclusive ownership: the shared version's need. */
  def shared: Need =
    def cap(d: Demand) = if d == Demand.Excl then Demand.Own else d
    Need(cap(root), parts.view.mapValues(cap).toMap)

object Demands:

  /** The analysis over Core with no source types: hand-built, or shipped ([[Relink]]), of which `reused` says what an
    * analysis with types found.
    */
  def untyped(fns: List[Fn], reused: Map[(String, String), String] = Map.empty): Demands =
    Demands(fns, _ => None, (_, _) => None, (_, _) => None, reused)

  /** The analysis over `fns`, its result, and each type lowering recorded by its part key rendering. */
  def analyse(
      lower: Lower,
      fns: List[Fn],
      render: fixed.core.Type => String
  ): (Demands, DemandTable, Map[String, fixed.core.Type]) =
    val byKey = lower.types.values.map(t => render(t) -> t).toMap

    /** Asked for each use of a field in each round, for few types. */
    val slots = mutable.HashMap.empty[Need.Part, Option[String]]
    val d = Demands(
      fns,
      v => lower.types.get(v).map(render),
      (k, slot) => slots.getOrElseUpdate((k, slot), byKey.get(k).flatMap(lower.slotType(_, slot)).map(render)),
      (k, tag) => byKey.get(k).flatMap(lower.cellSize(_, tag))
    )
    (d, d.run(), byKey)

object Need:
  type Part = (String, Int)
  val zero: Need = Need(Demand.Zero, Map.empty)
  val read: Need = Need(Demand.Read, Map.empty)
  val own: Need = Need(Demand.Own, Map.empty)
  val excl: Need = Need(Demand.Excl, Map.empty)

/** Inferred demands per function instance, and the reuse pairs that make a parameter exclusive:
  * for each function, constructor result variable to the variable whose cell it would reuse.
  */
final class DemandTable(val params: Map[String, List[Need]], val reuses: Map[String, Map[String, String]])

/** Demand inference over Core (`docs/plans/phase-3.4-qtt.md` §3.2). One backward walk per
  * function instance, repeated over the call graph until no parameter's demand changes; demands
  * only grow, and each part has four levels, so this terminates.
  *
  * A use is exclusive (Rule Q4.1.c) only where the value still has no other reference: it is the
  * value's last use on its path, no other argument of the same call overlaps it (Rule Q9.4), and
  * no earlier use on the path kept an overlapping value. Values are tracked by access path from a
  * root variable, so `xs.head` and `xs.tail` do not overlap each other, while both overlap `xs`.
  *
  * @param typeKey the type rendering of a variable lowering typed, if any
  * @param slotKey the type rendering of slot `slot` of a value of the given type key
  * @param cellSize the payload slot count of variant `tag` of a value of the given type key
  * @param reused for a function and a constructor's result in it, the variable whose cell is known to be of its size
  */
final class Demands(
    fns: List[Fn],
    private[backend] val typeKey: String => Option[String],
    slotKey: (String, Int) => Option[String],
    cellSize: (String, Int) => Option[Int],
    reused: Map[(String, String), String] = Map.empty
):
  /** Where a variable's value lives: a root variable and the slot path below it. */
  final private[backend] case class Path(root: String, slots: List[Int]):
    def below(slot: Int): Path = Path(root, slots :+ slot)

    /** `this` is `that` or an ancestor of it. */
    def covers(that: Path): Boolean = root == that.root && that.slots.startsWith(slots)

    def overlaps(that: Path): Boolean = covers(that) || that.covers(this)

  /** Path facts flowing forward along one path of a function body. `yields`: the flags read of `fx_yielding`. */
  final private[backend] case class Ctx(
      paths: Map[String, Path],
      keys: Map[String, String],
      kept: List[Path],
      tags: Map[String, Int],
      paired: Set[String],
      after: Set[String],
      moved: List[Path] = Nil,
      yields: Set[Atom] = Set.empty
  ):
    def path(v: String): Path = paths.getOrElse(v, Path(v, Nil))

  private val byName = fns.map(f => f.name -> f).toMap
  private val signatures = mutable.HashMap.empty[String, List[Need]]
  private val reuses = mutable.HashMap.empty[String, mutable.Map[String, String]]

  def run(): DemandTable =
    fixpoint()
    DemandTable(signatures.toMap, reuses.view.mapValues(_.toMap).toMap)

  private def fixpoint(): Unit =
    val before = signatures.toMap
    fns.foreach(f =>
      reuses(f.name) = mutable.HashMap.empty
      val needs = walk(f.body, entry(f), f.name)
      signatures(f.name) = f.params.map(p => needs.getOrElse(p.name, Need.zero))
    )
    if signatures.toMap != before then fixpoint()

  /** The path facts at the start of `f`'s body. What a lane of a `par` is given stays with its caller, so nothing of it is
    * the lane's own (`spec/quantities.md` Rule Q5.13.b, item 4).
    */
  private[backend] def entry(f: Fn): Ctx =
    val kept = if Forks.lane(f.name) then f.params.map(p => Path(p.name, Nil)) else Nil
    Ctx(Map.empty, f.params.flatMap(p => typeKey(p.name).map(p.name -> _)).toMap, kept, Map.empty, Set.empty, Set.empty)

  private def sig(f: String, i: Int): Need =
    signatures.get(f).flatMap(_.lift(i)).getOrElse(if byName.contains(f) then Need.zero else Need.own)

  private[backend] def names(e: Expr): Set[String] = e.freeVars.map(_.name)

  private def join(a: Map[String, Need], b: Map[String, Need]): Map[String, Need] =
    Core.merge(a, b)(_ join _)

  private def walk(e: Expr, ctx: Ctx, fn: String): Map[String, Need] =
    e match
      case Ret(a)            => uses(List(a), Need.own)
      case Let(x, rhs, body) =>
        val live = (names(body) - x.name) ++ ctx.after
        val reused = reuse(x, rhs, live, ctx, fn)
        reused.foreach(reuses(fn)(x.name) = _)

        /** Branches first (they do not depend on what the rest demands of `x`): a cell a branch's
          * constructor reuses is not reused again after the `If` or `Switch`.
          */
        val before = reuses(fn).keySet.toSet
        val atRhs = ctx.copy(after = live)
        val branches = Option.when(Core.branches(rhs).nonEmpty)(right(rhs, Need.zero, atRhs, fn))
        val inBranches = reuses(fn).collect { case (y, v) if !before(y) => v }
        val inner = walk(body, forward(x, rhs, live, ctx).copy(paired = ctx.paired ++ reused ++ inBranches), fn)
        val need = inner.getOrElse(x.name, Need.zero)

        /** A copy without references leaves what it was read out of as it was, however it is used. */
        val xNeed = if x.ctype.refs || need.root == Demand.Zero then need else Need.read
        val here = branches.getOrElse(right(rhs, xNeed, atRhs, fn))
        join(join(here, inner - x.name), reused.map(_ -> Need.excl).toMap)
      case Expr.Dup(_, b)  => walk(b, ctx, fn)
      case Expr.Drop(_, b) => walk(b, ctx, fn)

  /** `ctx` after `let x = rhs`: `x`'s path and type, and the paths `rhs` keeps while they stay live. An `x` without
    * references is a copy: it holds nothing of what it was read out of.
    */
  private[backend] def forward(x: Atom.Var, rhs: Rhs, live: Set[String], ctx: Ctx): Ctx =
    val (from, key) = rhs match
      case Accessors.Read(o: Atom.Var, slot) =>
        (ctx.path(o.name).below(slot), ctx.keys.get(o.name).flatMap(slotKey(_, slot)))
      case Rhs.Move(v: Atom.Var)             => (ctx.path(v.name), ctx.keys.get(v.name))
      case FlatValues.Word(all: Atom.Var, i) => (ctx.path(all.name).below(i), typeKey(x.name))
      case _                                 => (Path(x.name, Nil), typeKey(x.name))
    val path = if x.ctype.refs then from else Path(x.name, Nil)

    /** A counted `If` or `Switch` result may be any value its branches use, or a part of one. A keep
      * inside a branch reaches past it only through such a result: a heap cell it builds that is not
      * the result dies in the branch (`Rc`; a frame cell holds no heap reference), an abort does not
      * return, and a `Fill` ([[Generated]]) is only in a branch whose result is `Boxed` (`BranchKeepSuite`).
      */
    val used = Core.branches(rhs).flatMap(names)
    val aliased = if x.ctype.refs then used else Nil
    val keeps = (owned(rhs) ++ aliased).filter(v => live.exists(l => ctx.path(l).overlaps(ctx.path(v)))).map(ctx.path)

    /** An `If` or `Switch` hands its branches what they use; what is dead after it dies inside them (`Rc`). */
    val inBranches =
      if Core.branches(rhs).isEmpty then Nil
      else (Core.atoms(rhs).flatMap(Core.refsVar).map(_.name) ++ used).filterNot(live)
    ctx.copy(
      paths = ctx.paths.updated(x.name, path),
      keys = key.fold(ctx.keys)(k => ctx.keys.updated(x.name, k)),
      kept = keeps ++ ctx.kept,
      moved = (owned(rhs) ++ inBranches).map(ctx.path) ++ ctx.moved,
      yields = if rhs == Yields.yielding then ctx.yields + x else ctx.yields
    )

  /** Counted variables a right-hand side keeps (stores, or passes to a parameter that keeps it). */
  private def owned(rhs: Rhs): List[String] =
    def vars(as: List[Atom]) = as.flatMap(Core.refsVar).map(_.name)
    rhs match
      case Rhs.Con(_, fs)             => vars(fs)
      case Rhs.Fill(_, v)             => vars(List(v))
      case Rhs.Closure(_, cs, _)      => vars(cs)
      case Rhs.CallClosure(c, as, _)  => vars(c :: as)
      case Rhs.CallTable(_, _, as, _) => vars(as)
      case Rhs.Call(f, as, true)      => vars(RuntimeCalls.args(f, as)._2)
      case Rhs.Call(f, as, _)         => keptBy(f, as)
      case Rhs.Catch(f, as)           => keptBy(f, as)
      case _                          => Nil

  /** The counted arguments of a call of `f` whose parameters keep them, or a part of them ([[keeps]]). */
  private def keptBy(f: String, as: List[Atom]): List[String] =
    as.zipWithIndex.collect {
      case (v: Atom.Var, i) if v.ctype.refs && keeps(sig(f, i)) => v.name
    }

  /** Whether a parameter of need `n` keeps (a part of) its argument: `tl(xs)` returns a part of `xs`
    * and reads only its root, and its result's path does not show that it aliases `xs`.
    */
  private def keeps(n: Need): Boolean = (n.root :: n.parts.values.toList).exists(_.ordinal >= Demand.Own.ordinal)

  /** Whether `v`, an argument among `args`, still has no other reference at this use. */
  private[backend] def exclusive(v: String, args: List[String], live: Set[String], ctx: Ctx): Boolean =
    val p = ctx.path(v)
    !live.exists(l => ctx.path(l).overlaps(p)) &&
    args.count(a => ctx.path(a).overlaps(p)) == 1 &&
    !ctx.kept.exists(_.overlaps(p))

  /** A constructor reuses the cell of a variable of matching size that died on this path (drop
    * guided, Rule MM11.5): the variable is then demanded exclusive. Its children may stay live, or
    * become fields; what it was read out of may do neither, as that still holds the cell (Rule
    * MM11.5.a). A cell read twice has two names, and is reused under one of them. A variable moved
    * into another value or call earlier on the path did not die here: its cell belongs to the new
    * owner. Nor did one that died inside an earlier branch, which dropped it. The variant of a
    * candidate is known inside a `Switch` case, or always for single-variant types.
    */
  private def reuse(x: Atom.Var, rhs: Rhs, live: Set[String], ctx: Ctx, fn: String): Option[String] =
    rhs match
      /** Pointer or immediate: `x`'s Core type. An immediate is no cell, so it reuses none; nor is
        * an immediate variable a candidate (`cellSize` has none for its type).
        */
      case Rhs.Con(_, fields) if fields.nonEmpty && x.ctype.boxed =>
        val inFields = fields.flatMap(Core.refsVar).map(v => ctx.path(v.name))
        val products = ctx.keys.collect { case (v, k) if cellSize(k, 1).isEmpty && cellSize(k, 0).isDefined => v -> 0 }
        val known = reused.get(fn -> x.name)
        (products ++ ctx.tags ++ known.map(_ -> 0)).toList.sortBy(_._1).collectFirst {
          case (v, tag)
              if !ctx.paired.exists(ctx.path(_) == ctx.path(v)) && !inFields.exists(_.covers(ctx.path(v))) &&
                (known.contains(v) || ctx.keys.get(v).flatMap(cellSize(_, tag)).contains(fields.size)) &&
                !live.exists(l => ctx.path(l).covers(ctx.path(v))) &&
                !ctx.kept.exists(_.covers(ctx.path(v))) &&
                !ctx.moved.exists(_.covers(ctx.path(v))) =>
            v
        }
      case _ => None

  /** What `rhs` demands of the variables it uses; `xNeed` is what the rest demands of its result,
    * and `ctx.after` what is live after it.
    */
  private def right(rhs: Rhs, xNeed: Need, ctx: Ctx, fn: String): Map[String, Need] =
    rhs match
      case Rhs.Move(v: Atom.Var) => Map(v.name -> xNeed)
      case Rhs.Move(_)           => Map.empty
      case Rhs.Prim(_, as)       => uses(as, Need.read)

      /** Read out of an open instance, the part is shared ([[Versions]]), but still demanded: what is kept of the
        * result is kept of `o`.
        */
      case Accessors.Read(o: Atom.Var, slot) =>
        val key = ctx.keys.getOrElse(o.name, "?")
        val n = rhs match
          case _: Rhs.Field => xNeed
          case _            => xNeed.shared
        val part = Need(Demand.Read, n.parts.updated((key, slot), n.root join n.part((key, slot))))
        join(uses(Core.atoms(rhs), Need.read), Map(o.name -> part))
      case FlatValues.Word(o: Atom.Var, _)                  => Map(o.name -> Need.own)
      case Rhs.Call(Arrays.Own, List(a: Atom.Var, w), true) =>
        val alone = exclusive(a.name, List(a.name), ctx.after, ctx)
        join(uses(List(w), Need.read), Map(a.name -> (if alone then Need.excl else Need.own)))
      case Rhs.Call(f, as, true) =>
        RuntimeCalls.args(f, as) match
          case (lent, owned) => join(uses(lent, Need.read), uses(owned, Need.own))
      case Rhs.Call(f, as, false)     => call(f, as, ctx)
      case Rhs.Catch(f, as)           => call(f, as, ctx)
      case Rhs.Con(_, fs)             => uses(fs, Need.own)
      case Rhs.Reuse(c, _, fs, _)     => uses(c :: fs, Need.own)
      case Rhs.Closure(_, cs, _)      => uses(cs, Need.own)
      case Rhs.CallClosure(c, as, _)  => uses(c :: as, Need.own)
      case Rhs.CallTable(t, _, as, _) => join(uses(List(t), Need.read), uses(as, Need.own))
      case Rhs.Field(_, _, _)         => Map.empty
      case Rhs.Hole(c, _, _)          => uses(List(c), Need.read)
      case Rhs.Fill(h, v)             => join(uses(List(h), Need.read), uses(List(v), Need.own))

      /** The result of a call that yields is null, no cell: the way out builds its frame from new ones. */
      case Rhs.If(c, t, f) =>
        val out = if ctx.yields(c) then ctx.copy(keys = Map.empty, tags = Map.empty) else ctx
        join(uses(List(c), Need.read), join(walk(t, out, fn), walk(f, ctx, fn)))
      case Rhs.Switch(s, cases) =>
        val tagged = (tag: Int) => Core.refsVar(s).fold(ctx)(v => ctx.copy(tags = ctx.tags.updated(v.name, tag)))
        cases.foldLeft(uses(List(s), Need.read))((acc, c) => join(acc, walk(c._2, tagged(c._1), fn)))
      case _: Rhs.Static | _: Rhs.Panic | _: Rhs.Needs => Map.empty

  /** A call of user function `f`: each argument meets its parameter's need, or the shared
    * version's need where it is not exclusive at this call (`ctx.after` is what is live after it).
    */
  private def call(f: String, as: List[Atom], ctx: Ctx): Map[String, Need] =
    val args = as.flatMap(Core.refsVar).map(_.name)
    as.zipWithIndex.collect {
      case (v: Atom.Var, i) =>
        val n = sig(f, i)
        Map(v.name -> (if !v.ctype.refs || exclusive(v.name, args, ctx.after, ctx) then n else n.shared))
      case (t: Atom.DynTable, _) => uses(List(t), Need.read)
    }.foldLeft(Map.empty[String, Need])(join)

  /** Every variable among `as`, scalars and the captures of a table built at run time included (a
    * used scalar is not erased), demanded `n`.
    */
  private def uses(as: List[Atom], n: Need): Map[String, Need] =
    as.flatMap(Core.vars).map(_.name -> n).groupMapReduce(_._1)(_._2)(_ join _)
