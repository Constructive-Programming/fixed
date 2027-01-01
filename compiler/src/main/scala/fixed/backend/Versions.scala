package fixed.backend

import scala.collection.mutable

import fixed.backend.Expr.{Let, Ret}

/** Which parts of a value are exclusively owned (`spec/quantities.md` Rule Q4.1.b): its own cell
  * (`root`), and each part key (Rule Q4.1.a). Unlisted parts are exclusive iff `rest`; listed parts
  * are the exceptions.
  */
final case class Own(root: Boolean, listed: Set[Need.Part], rest: Boolean):
  def part(k: Need.Part): Boolean = listed(k) != rest

  /** Exclusive in every part. */
  def whole: Boolean = root && rest && listed.isEmpty

  /** A part is exclusive in the result iff it is exclusive in both. */
  infix def meet(that: Own): Own =
    val parts = (rest, that.rest) match
      case (true, true)   => Own(true, listed ++ that.listed, true)
      case (false, false) => Own(true, listed & that.listed, false)
      case (true, false)  => Own(true, that.listed -- listed, false)
      case (false, true)  => Own(true, listed -- that.listed, false)
    parts.copy(root = root && that.root)

  def without(k: Need.Part): Own = if rest then copy(listed = listed + k) else copy(listed = listed - k)

  /** Of word `i` of several that this is the ownership of. */
  def word(i: Int): Own =
    if root && part((FlatValues.join, i)) then copy(listed = listed.filterNot(_._1 == FlatValues.join)) else Own.shared

object Own:

  /** Of several words: each word is a part, and what is exclusive below it is so below every other exclusive one. */
  def words(each: List[Own]): Own =
    val below = each.filter(_.root).reduceOption(_ meet _).getOrElse(all)
    val (own, not) = each.zipWithIndex.map((o, i) => o -> (FlatValues.join, i)).partition(_._1.root)
    below.copy(listed = below.listed ++ (if below.rest then not else own).map(_._2))

  val all: Own = Own(root = true, Set.empty, rest = true)
  val shared: Own = Own(root = false, Set.empty, rest = false)

/** A clone candidate (`spec/compilation_model.md` Rule CM5.4): its canonical key, `removed` and
  * `weight`. `reason` is empty for a clone that was built, else why it was not (Rule CM5.8, plus
  * `unused` for a clone dropped because no call reached it, see [[Versions.run]]). A
  * clone a `fip` body needs is built whatever the budget and is not `charged`.
  */
final case class Candidate(key: String, removed: Int, weight: Long, reason: String, charged: Boolean)

/** Shared versions and exclusive clones on the ownership axis (`spec/quantities.md` Rule Q9.3,
  * `spec/compilation_model.md` §5). Every function instance reached from `main` has its shared
  * version, which keeps the instance's name. A call passes an argument as exclusive only where
  * [[Demands.exclusive]] holds and the caller owns every demanded part, the same test demand
  * inference used; that call requests the clone of its callee for that ownership mask.
  *
  * Clones are chosen by Rule CM5.4 in rounds: the requests of the versions built so far are
  * ranked per function, in the order of the function's name, by `removed × weight` (ties by key
  * text), and built while the function's charges stay within `budget` (Rule CM5.3); each clone is
  * charged the function's size in Core `let`s. `removed` counts the sites where the clone's walk
  * decides differently from the shared version's: a reuse without a test, a call that requests a
  * clone, a closure or table call through the exclusive entry. `weight` sums `8^d` over the requesting call
  * sites, `d` being the number of loop steps enclosing the site ([[depths]]). A call whose clone
  * was not built calls the shared version; nothing is copied (Rule CM5.6).
  *
  * A `fip fn` has one body, under its own name, and no shared entry ([[unowned]], Rule MM18.3); neither it nor the
  * clones it or its reach requests are charged. A closure's primary entry is the shared version of its code, its
  * exclusive entry a clone its construction requests (Rule PR5.6); a closure call picks one statically.
  *
  * A constructor paired with a dead cell by demand inference becomes a `Reuse`: unconditional where
  * this version owns the cell exclusively, else after a runtime `rc == 1` test (hybrid reuse, Rule
  * PR6.3).
  *
  * Result ownership is a summary per function and what a call gives it: optimistic at first (fresh results are
  * exclusive), then recomputed until no summary changes ([[run]]).
  *
  * The budget is shared with the type axis ([[Specialise]]): a clone of the type axis is an
  * instance here, but its ownership clones are charged to the function it is a clone of, at the
  * size of that function's baseline version, after the type axis's own charges `spent`. That
  * baseline version is a root, like `main`, so that it is built even where every caller calls a
  * clone (Rule CM3.1).
  *
  * @param budget the clone budget `B` of each function, in Core `let`s
  * @param typeClones each clone of the type axis, with the function it is a clone of and its key;
  *   a copy for known closures ([[Steps]]) belongs to the family of what it copies
  * @param spent per function, what its clones of the type axis are charged
  * @param known whether a type key names a type without type parameters ([[construct]])
  * @param absent the size of a baseline that is not among `fns` ([[FlatValues]]), in Core `let`s
  * @param ownership whether clones of the ownership axis are chosen (`--no-ownership-clones`); the
  *   mandatory ones a `fip` body forces are built either way
  * @param grown the functions with the body of another in them ([[Rebuilds]]), which get none of these either
  */
final class Versions(
    d: Demands,
    table: DemandTable,
    fns: List[Fn],
    fip: String => Boolean,
    budget: Int,
    typeClones: Map[String, (String, String)] = Map.empty,
    spent: Map[String, Int] = Map.empty,
    known: String => Boolean = _ => false,
    ownership: Boolean = true,
    roots: List[String] = Nil,
    absent: String => Int = _ => 0,
    grown: String => Boolean = _ => false
):
  private type Mask = List[Set[Option[Need.Part]]]
  private type Key = (String, Mask)

  private val byName = fns.map(f => f.name -> f).toMap

  /** The ownership of a function's result where a call gives it arguments of these. The version that the call reaches
    * changes nothing of it: a function may hand back what it was given (the loop that fills a new array) and demand no
    * part of it for itself.
    */
  private val results = mutable.LinkedHashMap.empty[(String, List[Own]), Own]
  private val built = mutable.LinkedHashMap.empty[String, Fn]
  private val queue = mutable.Queue.empty[String]
  private val queued = mutable.HashSet.empty[String]

  /** The clones built, those among them a `fip` body needs (not charged), and those dropped. */
  private val clones = mutable.LinkedHashSet.empty[Key]
  private val forced = mutable.HashSet.empty[Key]
  private val unused = mutable.HashSet.empty[Key]

  /** Per candidate: its weight so far, its `removed`, and why it was not built; per function, the
    * decisions of its shared version's sites.
    */
  private val weights = mutable.LinkedHashMap.empty[Key, Long]
  private val removals = mutable.HashMap.empty[Key, Int]
  private val reasons = mutable.HashMap.empty[Key, String]
  private val sharedSites = mutable.HashMap.empty[String, List[String]]

  /** The version being walked (its instance's reuse pairs come from demand inference) and what
    * the walk decides at each site and requests of its callees.
    */
  private val current = scala.util.DynamicVariable("")

  /** In the version walked, the parameters given parts without their cell, and the fields read out of one: such a
    * field may go to a `fip fn` as its own (item 72b), its holder having given that part alone to this version.
    */
  private val parted = scala.util.DynamicVariable(Map.empty[String, Own])
  private val fieldsOf = mutable.HashMap.empty[String, (String, Need.Part)]
  private val log = scala.util.DynamicVariable(Log())

  final private case class Log(
      sites: mutable.ListBuffer[String] = mutable.ListBuffer.empty,
      requests: mutable.ListBuffer[Key] = mutable.ListBuffer.empty,
      unowned: mutable.ListBuffer[String] = mutable.ListBuffer.empty
  )

  private val unownedBy = mutable.HashMap.empty[String, List[String]]

  /** Per version built, the arguments of its calls of a `fip fn` it cannot give exclusively: refused ([[FipCalls]]). */
  def unowned: Set[(String, String)] = built.keys.flatMap(n => unownedBy.getOrElse(n, Nil).map(n -> _)).toSet

  /** The functions of every version reachable from `main` and `roots`. Each pass builds the shared versions
    * and the clones chosen so far, then runs the rounds; passes repeat until neither the clones
    * nor any result summary changes. Within this, clones are never removed and summaries only
    * lose exclusivity (each is met with its previous value), so it terminates, and in the last
    * pass every call site saw the final clones and summaries. A clone that no shared version or
    * `fip` body then reaches was chosen from a summary that later lost exclusivity: it is
    * dropped, never chosen again (reason `unused`) and the whole repeats, so that it holds no
    * budget. That set only grows, so this terminates too.
    */
  def run(): List[Fn] =
    val before = (results.toMap, clones.toSet)
    List(built, queued, forced, weights, removals, sharedSites, reasons).foreach(_.clear())
    ("main" :: roots ::: typeClones.values.map(_._1).toList.distinct.sorted).filter(byName.contains).foreach(ensure)
    drain()
    clones.toList.foreach(build)
    drain()
    rounds()
    settle()
    if (results.toMap, clones.toSet) != before then run()
    else
      val live = Core.reach(built.values.filter(f => f.name == f.instance).map(_.name).toSet, built)
      val dead = clones.filterNot(k => live(cloneName(k)))
      if dead.isEmpty then built.values.toList
      else
        unused ++= dead
        clones --= dead
        run()

  /** Judge the results again until none changes: each only loses parts. */
  private def settle(): Unit =
    val before = results.toMap
    before.foreach { case ((f, params), was) =>
      results((f, params)) = was meet log.withValue(Log())(walkWith(f, params)._2)
    }
    if results.toMap != before then settle()

  /** Per function with candidates (a clone of the type axis's under its function), each candidate in key order. */
  def candidates: Map[String, List[Candidate]] = (weights.keySet ++ clones ++ unused).toList.groupMap(k =>
    family(k._1)
  ) { k =>
    val why = if clones(k) then "" else reasons.getOrElse(k, "unused")
    Candidate(reportKey(k), removed(k), weights.getOrElse(k, 0L), why, charged = !forced(k))
  }.view.mapValues(_.sortBy(_.key)).toMap

  /** The function whose budget the clones of instance `f` are charged to. */
  private def family(f: String): String = typeClones.get(Steps.origin(f)).fold(Steps.origin(f))(_._1)

  /** A candidate's canonical key: the type key of its instance, if a clone of the type axis, then
    * its ownership mask (Rule CM6.5).
    */
  private def keyText(k: Key): String = typeKey(k) + text(k._2)

  /** The key in the report: the step of a step copy (`@2:lambda.77`) before the mask, so it is unique (§19). */
  private def reportKey(k: Key): String =
    val step = k._1.dropWhile(_ != '@')
    typeKey(k) + (if step.isEmpty then "" else step + " ") + text(k._2)

  /** The type key of a clone of the type axis, with its space, or nothing; that of a version without the tests its calls
    * proved ([[ReadVersions]]) with the version's suffix.
    */
  private def typeKey(k: Key): String =
    val f = Steps.origin(k._1)
    typeClones.get(f).fold("")((_, key) => key + ReadVersions.suffix(f) + " ")

  /** Rule CM5.4's rounds: rank and choose per function, then build what was chosen. */
  private def rounds(): Unit =
    val chosen = weights.keys.map(k => family(k._1)).toList.distinct.sorted.flatMap(choose)
    chosen.foreach(k => if !clones(k) then build(k))
    drain()
    if chosen.nonEmpty then rounds()

  private def choose(f: String): List[Key] =
    val size = byName.get(f).fold(absent(f))(g => Core.lets(g.body).size)
    val (whole, open) =
      weights.filter((k, _) => family(k._1) == f && !clones(k) && !unused(k)).partition((k, _) => grown(k._1))
    val already = clones.count(c => family(c._1) == f && !forced(c)) * size + spent.getOrElse(f, 0)
    val (chosen, why) =
      if ownership then
        Versions.rank(open, removed, keyText, Versions.Charges(size = size, spent = already, budget = budget))
      else (Nil, open.keys.map(_ -> "no ownership clones").toMap)
    reasons ++= why ++ whole.keys.map(_ -> "holds a helper")
    chosen

  /** Sites whose decision differs between the clone for `k` and the shared version. */
  private def removed(k: Key): Int =
    val (f, mask) = k
    removals.getOrElseUpdate(k, sites(f, mask).zip(sharedSites.getOrElseUpdate(f, sites(f, shared(f)))).count(_ != _))

  private def sites(f: String, mask: Mask): List[String] =
    log.withValue(Log())(walkAt(f, mask)._3.sites.toList)

  private def shared(f: String): Mask = full(f).map(_ => Set.empty)

  /** The canonical text of an ownership mask: per parameter with exclusive parts, its index and
    * the parts (`cell` for its own cell).
    */
  private def text(mask: Mask): String =
    mask.zipWithIndex.collect {
      case (parts, i) if parts.nonEmpty =>
        s"$i:" + parts.toList.map(_.fold("cell")((k, slot) => s"$k#$slot")).sorted.mkString(",")
    }.mkString(";")

  /** What a call of `f` at `mask` resolves to (Rules CM5.5, CM5.6): a `fip fn`'s one body whatever the mask. */
  private def target(f: String, mask: Mask): String =
    if fip(f) then f
    else if clones((f, mask)) then cloneName((f, mask))
    else f

  /** A clone's symbol name: its function's name and its canonical key (Rule CM5.1). */
  private def cloneName(k: Key): String = s"${k._1}#x[${text(k._2)}]"

  private def ensure(f: String): Unit =
    if queued.add(f) then queue.enqueue(f)

  private def drain(): Unit =
    if queue.nonEmpty then
      val f = queue.dequeue()
      build(f, if fip(f) then full(f) else shared(f), f)
      drain()

  private def build(k: Key): Unit =
    clones += k
    build(k._1, k._2, cloneName(k))

  /** Build `f` for `mask` as `name`. Its requests queue the versions they need and weigh their
    * candidates; a `fip` body, the shared version of a function it reaches, or a clone it forced, forces the clones it
    * requests instead, so that it never calls a version that tests counts (Rule CM5.5). A closure's code with a direct
    * copy ([[Steps]]) weighs nothing: the copy makes the same requests where the code runs.
    */
  private def build(f: String, mask: Mask, name: String): Unit =
    val (body, _, made) = log.withValue(Log())(walkAt(f, mask))
    built(name) = byName(f).copy(name = name, body = body, version = Some(Version(f, mask != full(f))))
    unownedBy(name) = made.unowned.toList
    val weight = if byName.contains(Steps.direct(f)) then 0L else Versions.weight(depths.getOrElse(f, 0))
    made.requests.foreach { (g, m) =>
      ensure(g)
      val k = (g, m)
      if fip(g) || !m.exists(_.nonEmpty) then ()
      else if fip(f) || forced((f, mask)) || region(f) && name == f then
        forced += k
        if !clones(k) then build(k)
      else weights(k) = weights.getOrElse(k, 0L) + weight
    }

  private lazy val depths: Map[String, Int] = Versions.depths(fns)

  private lazy val closures: Set[String] = Core.indirectEntries(fns)

  /** The functions that call a `fip fn`, directly or through others: where a part given alone is passed on (72c). */
  private lazy val toFip: Set[String] =
    Core.fix(byName.keySet.filter(fip).toSet)(s => s ++ fns.filter(g => Core.callees(g.body).exists(s)).map(_.name))

  /** The parameter `v` is a field of, given that part alone ([[parted]]): the only reading of a part without its cell
    * as owned, for a `fip fn` alone, and only with the parts the parameter was given.
    */
  private def givenPart(v: Atom.Var): Option[Own] =
    fieldsOf.get(v.name).flatMap((p, key) => parted.value.get(p).filter(_.part(key)))

  /** Every function a `fip fn` reaches, itself included: its shared version forces the clones it requests (a clone
    * the `fip fn` reaches is forced already; one only others call is an ordinary candidate).
    */
  private lazy val region: Set[String] = Core.reach(byName.keySet.filter(fip).toSet, byName)

  /** Per parameter, the parts its demand marks exclusive (`None` is the value's own cell). */
  private def full(f: String): Mask =
    table.params.getOrElse(f, Nil).map(n =>
      (if n.root == Demand.Excl then Set(None) else Set.empty) ++ n.parts.collect { case (k, Demand.Excl) => Some(k) }
    )

  /** `f`'s body walked for ownership `mask`: the version's body, its result's ownership and the log. */
  private def walkAt(f: String, mask: Mask): (Expr, Own, Log) =
    walkWith(f, mask.map(m => Own(m(None), m.flatten, rest = false)))

  /** The same for parameters of these ownerships. */
  private def walkWith(f: String, params: List[Own]): (Expr, Own, Log) =
    val fn = byName(f)
    val owns = fn.params.map(_.name).zipAll(params, "", Own.shared).toMap
    Core.tableEntries(fn.body).filter(byName.contains).foreach(g => log.value.requests += ((g, shared(g))))
    fieldsOf.clear()
    val part =
      owns.filter((p, o) => !o.root && o.listed.nonEmpty && !(fn.params.headOption.exists(_.name == p) && closures(f)))
    val (body, result) = parted.withValue(part)(current.withValue(f)(walk(fn.body, d.entry(fn), owns)))
    (body, result, log.value)

  /** A program point: the variables live after it, the path facts and the ownership so far. */
  final private case class At(live: Set[String], ctx: d.Ctx, owns: Map[String, Own]):
    /** Ownership of `a` here: shared if another live value or an earlier keep holds it, directly or
      * through an ancestor. Neither `a`'s own liveness nor a live part of it shares it: a user of the
      * result must also run the aliasing test ([[Demands.exclusive]]), as a call and a branch do.
      */
    def own(a: Atom): Own =
      a match
        case v: Atom.Var if v.ctype.refs =>
          val p = ctx.path(v.name)
          if live.exists(l => l != v.name && ctx.path(l).covers(p)) || ctx.kept.exists(_.covers(p)) then Own.shared
          else owns.getOrElse(v.name, Own.shared)
        case _ => Own.all

    def exclusive(v: String, args: List[String]): Boolean = d.exclusive(v, args, live, ctx)

  private def walk(e: Expr, ctx: d.Ctx, owns: Map[String, Own]): (Expr, Own) =
    e match
      case Ret(a) =>
        /** A branch result overlapping a value live after the join (or a keep) is a second reference to it. */
        val alias = Core.refsVar(a).exists(v => !d.exclusive(v.name, List(v.name), ctx.after, ctx))
        (e, if alias then Own.shared else At(ctx.after, ctx, owns).own(a))
      case Let(x, rhs, body) =>
        val live = (d.names(body) - x.name) ++ ctx.after
        val at = At(live, ctx, owns)
        val (rhs2, ox) = right(x, rhs, at)
        val (body2, r) = walk(body, d.forward(x, rhs, live, ctx), filled(rhs, at).updated(x.name, ox))
        (Let(x, rhs2, body2), r)
      case Expr.Dup(x, b) =>
        val (b2, r) = walk(b, ctx, owns)
        (Expr.Dup(x, b2), r)
      case Expr.Drop(x, b) =>
        val (b2, r) = walk(b, ctx, owns)
        (Expr.Drop(x, b2), r)

  /** The Core type of variable `v` of the function walked: a cell's, or an open instance's slot ([[Rc]]). */
  private def cellType(v: String): CType =
    val fn = byName(current.value)
    (fn.params ++ Core.lets(fn.body).map(_._1)).find(_.name == v).map(_.ctype).getOrElse(sys.error(
      s"internal: no variable $v to reuse"
    ))

  /** `rhs` rewritten to call versions, and its result's ownership (an abort's payload, or a suppressed one: shared). */
  private def right(x: Atom.Var, rhs: Rhs, at: At): (Rhs, Own) =
    val At(live, ctx, owns) = at
    rhs match
      case Rhs.Move(a)                                  => (rhs, at.own(a))
      case Rhs.Call(f, as, false) if byName.contains(f) => call(f, as, at)(Rhs.Call(_, _, runtime = false))
      case Rhs.Catch(f, as) if byName.contains(f)       => call(f, as, at)(Rhs.Catch(_, _))
      case Rhs.Call("fx_abort_payload" | "fx_suppressed_payload", _, true) => (rhs, Own.shared)
      case Rhs.Call(Methods.cloneCell, _, true)                            => (rhs, Own.shared)

      /** One word may be the field itself. */
      case Rhs.Call(f, _, true) if Accessors.placed(f) || Arrays.reads(f) => (rhs, Own.shared)

      /** Another package's function: its result may be a part of an argument, or have another reference. */
      case Rhs.Call(f, _, true) if Exports.imported(f) => (rhs, Own.shared)
      case FlatValues.Joined(ws)                       => (rhs, joined(ws, at))
      case FlatValues.Word(all, i)                     => (rhs, at.own(all).word(i))

      /** A write to an array this version owns asks for no other holder (Rule Q7.2). */
      case Rhs.Call(Arrays.Own, as @ List(a: Atom.Var, _), true) =>
        val alone = at.exclusive(a.name, List(a.name)) && at.own(a).root
        log.value.sites += s"write $alone"
        (if alone then Rhs.Call(Arrays.Alone, as, runtime = true) else rhs, Own.all)
      case Rhs.Call(_, _, true) | _: Rhs.Prim => (rhs, Own.all)
      case Rhs.Con(tag, fs)                   =>
        val made = construct(x, fs, at)
        table.reuses.getOrElse(current.value, Map.empty).get(x.name) match
          case Some(v) =>
            val cell = Atom.Var(v, cellType(v))
            val unconditional = at.own(cell).root
            log.value.sites += s"reuse $unconditional"
            (Rhs.Reuse(cell, tag, fs, unconditional), made)
          case None => (rhs, made)
      case Rhs.Field(o, slot, _) =>
        val parent = at.own(o)
        val of = Core.refsVar(o).flatMap(v => ctx.keys.get(v.name))
        val key = (of.getOrElse("?"), slot)
        Core.refsVar(o).filter(v => parted.value.contains(v.name)).foreach(v => fieldsOf(x.name) = (v.name, key))

        /** An exception is listed under the type its maker saw. Where `o`'s type is not known here (the layer an
          * `unfold`'s step returns) or names a type parameter, each one of this slot may be of this part.
          */
        val owned = parent.part(key) && (of.exists(known) || !parent.rest || !parent.listed.exists(_._2 == slot))
        (rhs, if parent.root then parent.copy(root = owned) else Own.shared)
      case Rhs.Closure(code, cs, _) =>
        val exclusive = target(code, full(code))
        log.value.requests += ((code, full(code)))
        (Rhs.Closure(code, cs, if exclusive == code then "" else exclusive), Own(root = true, Set.empty, rest = false))
      case Rhs.CallClosure(c, as, _) =>
        val ex = indirect(as, at)
        log.value.sites += s"closure $ex"
        (Rhs.CallClosure(c, as, ex), Own.shared)
      case Rhs.CallTable(t, entry, as, _) =>
        val ex = indirect(as, at)
        log.value.sites += s"table $ex"
        (Rhs.CallTable(t, entry, as, ex), Own.shared)
      case Rhs.If(c, t, f) =>
        val branch = ctx.copy(after = live)
        val ((t2, o1), (f2, o2)) = (walk(t, branch, owns), walk(f, branch, owns))
        (Rhs.If(c, t2, f2), o1 meet o2)
      case Rhs.Switch(s, cases) =>
        val walked = cases.map { (tag, c) =>
          val tags = Core.refsVar(s).fold(ctx.tags)(v => ctx.tags.updated(v.name, tag))
          (tag, walk(c, ctx.copy(after = live, tags = tags), owns))
        }
        (Rhs.Switch(s, walked.map((t, w) => (t, w._1))), walked.map(_._2._2).reduceOption(_ meet _).getOrElse(Own.all))
      case _ => (rhs, Own.shared)

  /** Whether a call through a closure or a table may take the exclusive pointer: this version
    * exclusively owns every counted argument in every part (Rules PR5.6, CM4.6).
    */
  private def indirect(as: List[Atom], at: At): Boolean =
    val args = as.flatMap(Core.refsVar).map(_.name)
    args.nonEmpty && as.forall {
      case v: Atom.Var if v.ctype.refs => at.exclusive(v.name, args) && at.own(v).whole
      case _                           => true
    }

  /** A constructor result: a fresh cell. A counted field `v` at part `(key, slot)` that is exclusive
    * and that no live value or other field overlaps (the test [[call]] makes before it trusts an
    * argument's parts) meets the result with its parts; any other field shares only its own slot,
    * or every part if the cell's key is unknown or names a type parameter (`List of A` in a
    * baseline version, which its callers read as `List of u64`). Sound: [[right]] reads claims only from the
    * root down through exclusive slots, so they cover the cell and the first kind's regions, where
    * each cell has one reference as long as `Demands` sees every alias between live values (paths
    * and keeps). Entering another field's region from there would give a cell a second reference,
    * so its parts never matter, whatever the types: a (type, slot) key it shares with the result is
    * only removed or met, never set.
    */
  private def construct(x: Atom.Var, fs: List[Atom], at: At): Own =
    val key = d.typeKey(x.name).filter(known)
    val fields = fs.flatMap(Core.refsVar).map(_.name)
    fs.zip(Layout.slots(fs.map(_.tpe))).foldLeft(Own.all) {
      case (acc, (v: Atom.Var, slot)) if v.ctype.refs =>
        stored(acc, if at.exclusive(v.name, fields) then at.own(v) else Own.shared, key.map((_, slot)))
      case (acc, _) => acc
    }

  /** Several words joined: each is exclusive under the test of [[construct]], and is a part of its own ([[Own.word]]). */
  private def joined(ws: List[Atom], at: At): Own =
    val names = ws.flatMap(Core.refsVar).map(_.name)
    val each = ws.map(w => if Core.refsVar(w).forall(v => at.exclusive(v.name, names)) then at.own(w) else Own.shared)
    Own.words(each)

  /** `acc`, a cell's ownership, with a field of ownership `o` stored at `part` (none if the cell's
    * key is unknown): see [[construct]].
    */
  private def stored(acc: Own, o: Own, part: Option[Need.Part]): Own =
    if o.root then acc meet o else part.fold(acc meet Own(root = true, Set.empty, rest = false))(acc.without)

  /** The ownership after `rhs`: a `Fill` of a hole of a cell in view stores its value into the cell
    * as [[construct]] stores a field (`spec/memory_management.md` §7.1), so a node built first is
    * owned as if it had been built after its fields.
    */
  private def filled(rhs: Rhs, at: At): Map[String, Own] =
    rhs match
      case Rhs.Fill(h: Atom.Var, v: Atom.Var) if v.ctype.refs =>
        holes(current.value).get(h.name).fold(at.owns) { (cell, slot) =>
          val o = if at.exclusive(v.name, List(v.name)) then at.own(v) else Own.shared
          val part = d.typeKey(cell.name).filter(known).map((_, slot))
          at.owns.updated(cell.name, stored(at.owns.getOrElse(cell.name, Own.shared), o, part))
        }
      case _ => at.owns

  private val holeMaps = mutable.HashMap.empty[String, Map[String, (Atom.Var, Int)]]

  /** The holes function `f` takes in its own cells: hole variable to cell and slot. */
  private def holes(f: String): Map[String, (Atom.Var, Int)] =
    holeMaps.getOrElseUpdate(
      f,
      byName.get(f).toList.flatMap(g => Core.lets(g.body)).collect {
        case (h, Rhs.Hole(c: Atom.Var, slot, _)) => h.name -> (c, slot)
      }.toMap
    )

  /** A call of user function `f`: it requests the version matching what the caller owns, and calls
    * the one it resolves to. Across it, a key naming a type parameter is trusted only if all is.
    */
  private def call(f: String, as: List[Atom], at: At)(make: (String, List[Atom]) => Rhs): (Rhs, Own) =
    val want = full(f)
    val args = as.flatMap(Core.refsVar).map(_.name)
    val mask = as.zipWithIndex.map { (a, i) =>
      val w = want.lift(i).getOrElse(Set.empty)
      a match
        case v: Atom.Var if v.ctype.refs && w.nonEmpty =>
          val o = at.own(v)
          if fip(f) && at.exclusive(v.name, args) && givenPart(v).nonEmpty then
            givenPart(v).fold(Set.empty[Option[Need.Part]])(o => w.filter(_.forall(o.part)))
          else if !fip(f) && toFip(f) && at.exclusive(v.name, args) && parted.value.contains(v.name) then
            w.filter(_.exists(k => parted.value(v.name).part(k) && known(k._1)))
          else if !o.root || !at.exclusive(v.name, args) then Set.empty[Option[Need.Part]]
          else w.filter(_.forall(k => o.part(k) && (known(k._1) || o.rest && o.listed.isEmpty)))
        case _ => w
    }
    log.value.sites += s"call ${text(mask)}"
    log.value.requests += ((f, mask))
    if fip(f) then
      as.zip(
        mask.zip(want)
      ).collect { case (v: Atom.Var, (m, w)) if m != w => v.name }.foreach(log.value.unowned += _)
    val owned = as.zip(mask).map {
      case (v: Atom.Var, m) if v.ctype.refs =>
        val o = if at.exclusive(v.name, args) then at.own(v) else Own.shared
        if o.whole then o else Own(m(None) || o.root, m.flatten, rest = false)
      case _ => Own.shared
    }
    val r = results.getOrElseUpdate((f, owned), Own.all)
    (
      make(target(f, mask), as),
      if r.listed.forall(k => k._1 == FlatValues.join || known(k._1)) then r else Own(r.root, Set.empty, rest = false)
    )

object Versions:

  /** Whether function `name` is a clone for an argument that is exclusive in more than its own cell: in parts that are
    * told apart by the types that hold them.
    */
  def byParts(name: String): Boolean = Kept.origin(name).split("#x\\[", 2).drop(1).exists(_.contains('#'))

  /** The reference clone budget of Rule CM5.3, in Core `let`s. */
  val budget: Int = 512

  /** Rule CM5.4's choice among a function's candidates `open`, with their weights: by descending `removed × weight`,
    * ties by key text, while `charges` allow. Those chosen, in that order, and why each other one was not. */
  def rank[K](
      open: collection.Map[K, Long],
      removed: K => Int,
      text: K => String,
      charges: Charges
  ): (List[K], Map[K, String]) =
    val ranked = open.keys.toList.sortBy(k => (-removed(k) * open(k), text(k)))
    ranked.foldLeft((List.empty[K], Map.empty[K, String])) { case ((chosen, why), k) =>
      val reason = if removed(k) == 0 then Some("removed = 0") else charges.refusal(chosen.size)
      reason.fold((chosen :+ k, why))(r => (chosen, why.updated(k, r)))
    }

  /** A function's charges against the clone budget (Rule CM5.3), each of its clones costing its baseline `size`. */
  final case class Charges(size: Int, spent: Int, budget: Int):

    /** Why one more clone, after `chosen` others, is not built, if it is not. */
    def refusal(chosen: Int): Option[String] =
      if size > budget then Some("larger than B")
      else if spent + (chosen + 1) * size > budget then Some("budget exhausted")
      else None

  /** Rule CM5.4's weight of one request made at depth `d`: `8^d`, `d` capped at 20 to fit a `Long`. */
  def weight(d: Int): Long = 1L << (3 * math.min(d, 20))

  /** Per function of `fns`, the number of loop steps that lexically enclose its body (Rule CM5.4's
    * `d`): a closure passed to a derived loop is one step deeper than the function that builds it,
    * any other closure is as deep, and a fused loop ([[Fusion]]) is one step deeper than its caller
    * (the second loop of a fused `fold`, `<loop>.up`, as deep as the first), and the direct copy of
    * a closure's code ([[Steps]]), and the later rounds of a loop ([[FirstStep]]), as deep as the code. Other functions
    * are at depth 0.
    */
  def depths(fns: List[Fn]): Map[String, Int] =
    val loops =
      Seq(
        ".fold[",
        ".unfold[",
        ".unfoldN[",
        ".foldLeft[",
        ".map[",
        ".foldDown[",
        ".foldUp[",
        ".unfoldLoop[",
        ".unfoldNLoop[",
        ".mapLoop["
      )
    val lets = fns.groupMap(_.name)(f => Core.lets(f.body)).view.mapValues(_.flatten).toMap

    /** What the code of `f` leads to, last first, and how many steps deeper. */
    val inner = lets.map { (f, own) =>
      val steps = own.collect {
        case (_, Rhs.Call(g, as, false)) if loops.exists(g.contains) => as.flatMap(Core.refsVar).map(_.name)
      }.flatten.toSet
      f -> own.collect {
        case (x, Rhs.Closure(code, _, _))                      => code -> (if steps(x.name) then 1 else 0)
        case (_, Rhs.Call(h, _, false)) if Steps.isExplicit(h) => h -> (if loops.exists(f.contains) then 1 else 0)
        case (_, Rhs.Call(g, _, false)) if Fusion.loop(g, f) && !FirstStep.isLater(g) =>
          g -> (if g.startsWith(s"$f.") || Steps.origin(g) == Steps.origin(f) then 0 else 1)
      }.reverse
    }

    /** Adds the depths of `left` and of all they lead to, each function visited once. Of several ways to a function, the
      * one that is last in the code counts, so the last is gone first.
      */
    @annotation.tailrec
    def visited(left: List[(String, Int)], depth: Map[String, Int]): Map[String, Int] =
      left match
        case Nil                                 => depth
        case (f, _) :: rest if depth.contains(f) => visited(rest, depth)
        case (f, k) :: rest                      =>
          visited(inner.getOrElse(f, Nil).map((g, d) => g -> (k + d)) ::: rest, depth.updated(f, k))

    val closures = lets.iterator.flatMap((f, own) =>
      own.collect {
        case (_, Rhs.Closure(code, _, _))                    => code
        case (_, Rhs.Call(g, _, false)) if Fusion.loop(g, f) => g
      }
    ).toSet
    val explicit = fns.map(_.name).filter(Steps.isExplicit).toSet
    val later = fns.map(_.name).filter(FirstStep.isLater)
    val copies =
      (closures.map(c => Steps.direct(c) -> c) ++ explicit.map(h => h -> Steps.origin(h)) ++
        later.map(h => h -> FirstStep.loop(h))).toMap
    val roots = fns.map(_.name).filterNot(f => closures(f) || copies.contains(f) || explicit(f))
    val code = visited(roots.reverse.map(_ -> 0), Map.empty)
    copies.flatMap((d, c) => code.get(c).map(d -> _)) ++ code
