package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** Frame placement (`spec/memory_management.md` §5.3, Rule MM7.1): which cells the code generator bumps on a frame
  * area instead of the heap, and which area each call builds its result in, after [[Consume]], before [[Aborts]] and
  * [[Rc]].
  *
  * Each constructor and each direct call may have an [[Area]]; [[place]] alone decides it. `Own` is the function's own
  * area, reset when it returns, jumps back to its start, no longer uses it, or holds nothing in it between two results of
  * unbounded size ([[Frames.scope]]). `Dest` is the area its caller gives in the hidden last parameter (`takes`), or the
  * heap where that is null. A cell without an area is on the heap. A call without one passes null, as a `handle` does;
  * one through a closure or a table passes nothing, and builds on the heap.
  *
  * A value has `Own` only where [[Memory]] says that it lives no longer (`framed`), and `Dest` only where it surely is
  * in the result; its uses must show that only cells of the same area point to it (Rule MM4.1) and no code reuses it, but
  * for a callee that only rebuilds it in place ([[inPlace]], Rule PR6.3.b).
  * Each use of the value, and of every variable that holds it or a part of it, is one of these: a field read, a `match`
  * or a print; a field of a cell in the same area, given when that cell is built or filled into its hole later; an
  * argument of a direct call whose parameter is not kept ([[kept]]), or is to the callee a cell of the area that the
  * call gives it; for `Dest`, the result. And:
  *   - A cell with an area holds only static cells and cells of that area, so a reset owes no `drop` (Rule MM4.2
  *     without a drop list; [[Loans]] then adds cells that borrow what they hold). The result of a call is one of these only where every value the callee returns is; a
  *     parameter counts as one of `Dest` where every call passes such a cell, or the hole of one, for the area it gives.
  *   - A value in `Dest` is in the result on every path that returns ([[surely]]), so a call leaves nothing else in
  *     its caller's area, however many steps a loop took. A call that aborts leaves what it had built there; the caller
  *     returns then, or goes on after a `handle`, which gives its subject no area.
  *   - An argument of a tail call that may lead back to the function is not in `Own`: the frame would have to outlive the
  *     call, and a recursion that runs in constant stack would not any more.
  *   - Nor has the result of a call whose callee may pass its area on, so of a size that no function's text bounds, in a
  *     function that another call, not in tail position, may lead back to: every level would hold its own until the
  *     last returns.
  *
  * [[Rc]] skips a variable that surely holds a cell of the function's own area or a static one (`frame`); every other
  * is counted, and the count word of a frame cell, its sentinel, makes `dup` and `drop` nothing (Rule MM7.3).
  *
  * '''Bare cells.''' A constructor's cell in `Own` that is given all its references at once is allocated without its
  * count word, as Rule MM3.1 has it, when nothing can count it: every variable that may hold it, or a part of it,
  * holds only bare cells, and is only read, `match`ed, stored into another bare cell of the activation, or passed to a
  * parameter that takes a bare cell ([[bareParameters]]); a call that does so goes to a clone `g#bare<indices>`
  * compiled for it, whose reference counting skips every holder of those parameters, slots of parameter type included.
  * A cell with a reference field is bare only if what it holds is, so a static cell (a full header) never meets a bare
  * one in a variable. A cell in `Dest` keeps the count word, as it may be on the heap; the result of a call that
  * surely is on the caller's frame and holds no reference ([[flat]]) is a bare cell to the caller, from behind that
  * word on.
  *
  * @param fns the functions, with the clones and the calls that use them
  * @param areas per function, the constructors and the calls with an area; a call only where its callee takes one
  * @param frame per function, the variables that surely hold a cell of its own area or a static one
  * @param clones each `#bare` clone and the function it is a clone of
  * @param bare per function, the variables that hold bare cells, laid out without the count word
  * @param framed the parameters, by function and index, that surely get a cell of a frame, or a static one, at every call,
  *   which a build with `internal` off tests ([[EmitLLVM]], `fx_framed`)
  * @param borrowing per function, the constructors of its own area whose cells borrow the counted references they are
  *   given ([[Loans]]); their variables, with what is read from them, are in `frame`
  */
final case class Frames(
    fns: List[Fn],
    areas: Map[String, Map[String, Frames.Area]],
    frame: Map[String, Set[String]],
    clones: Map[String, String],
    bare: Map[String, Set[String]],
    framed: Set[(String, Int)],
    borrowing: Map[String, Set[String]]
):
  /** The function whose code `f` is: the one a `#bare` clone is a clone of, else `f`. */
  def origin(f: String): String = clones.getOrElse(f, f)

  /** Where `f` builds the constructor, or the result of the call, bound to `x`; none for the heap. */
  def area(f: String, x: String): Option[Frames.Area] = areas.get(f).flatMap(_.get(x))

  /** Whether `f` has the hidden parameter. */
  def takes(f: String): Boolean = uses(f, Frames.Area.Dest)

  /** Whether `f` marks its own area on entry, and resets it. */
  def scoped(f: String): Boolean = uses(f, Frames.Area.Own)

  private def uses(f: String, area: Frames.Area): Boolean = areas.get(f).exists(_.valuesIterator.contains(area))

  /** Where `f`, reference-counted, resets its own area before it returns, if it uses the area. The check of counted code
    * (`formal/`) does not see these resets: a cell read after one is found only by a checked build.
    */
  def scope(f: Fn): Option[Frames.Scope] =
    Option.when(scoped(f.name)) {
      val results = Frames.owned(areas(f.name))

      /** The results of a fork's sides are all built where it is made ([[Forks]]), not where each is read. */
      val forks = Core.lets(f.body).collect {
        case (x, Rhs.Call(side, (fork: Atom.Var) :: _, true)) if Forks.reads(side) && results(x.name) =>
          x.name -> fork.name
      }.toMap
      val own = results ++ forks.values
      val built = large.getOrElse(f.name, Set.empty).map(x => forks.getOrElse(x, x))
      Frames.Scope(
        Frames.Facts(f).group(own),
        Frames.pile(f, own, built, limited = false).resets,
        Frames.untouched(f.body, own)
      )
    }

  private lazy val large: Map[String, Set[String]] = Frames.large(fns, areas)

object Frames:

  enum Area:
    case Own, Dest

  /** Where a function resets its own area before it returns: at the first expression that [[closes]] it, and before the
    * `let`s `resets`, after which it may use it again.
    *
    * @param held the variables that hold a cell of the area, a part of one or the address of a hole in one
    * @param untouched the `let`s before which nothing was built in the area, so that it needs no reset there
    */
  final case class Scope(held: Set[String], resets: Set[String], untouched: Set[String]):

    /** Whether the area can be reset for good before `e`, which ends the function's body: from there on no cell of it is
      * made or used.
      *
      * ponytail: walks the rest of the body at each `let` until the area is closed; one walk from the end if large
      * functions make this show up.
      */
    def closes(e: Expr): Boolean =
      !e.freeVars.exists(v => held(v.name)) && !Core.lets(e).exists((x, _) => held(x.name))

  /** The `let`s of `body` that no path reaches with one of `own` built. A name that two branches bind is none of them. */
  private def untouched(body: Expr, own: Set[String]): Set[String] =
    def before(e: Expr): List[String] =
      e match
        case Let(x, rhs, b) =>
          val inside = Core.branches(rhs)
          val builds = own(x.name) || inside.exists(Core.lets(_).exists((y, _) => own(y.name)))
          x.name :: inside.flatMap(before) ++ (if builds then Nil else before(b))
        case Expr.Dup(_, b)  => before(b)
        case Expr.Drop(_, b) => before(b)
        case _: Ret          => Nil
    val names = Core.lets(body).map(_._1.name)
    before(body).toSet -- names.diff(names.distinct)

  /** Per function, the calls that build in its own area a result whose size no function's text bounds: the callee passes
    * its destination on to a recursion, or is in one.
    */
  private def large(fns: List[Fn], areas: Map[String, Map[String, Area]]): Map[String, Set[String]] =
    def calls(area: Area) = fns.map(f =>
      f.name -> Core.lets(f.body).collect {
        case (x, Rhs.Call(g, _, false)) if areas.get(f.name).flatMap(_.get(x.name)).contains(area) => x.name -> g
      }
    ).toMap
    val passes = calls(Area.Dest)
    val unbounded = Core.fix(passes.keySet)(fs => fs.filter(passes(_).exists((_, g) => fs(g))))
    calls(Area.Own).map((f, xs) => f -> xs.collect { case (x, g) if unbounded(g) => x }.toSet)

  /** What the walk [[pile]] knows: the large results built since the area was last empty, the `let`s before which it is
    * reset, and the calls whose result is not to be there.
    */
  final private case class Pile(built: Set[String], resets: Set[String], over: Set[String])

  /** The `let`s of `f` before which its own area, with the cells and results `own`, is reset though `f` may go on using
    * it: no variable that holds a cell there is used from there on, and since the area was last empty one of the `large`
    * results was built. Lists that `f` uses one after another so take the room of the largest, not of all. A name that two
    * branches bind ([[Rc]] so names the end of a cell in each) names no such place.
    *
    * If `limited`, a large result is `over`, and taken to be on the heap, where another in the area is dead already. In a
    * chain of `map`s that each read the list before, all of them would else stay to the end.
    */
  private def pile(f: Fn, own: Set[String], large: Set[String], limited: Boolean): Pile =
    val facts = Facts(f)
    val names = Core.lets(f.body).map(_._1.name)
    val repeated = names.diff(names.distinct).toSet
    val held = scala.collection.mutable.HashMap.empty[Set[String], Set[String]]
    def holders(xs: Set[String]) = held.getOrElseUpdate(xs, facts.group(xs))
    def walk(e: Expr, after: => Set[String], p: Pile): Pile =
      e match
        case Ret(_)            => p
        case Expr.Dup(_, b)    => walk(b, after, p)
        case Expr.Drop(_, b)   => walk(b, after, p)
        case Let(x, rhs, body) =>
          lazy val used = e.freeVars.map(_.name) ++ after
          def dead(xs: Set[String]) = !holders(xs).exists(used)
          val empty = p.built.nonEmpty && !repeated(x.name) && dead(own -- p.over)
          val now = if empty then p.copy(built = Set.empty, resets = p.resets + x.name) else p
          lazy val later = body.freeVars.map(_.name) ++ after
          val next =
            if !large(x.name) then
              Core.branches(rhs).foldLeft(now) { (all, b) =>
                val one = walk(b, later, all.copy(built = now.built))
                one.copy(built = one.built ++ all.built)
              }
            else if limited && now.built.exists(y => dead(Set(y))) then now.copy(over = now.over + x.name)
            else now.copy(built = now.built + x.name)
          walk(body, after, next)
    walk(f.body, Set.empty, Pile(Set.empty, Set.empty, Set.empty))

  /** How a use treats the value of a variable: `Into(x)`, variable `x` holds it or a part of it
    * (an alias, a counted field read, a branch's result, the address of a hole in it); `In(x)`, a field of the cell `x`,
    * given when it is built or filled in later, or of the caller's cell with the hole `x`; `Arg`, argument `i` of the
    * direct call of `f` bound to `y`; `Read`, a `match`, a read of a field that is not a reference or, of a hole's
    * address, its fill; `Shown`, printed by the runtime, which may count on the word before the cell; `Result`, the
    * function's result; `Rebuilt(x)`, the cell `x` is built in its memory with no test, and `Put(x)`, a field of such an `x`
    * ([[inPlace]]); `Out`, anything else.
    */
  private[backend] enum Use:
    case Into(x: String)
    case In(x: String)
    case Arg(f: String, i: Int, y: String)
    case Rebuilt(x: String)
    case Put(x: String)
    case Read, Shown, Result, Out

  /** A function's uses, the variables each variable flows into, and its `let`s. */
  final private[backend] case class Facts(fn: Fn):
    val defs: Map[String, Rhs] = Core.lets(fn.body).map((x, r) => x.name -> r).toMap

    /** The parameters with a reference or a hole's address, and their positions. */
    val params: Map[String, Int] = fn.params.zipWithIndex.flatMap((p, i) => followed(List(p)).map(_ -> i)).toMap

    /** The cell of this function that `h` is a hole of; none where a caller gave `h`. */
    def cell(h: String): Option[String] =
      defs.get(h).collect { case Rhs.Hole(c: Atom.Var, _, _) => c.name }

    val uses: List[(String, Use)] = Frames.uses(fn.body, None).map {
      case (v, Use.In(x)) => v -> Use.In(cell(x).getOrElse(x))
      case use            => use
    }

    /** What is filled into the holes of each cell, and into each hole that is a parameter. */
    private val fills: Map[String, List[String]] = Core.lets(fn.body).collect {
      case (_, Rhs.Fill(h: Atom.Var, v)) => cell(h.name).getOrElse(h.name) -> vars(List(v))
    }.groupMapReduce(_._1)(_._2)(_ ++ _)

    /** What the cell `x`, or the caller's cell with the hole `x`, is given to hold. */
    def content(x: String): Set[String] = (vars(defs.get(x).fold(Nil)(Core.atoms)) ++ fills.getOrElse(x, Nil)).toSet

    /** The `let`s, each with whether its value is the function's result. */
    val ends: List[(Atom.Var, Rhs, Boolean)] = Frames.ends(fn.body, last = true)
    private val byVar: Map[String, List[Use]] = uses.groupMap(_._1)(_._2)
    private val flows = uses.collect { case (v, Use.Into(x)) => (v, x) }
    private val into: Map[String, List[String]] = flows.groupMap(_._1)(_._2)
    private val sources: Map[String, List[String]] = flows.groupMap(_._2)(_._1)

    /** `roots` and every variable that holds one of them or a part of one. */
    def group(roots: Set[String]): Set[String] = closure(roots, into)

    private val homes = uses.collect { case (v, Use.Rebuilt(x)) => (v, x) }
    private lazy val onward = (flows ++ homes).groupMap(_._1)(_._2)
    private lazy val origin = (flows ++ homes).groupMap(_._2)(_._1)

    /** [[group]], with the cells built in the memory of one of them. */
    def rebuilt(roots: Set[String]): Set[String] = closure(roots, onward)

    def usesOf(group: Set[String]): List[Use] = group.toList.flatMap(byVar.getOrElse(_, Nil)).distinct

    /** The arguments of each direct call, by the variable it binds. */
    lazy val calls: Map[String, List[Atom]] =
      defs.collect { case (y, Rhs.Call(_, as, false)) => y -> as; case (y, Rhs.Catch(_, as)) => y -> as }

    /** Whether every variable of `group` holds only what `held` holds. */
    def only(group: Set[String], held: Set[String]): Boolean =
      group.forall(z => sources.getOrElse(z, Nil).forall(held))

    /** Whether every use of `group` keeps nothing: it is held by another variable (which is in the
      * group), read, `match`ed or lent to a call whose parameter `lent` says is not kept, or `more`
      * accepts it.
      */
    def harmless(group: Set[String], lent: (String, Int) => Boolean)(more: Use => Boolean): Boolean =
      keeping(group, lent).forall(more)

    /** The uses of `group` that may keep the value: all but those [[harmless]] accepts by itself. */
    def keeping(group: Set[String], lent: (String, Int) => Boolean): List[Use] =
      usesOf(group).filter {
        case Use.Into(_) | Use.Read => false
        case Use.Arg(g, i, _)       => !lent(g, i)
        case _                      => true
      }

    /** The constructors, the calls and the parameters that the values of `vs` come from or are read out of, but static
      * cells; none where one may come from anything else. With `inPlace`, a cell built in the memory of another comes
      * from where that does, and none may have a hole, as what fills that is not looked at.
      */
    def origins(vs: Set[String], inPlace: Boolean = false): Option[Set[String]] =
      closure(vs, if inPlace then origin else sources).foldLeft(Option(Set.empty[String])) { (acc, z) =>
        acc.flatMap(found =>
          if params.contains(z) then Some(found + z)
          else
            defs.get(z).collect {
              case Rhs.Con(_, Nil) | Rhs.Closure(_, Nil, _) | _: Rhs.Static                       => found
              case Rhs.Call("fx_hole", _, true) if !inPlace                                       => found
              case _: Rhs.Reuse if inPlace && origin.contains(z)                                  => found
              case _: Rhs.Con | Rhs.Call(_, _, false)                                             => found + z
              case Rhs.Field(o, _, _) if Core.countedVar(o).isDefined                             => found
              case _: Rhs.Hole                                                                    => found
              case _: Rhs.Move | _: Rhs.If | _: Rhs.Switch | Rhs.Call(Accessors.openGet, _, true) => found
            }
        )
      }

    /** The [[origins]] of the function's result. */
    def results: Option[Set[String]] = origins(uses.collect { case (v, Use.Result) => v }.toSet)

    /** The function `x` is the result of a direct call of. */
    def callee(x: String): Option[String] = defs.get(x).collect { case Rhs.Call(g, _, false) => g }

  /** Every cell on the heap (`--no-frames`). */
  def none(fns: List[Fn]): Frames = Frames(fns, Map.empty, Map.empty, Map.empty, Map.empty, Set.empty, Map.empty)

  /** `exported`: the functions other packages call; `fips`: the `fip fn`s; `reuse`: whether a cell may go to a
    * function that rebuilds it in place ([[inPlace]]).
    */
  def apply(
      fns: List[Fn],
      memory: MemoryTable,
      exported: Set[String] = Set.empty,
      fips: Set[String] = Set.empty,
      reuse: Boolean = true
  ): Frames =
    val facts = fns.map(f => f.name -> Facts(f)).toMap
    val indirect = Core.indirectEntries(fns)
    val (areas, frame, framed) =
      place(facts, memory, indirect, exported, Core.reach(fips, fns.map(f => f.name -> f).toMap), reuse)
    val own = areas.map((f, in) => f -> owned(in))
    val bareParams = bareParameters(facts, Results.unseen(fns))
    val bareRoots = bareCells(facts, own, frame, bareParams)
    val bare = facts.map((f, fs) => f -> fs.group(bareRoots(f)))
    val bareOf = bareClones(facts, bare)
    val made = bareOf.map { case (c, (g, vs)) => facts(g).fn.copy(name = c, body = rename(facts(g).fn.body, vs)) }
    Frames(
      fns.map(f => f.copy(body = rename(f.body, bare(f.name)))) ++ made,
      areas ++ bareOf.map { case (c, (g, _)) => c -> areas(g) },
      frame ++ bareOf.map { case (c, (g, vs)) => c -> (frame(g) ++ vs) },
      bareOf.map { case (c, (g, _)) => c -> g },
      bare ++ bareOf.map { case (c, (_, vs)) => c -> vs },
      framed ++ bareOf.toList.flatMap { case (c, (g, _)) => framed.collect { case (`g`, i) => c -> i } },
      Map.empty
    )

  /** `roots` and every variable `edges` reaches from them. */
  private def closure(roots: Set[String], edges: Map[String, List[String]]): Set[String] =
    Core.closure(roots, edges.getOrElse(_, Nil))

  private[backend] def vars(as: List[Atom]): List[String] = as.flatMap(Core.refsVar).map(_.name)

  private def followed(as: List[Atom]): List[String] =
    as.collect { case v: Atom.Var if v.ctype.refs || v.ctype == CType.Hole => v.name }

  /** The uses in `e` of counted variables and of the addresses of holes; `into` is the variable a `Ret` flows into, if a
    * branch's.
    */
  private def uses(e: Expr, into: Option[String]): List[(String, Use)] =
    e match
      case Ret(a)            => vars(List(a)).map(_ -> into.fold(Use.Result)(Use.Into(_)))
      case Expr.Dup(_, b)    => uses(b, into)
      case Expr.Drop(_, b)   => uses(b, into)
      case Let(x, rhs, body) =>
        def all(as: List[Atom], u: Use) = followed(as).map(_ -> u)
        def args(f: String, as: List[Atom]) =
          as.zipWithIndex.flatMap((a, i) => all(List(a), Use.Arg(f, i, x.name)))
        def branch(b: Expr) = uses(b, Some(x.name))
        lazy val read = if x.ctype.counted then Use.Into(x.name) else Use.Read
        val here = rhs match
          case Rhs.Move(a)                                             => all(List(a), Use.Into(x.name))
          case Accessors.Read(o, _)                                    => all(List(o), read)
          case FlatValues.Word(o, _)                                   => all(List(o), read)
          case Rhs.Call(f, as, true) if DiagnosticRuntime.isRuntime(f) => all(as, Use.Shown)
          case Rhs.Call(f, as, true)                                   =>
            val (lent, owned) = RuntimeCalls.args(f, as)
            all(lent, Use.Read) ++ all(owned, Use.Out)
          case Rhs.Switch(s, cases)     => all(List(s), Use.Read) ++ cases.flatMap(c => branch(c._2))
          case Rhs.If(_, t, f)          => branch(t) ++ branch(f)
          case Rhs.Con(_, fs)           => all(fs, Use.In(x.name))
          case Rhs.Hole(c, _, _)        => all(List(c), Use.Into(x.name))
          case Rhs.Fill(h: Atom.Var, v) => all(List(h), Use.Read) ++ all(List(v), Use.In(h.name))
          case Rhs.Call(f, as, false)   => args(f, as)
          case Rhs.Catch(f, as)         => args(f, as)
          case Rhs.Reuse(c, _, fs, true) if c.tpe == CType.Boxed && !fs.exists(_.tpe.slot) =>
            all(List(c), Use.Rebuilt(x.name)) ++ all(fs, Use.Put(x.name))
          case other => all(Core.atoms(other), Use.Out)
        here ++ uses(body, into)

  /** The `let`s of `e`, each with whether its value is the function's result; `last`, whether that of `e` is. */
  private def ends(e: Expr, last: Boolean): List[(Atom.Var, Rhs, Boolean)] =
    e match
      case Ret(_)          => Nil
      case Expr.Dup(_, b)  => ends(b, last)
      case Expr.Drop(_, b) => ends(b, last)
      case Let(x, rhs, b)  =>
        val here = last && b == Ret(x)
        (x, rhs, here) :: Core.branches(rhs).flatMap(ends(_, here)) ++ ends(b, last)

  /** The variables of `fs` whose value is in the function's result, itself or in a field of a cell there, on every path
    * that returns from where they are bound. `sure`: the parameters known to be there; for a hole, the cell it is in. Every
    * variable, where no path returns (a panic, or the unit that stands for the value of dead code after an abort; a
    * function that returns a unit has no cell in its result to place).
    */
  private def surely(fs: Facts, sure: Set[(String, Int)]): Set[String] =
    val all = fs.params.keySet ++ Core.lets(fs.fn.body).collect { case (x, _) if x.ctype.counted => x.name }
    def go(e: Expr): Set[String] =
      e match
        case Ret(Atom.UnitC)                              => all
        case Ret(a)                                       => vars(List(a)).toSet
        case Expr.Dup(_, b)                               => go(b)
        case Expr.Drop(_, b)                              => go(b)
        case Let(_, _: Rhs.Panic | Rhs.Switch(_, Nil), _) => all
        case Let(_, Rhs.Fill(h: Atom.Var, v), body)       =>
          val rest = go(body)
          if fs.cell(h.name).fold(fs.params.get(h.name).exists(i => sure((fs.fn.name, i))))(rest) then
            rest ++ vars(List(v))
          else rest
        case Let(x, rhs, body) =>
          val rest = go(body)
          if !rest(x.name) then rest
          else
            rest ++
              (rhs match
                case _: Rhs.Move | _: Rhs.Con => vars(Core.atoms(rhs))
                case Rhs.Call(g, as, false)   => vars(as.zipWithIndex.collect { case (a, i) if sure((g, i)) => a })
                case _                        =>
                  val branches = Core.branches(rhs).map(b => (go(b), Core.lets(b).map(_._1.name)))
                  branches.map(_._1).reduceOption(_ & _).getOrElse(Set.empty) ++
                    branches.flatMap((s, bound) => bound.filter(s)))
    go(fs.fn.body)

  /** Per function, what [[surely]] is in its result. A parameter is there if the function puts it there; the cell with
    * the hole a parameter is, if that is so of the cell at every call: it is an argument the callee puts into its result,
    * or the call's result is the caller's and the cell is in that. So a cell that a loop links behind the one before it is
    * in the result as the first one is.
    */
  private def returned(facts: Map[String, Facts]): Map[String, Set[String]] =
    val passed = facts.toList.flatMap((f, fs) =>
      fs.ends.collect { case (_, Rhs.Call(g, as, false), last) => (g, (f, as, last)) }
    ).groupMap(_._1)(_._2)
    def results(sure: Set[(String, Int)]) = facts.map((f, fs) => f -> surely(fs, sure))
    results(Core.fix(parameters(facts)) { sure =>
      val in = results(sure)
      sure.filter { (f, i) =>
        val p = facts(f).fn.params(i)
        if p.ctype != CType.Hole then in(f)(p.name)
        else
          passed.getOrElse(f, Nil).forall { (caller, as, last) =>
            as(i) match
              case h: Atom.Var =>
                val from = facts(caller)
                from.cell(h.name).fold(last && from.params.get(h.name).exists(j => sure((caller, j)))) { c =>
                  last && in(caller)(c) ||
                  vars(as.zipWithIndex.collect { case (a, j) if sure((f, j)) => a }).contains(c)
                }
              case _ => false
          }
      }
    })

  /** The parameters of `facts` with a reference or a hole's address. */
  private def parameters(facts: Map[String, Facts]): Set[(String, Int)] =
    facts.toList.flatMap((f, fs) => fs.params.values.map(f -> _)).toSet

  /** The parameters a function may keep beyond a call: those that reach anything but a read, a
    * `match` or another call's parameter that is not kept, and every hole. The least such set, grown from none over
    * the call graph, so a parameter only passed round a recursion is not kept.
    */
  private def kept(facts: Map[String, Facts]): Set[(String, Int)] =
    Core.fix(Set.empty[(String, Int)]) { keeps =>
      keeps ++ facts.values.flatMap { fs =>
        fs.fn.params.zipWithIndex.collect {
          case (p, i)
              if !keeps((fs.fn.name, i)) &&
                (p.ctype == CType.Hole || p.ctype.refs &&
                  !fs.harmless(fs.group(Set(p.name)), (g, j) => facts.contains(g) && !keeps((g, j)))(_ == Use.Shown)) =>
            (fs.fn.name, i)
        }
      }
    }

  /** The parameters whose cells a function may take apart and rebuild in place with no test, and keeps no other way (the
    * owner's decision F3): each with those whose cells it may link to them, itself included. All of them have to lie in
    * the same area, as a cell refers only to cells of its own area and static ones (Rule MM11.4). What is put into a
    * rebuilt cell is static or comes from such a parameter. A caller may then give them cells of its frame: nothing is
    * counted or freed there, and the new cell lies where the old one did.
    *
    * Grown from none kept and none linked until both agree with the call graph.
    */
  private def inPlace(
      facts: Map[String, Facts],
      keeps: Set[(String, Int)],
      judged: Set[String]
  ): Map[(String, Int), Set[Int]] =
    val all = facts.view.filterKeys(f => !judged(f) && !Forks.lane(f)).toMap

    def next(now: (Set[(String, Int)], Map[(String, Int), Set[Int]])) =
      val (kept, mates) = now
      val found = all.toList.flatMap { (f, fs) =>
        /** The parameters that `v` comes from, if from nothing else but static cells. */
        def from(vs: Set[String]): Option[Set[Int]] =
          fs.origins(vs, inPlace = true).filter(_.forall(fs.params.contains)).map(_.map(fs.params))
        fs.params.toList.filter((p, _) => fs.fn.params(fs.params(p)).ctype == CType.Boxed).map { (p, i) =>
          val group = fs.rebuilt(Set(p))
          val links = fs.usesOf(group).map {
            case Use.Into(_) | Use.Read | Use.Shown => Some(Set.empty[Int])
            case Use.Rebuilt(x)                     => from(fs.uses.collect { case (v, Use.Put(`x`)) => v }.toSet)
            case Use.Put(x)                         => from(Set(x))
            case Use.Arg(g, j, y)                   =>
              if !all.contains(g) || kept((g, j)) then None
              else from(mates.getOrElse((g, j), Set(j)).filter(_ != j).flatMap(k => followed(List(fs.calls(y)(k)))))
            case _ => None
          }
          (f, i) -> links.foldLeft(Option(Set(i)))((a, b) => a.flatMap(x => b.map(x ++ _)))
        }
      }
      val lost = found.collect { case (p, None) => p }.toSet
      val linked = found.collect { case (p, Some(js)) => p -> js }.toMap
      val grown = mates.map { case (p @ (f, i), js) =>
        val more = js ++ linked.getOrElse(p, Set.empty)
        p ->
          (more ++ more.flatMap(j => mates.getOrElse((f, j), Set(j))) ++
            linked.collect { case ((`f`, j), ks) if ks(i) => j })
      }
      (
        kept ++ lost ++ grown.collect { case (p @ (f, _), js) if js.exists(j => kept((f, j)) || lost((f, j))) => p },
        grown
      )

    val boxed = all.toList.flatMap((f, fs) => fs.params.values.map(f -> _))
    val (kept, mates) = Core.fix((
      boxed.filter((f, i) => all(f).fn.params(i).ctype != CType.Boxed).toSet,
      boxed.map(p => p -> Set(p._2)).toMap
    ))(next)
    mates.filter((p, _) => keeps(p) && !kept(p))

  /** A constructor or a call that may have an area, or a parameter whose argument may be of the destination: what its
    * fields come from ([[Facts.origins]]), and the uses that may keep it or a part of it.
    */
  final private case class Root(area: Area, content: Set[String], uses: List[Use])

  /** What [[place]] assumes, and checks until it agrees with itself.
    *
    * @param areas per function, the constructors and the calls with an area, and the parameters that it treats as cells of
    *   its destination
    * @param returning the functions whose every result is a static cell or one of their destination
    * @param arrives the parameters for which every call passes a static cell or one of the destination it gives, or the hole
    *   of one
    * @param takes the functions with the hidden parameter
    */
  final private case class Placed(
      areas: Map[String, Map[String, Area]],
      returning: Set[String],
      arrives: Set[(String, Int)],
      takes: Set[String]
  )

  /** The arguments a call passes in registers, floats apart, on the host with the fewest (x86-64). */
  private val registers = 6

  /** Whether `f` has no register left for the hidden parameter. */
  def crowded(f: Fn): Boolean =
    f.params.count(_.ctype match { case _: CType.Float => false; case _ => true }) >= registers

  /** The areas of every function's constructors and calls, and the variables that surely hold a cell of their
    * function's own area or a static one. The areas are the greatest set that agrees with itself, so a recursive
    * function may build its result in its caller's area. A function takes the parameter if it builds something there and
    * some call gives it an area; `main`, those of `indirect`, called through closures and tables, and those with no
    * register left for it take none: on the native stack it would keep a tail call from being one. The limit holds
    * without a tail call too, as a `fip fn` is judged without the functions it does not reach (Rule MM18.1.b). So
    * nothing is assumed of the arguments of the functions the `fip fn`s reach, `judged`, whatever their callers pass.
    * Last, the parameters that surely get a cell of a frame at every call ([[Frames.framed]]).
    */
  private def place(
      facts: Map[String, Facts],
      memory: MemoryTable,
      indirect: Set[String],
      exported: Set[String],
      judged: Set[String],
      reuse: Boolean
  ): (Map[String, Map[String, Area]], Map[String, Set[String]], Set[(String, Int)]) =
    val keeps = kept(facts)
    val heap = indirect ++ facts.collect { case (f, fs) if crowded(fs.fn) => f } + "main"

    /** What a call through a closure or a table, or of another package's function, may reach: a closure made there may
      * call what this package exports.
      */
    val unknown = (indirect ++ exported).toList
    val targets = (rhs: Rhs) =>
      rhs match
        case Rhs.Call(g, _, false)                 => List(g)
        case Rhs.Catch(g, _)                       => List(g)
        case _: Rhs.CallClosure | _: Rhs.CallTable => unknown

        case Rhs.Call(g, _, true) if Exports.imported(g) => unknown
        case _                                           => Nil
    val callers = facts.toList.flatMap((f, fs) => fs.ends.flatMap((_, rhs, _) => targets(rhs)).distinct.map(_ -> f))
      .groupMap(_._1)(_._2)

    /** The functions a call of which may lead to a call of `f`.
      * ponytail: a walk for each; the call graph's components once, if large programs make this show up.
      */
    def leadTo(f: String) = closure(Set(f), callers)

    val inResult = returned(facts)
    val lent = (g: String, i: Int) => facts.contains(g) && !keeps((g, i))
    val rebuilding = if reuse then inPlace(facts, keeps, judged) else Map.empty
    val candidates = facts.map { (f, fs) =>
      val framed = memory.framed.getOrElse(f, Set.empty)
      val dest = if heap(f) then Set.empty else inResult(f) -- framed
      lazy val back = leadTo(f)
      val lives = framed.map(_ -> Area.Own) ++ dest.map(_ -> Area.Dest)
      val built =
        for
          (x, area) <- lives.toList
          content <- fs.defs.get(x).flatMap {
            case Rhs.Con(_, as) if as.nonEmpty => fs.origins(fs.content(x))
            case Rhs.Call(_, _, false)         => Some(Set.empty)
            case _                             => None
          }
          group = fs.group(Set(x))
          if area == Area.Dest || !fs.ends.exists((_, rhs, last) =>
            last && targets(rhs).exists(back) && followed(Core.atoms(rhs)).exists(group)
          )
        yield x -> Root(area, content, fs.keeping(group, lent))
      val taken =
        for
          (p, _) <- if heap(f) then Nil else fs.params.toList
          content <- fs.origins(fs.content(p))
        yield p -> Root(Area.Dest, content, fs.keeping(fs.group(Set(p)), lent))
      f -> (built ++ taken).filterNot((_, r) =>
        r.uses.exists { case Use.Out | Use.Rebuilt(_) | Use.Put(_) => true; case _ => false }
      ).toMap
    }

    /** The functions that may pass their destination on. */
    val passing = candidates.collect {
      case (f, rs) if rs.exists((x, r) => r.area == Area.Dest && facts(f).callee(x).isDefined) => f
    }.toSet
    val roots = candidates.map { (f, rs) =>
      lazy val nests =
        val back = leadTo(f)
        facts(f).ends.exists((_, rhs, last) => !last && targets(rhs).exists(back))
      f -> rs.filterNot((x, r) => r.area == Area.Own && facts(f).callee(x).exists(passing) && nests)
    }
    val results = facts.flatMap((f, fs) => fs.results.map(f -> _))

    /** Each parameter's argument at each direct call of its function: the caller, the variable the call binds and the
      * argument's [[Facts.origins]], a hole's those of its cell.
      */
    val passed =
      for
        (f, fs) <- facts.toList
        case (y, Rhs.Call(g, as, false), _) <- fs.ends
        i <- facts.get(g).toList.flatMap(_.params.values)
      yield ((g, i), f, y.name, fs.origins(followed(List(as(i))).toSet))

    /** Whether all of `from`, in `f`, is of `area`: a cell or a call's result there, a static cell (which is all that a
      * function in `returning` without the hidden parameter returns), or an argument that always is of the destination.
      */
    def whole(now: Placed, f: String, from: Set[String], area: Area) =
      from.forall(z =>
        facts(f).params.get(z).fold(
          (now.areas(f).get(z).contains(area) || facts(f).callee(z).exists(!now.takes(_))) &&
            facts(f).callee(z).forall(now.returning)
        )(i => area == Area.Dest && now.arrives((f, i)))
      )
    def settle(start: Placed) = Core.fix(start)(now =>
      import now.*

      def fits(f: String, area: Area)(use: Use): Boolean =
        use match
          case Use.In(z) => whole(now, f, Set(z), area)
          case Use.Arg(g, i, y) if area == Area.Own && !judged(f) && rebuilding.contains((g, i)) =>
            (rebuilding((g, i)) - i).forall(k =>
              facts(f).origins(followed(List(facts(f).calls(y)(k))).toSet).exists(whole(now, f, _, Area.Own))
            )
          case Use.Arg(g, i, y) =>
            areas(f).get(y).contains(area) && areas.get(g).exists(_.contains(facts(g).fn.params(i).name))
          case Use.Result => area == Area.Dest
          case Use.Shown  => true
          case _          => false

      /** The functions that build something in their destination. */
      val builds = Core.fix(Set.empty[String])(bs =>
        areas.collect {
          case (f, in)
              if in.exists((x, area) =>
                area == Area.Dest && facts(f).defs.contains(x) && facts(f).callee(x).forall(bs)
              ) =>
            f
        }.toSet
      )

      /** The functions that some call gives an area. */
      val offered = Core.fix(Set.empty[String])(os =>
        areas.toList.flatMap((f, in) =>
          in.toList.flatMap((x, area) => if area == Area.Own || os(f) then facts(f).callee(x) else None)
        ).toSet
      )
      Placed(
        areas.map((f, in) =>
          f -> in.filter { (x, area) =>
            val root = roots(f)(x)
            (area == Area.Own || takes(f)) && facts(f).callee(x).forall(takes) && whole(now, f, root.content, area) &&
            root.uses.forall(fits(f, area))
          }
        ),
        returning.filter(f => whole(now, f, results(f), Area.Dest)),
        arrives.filter(p => takes(p._1)) -- passed.collect {
          case (p, f, y, from) if areas(f).get(y).exists(area => !from.exists(whole(now, f, _, area))) => p
        },
        builds & offered
      )
    )
    val all = settle(Placed(
      roots.map((f, rs) => f -> rs.view.mapValues(_.area).toMap),
      results.keySet,
      parameters(facts -- judged),
      facts.keySet
    ))

    /** Not in what a `fip fn` reaches, so that no verdict can depend on it. */
    val over = large(facts.values.map(_.fn).toList, all.areas).collect {
      case (f, xs) if xs.sizeIs > 1 && !judged(f) =>
        f -> pile(facts(f).fn, owned(all.areas(f)), xs, limited = true).over
    }
    val end = settle(all.copy(areas = all.areas.map((f, in) => f -> (in -- over.getOrElse(f, Nil)))))
    val placed = end.areas.map((f, in) => f -> in.filter((x, _) => facts(f).defs.contains(x)))
    val frame = facts.map((f, fs) =>
      f -> fs.group(owned(placed(f))).filter(v => fs.origins(Set(v)).exists(whole(end, f, _, Area.Own)))
    )

    /** Each argument of a direct call, a `handle`'s included: the parameter, the caller and the [[Facts.origins]]. */
    val passedOn =
      for
        (f, fs) <- facts.toList
        (_, g, as) <- Regions.calls(fs.fn.body)
        i <- facts.get(g).toList.flatMap(h => h.params.values.filter(h.fn.params(_).ctype.refs))
      yield ((g, i), f, fs.origins(followed(List(as(i))).toSet))
    val open = indirect ++ exported ++ judged + "main"

    /** What a frame cell reaches is on a frame too (Rule MM4.2), so a part of a parameter is where the parameter is. */
    val framed = Core.fix(passedOn.map(_._1).toSet.filterNot(p => open(p._1)))(now =>
      now -- passedOn.collect {
        case (p, f, from)
            if !from.exists(_.forall(z =>
              facts(f).params.get(z).fold(whole(end, f, Set(z), Area.Own))(i => now((f, i)))
            )) => p
      }
    )
    (placed, frame, framed)

  /** The variables of `in` with the function's own area. */
  private def owned(in: Map[String, Area]): Set[String] = in.collect { case (x, Area.Own) => x }.toSet

  /** The parameters that may take a bare cell: those whose every holder (the parameter, its aliases,
    * the parts read from it) holds nothing else and is only read, `match`ed or passed to a parameter
    * that takes a bare cell too; the greatest such set. A function in `excluded` takes
    * none: one called through a closure, a table or a `handle`, `main`.
    */
  private def bareParameters(facts: Map[String, Facts], excluded: Set[String]): Set[(String, Int)] =
    val all = facts.values.toList.filterNot(fs => excluded(fs.fn.name)).flatMap(fs =>
      fs.fn.params.indices.map(fs.fn.name -> _)
    )
    Core.fix(all.toSet)(takes =>
      takes.filter { (f, i) =>
        val fs = facts(f)
        val group = fs.group(Set(fs.fn.params(i).name))
        fs.only(group, group) && fs.harmless(group, (g, j) => takes((g, j)))(_ => false)
      }
    )

  /** Of the cells and results in each function's own area (`own`), those that are bare cells to it; the greatest such
    * sets. A constructor's holds only bare cells in its reference fields; a call's surely is there (`frame`) and holds no
    * reference. Their holders hold only bare cells and are only read, `match`ed, stored into a bare cell or passed to a
    * parameter in `bareParams`.
    */
  private def bareCells(
      facts: Map[String, Facts],
      own: Map[String, Set[String]],
      frame: Map[String, Set[String]],
      bareParams: Set[(String, Int)]
  ): Map[String, Set[String]] =
    /** The functions whose result holds no reference. */
    val flat = Core.fix(facts.keySet)(fns =>
      fns.filter { f =>
        val fs = facts(f)
        fs.results.exists(_.forall(z =>
          fs.callee(z).fold(fs.defs.get(z).exists(!Core.atoms(_).exists(_.tpe.counted)))(fns)
        ))
      }
    )
    Core.fix(own.map((f, xs) =>
      f -> xs.filter(x => facts(f).callee(x).forall(g => flat(g) && !Forks.lane(g) && frame(f)(x)))
    )) {
      _.map { (f, rs) =>
        val (fs, held) = (facts(f), facts(f).group(rs))
        f -> rs.filter { r =>
          val group = fs.group(Set(r))
          (fs.callee(r).isDefined || vars(Core.atoms(fs.defs(r))).forall(held)) && fs.only(group, held) &&
          fs.harmless(group, (g, i) => bareParams((g, i))) {
            case Use.In(x) => rs(x)
            case _         => false
          }
        }
      }
    }

  /** `e` with each call that passes bare cells, those of `bare`, going to the `#bare` clone for them. */
  private def rename(e: Expr, bare: Set[String]): Expr =
    Core.mapLets(e)((_, rhs) =>
      rhs match
        case Rhs.Call(g, as, false) => Rhs.Call(bareName(g, bareArgs(as, bare)), as, false)
        case _                      => rhs
    )

  private def bareArgs(as: List[Atom], bare: Set[String]): List[Int] =
    as.zipWithIndex.collect { case (a, i) if vars(List(a)).exists(bare) => i }

  private def bareName(g: String, at: List[Int]): String = if at.isEmpty then g else s"$g#bare${at.mkString(",")}"

  /** The `#bare` clones that the calls of the functions and of the clones themselves need: by name, the function each
    * is a clone of and its variables that hold bare cells, those of the function's own bare cells and of the parameters
    * passed bare.
    */
  private def bareClones(
      facts: Map[String, Facts],
      bare: Map[String, Set[String]]
  ): Map[String, (String, Set[String])] =
    Core.fix(Map.empty[String, (String, Set[String])]) { done =>
      (for
        (f, vs) <- bare.toList ++ done.values
        case (_, Rhs.Call(g, as, false)) <- Core.lets(facts(f).fn.body)
        at = bareArgs(as, vs) if at.nonEmpty
      yield bareName(g, at) -> (g, bare(g) ++ facts(g).group(at.map(facts(g).fn.params(_).name).toSet))).toMap
    }
