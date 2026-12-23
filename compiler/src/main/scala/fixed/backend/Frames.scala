package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** Frame placement (`spec/memory_management.md` §5.3, Rule MM7.1): which cells the code generator bumps on a frame
  * area instead of the heap, and which area each call builds its result in, after [[Consume]], before [[Aborts]] and
  * [[Rc]].
  *
  * Each constructor and each direct call may have an [[Area]]; [[place]] alone decides it. `Own` is the function's own
  * area, reset when it returns, jumps back to its start or no longer uses it ([[Frames.closing]]); `Dest` is the area
  * its caller gives in the hidden last parameter (`takes`), or the heap where that is null. A cell without an area is
  * on the heap. A call without one passes null, as a `handle` does; one through a closure or a table passes nothing,
  * and builds on the heap.
  *
  * A value has `Own` only where [[Memory]] says that it lives no longer (`framed`), and `Dest` only where it surely is
  * in the result; its uses must show that only cells of the same area point to it (Rule MM4.1) and no code reuses it. Of
  * the value and of every variable that holds it or a part of it, each use is a field read, a `match`, a field of a
  * cell in the same area, an argument of a direct call whose parameter is not kept ([[kept]]) or, for `Dest`, the
  * result.
  *   - A cell with an area holds only static cells and cells of that area, so a reset owes no `drop` (Rule MM4.2
  *     without a drop list). The result of a call is one of these only where every value the callee returns is.
  *   - A value in `Dest` is in the result on every path that returns ([[surely]]), so a call leaves nothing else in
  *     its caller's area, however many steps a loop took.
  *   - An argument of a tail call that may lead back to the function has no area: the frame would have to outlive the
  *     call, and a recursion that runs in constant stack would not any more.
  *   - Nor has the result of a call whose callee may pass its area on, so of a size that no function's text bounds, in a
  *     function that another call, not in tail position, may lead back to: every level would hold its own until the
  *     last returns.
  *
  * [[Rc]] skips a variable that surely holds a cell of the function's own area or a static one (`frame`); every other
  * is counted, and the count word of a frame cell, its sentinel, makes `dup` and `drop` nothing (Rule MM7.3).
  *
  * '''Bare cells.''' A constructor's cell in `Own` is allocated without its count word, as Rule MM3.1 has it, when
  * nothing can count it: every variable that may hold it, or a part of it, holds only bare cells, and is only read,
  * `match`ed, stored into another bare cell of the activation, or passed to a parameter that takes a bare cell
  * ([[bareParameters]]); a call that does so goes to a clone `g#bare<indices>` compiled for it, whose reference
  * counting skips every holder of those parameters, slots of parameter type included. A cell with a reference field is
  * bare only if what it holds is, so a static cell (a full header) never meets a bare one in a variable. A cell in
  * `Dest` keeps the count word, as it may be on the heap; the result of a call that surely is on the caller's frame and
  * holds no reference ([[flat]]) is a bare cell to the caller, from behind that word on.
  *
  * @param fns the functions, with the clones and the calls that use them
  * @param areas per function, the constructors and the calls with an area; a call only where its callee takes one
  * @param frame per function, the variables that surely hold a cell of its own area or a static one
  * @param clones each `#bare` clone and the function it is a clone of
  * @param bare per function, the variables that hold bare cells, laid out without the count word
  */
final case class Frames(
    fns: List[Fn],
    areas: Map[String, Map[String, Frames.Area]],
    frame: Map[String, Set[String]],
    clones: Map[String, String],
    bare: Map[String, Set[String]]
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

  /** Whether `f`, reference-counted, can reset its own area before an expression that ends its body, if it uses the
    * area: from there on no cell of it is made or used. The check of counted code (`formal/`) does not see the reset:
    * a cell read after it is found only by a checked build.
    *
    * ponytail: walks the rest of the body at each `let` until the area is closed; one walk from the end if large
    * functions make this show up.
    */
  def closing(f: Fn): Option[Expr => Boolean] =
    Option.when(scoped(f.name)) {
      val held = Frames.Facts(f).group(Frames.owned(areas(f.name)))
      e => !e.freeVars.exists(v => held(v.name)) && !Core.lets(e).exists((x, _) => held(x.name))
    }

object Frames:

  enum Area:
    case Own, Dest

  /** How a use treats the value of a variable: `Into(x)`, variable `x` holds it or a part of it
    * (an alias, a counted field read, a branch's result); `In(x)`, a field of the new cell `x`;
    * `Arg`, argument `i` of a direct call of `f`, `last` in tail position; `Read`, a `match` or a read of a field that
    * is not a reference; `Shown`, printed by the runtime, which may count on the word before the cell; `Result`, the
    * function's result; `Out`, anything else.
    */
  private enum Use:
    case Into(x: String)
    case In(x: String)
    case Arg(f: String, i: Int, last: Boolean)
    case Read, Shown, Result, Out

  /** A function's uses, the variables each variable flows into, and its `let`s. */
  final private case class Facts(fn: Fn):
    val uses: List[(String, Use)] = Frames.uses(fn.body, None, last = true)
    val defs: Map[String, Rhs] = Core.lets(fn.body).map((x, r) => x.name -> r).toMap

    /** The right-hand sides, each with whether its value is the function's result. */
    val ends: List[(Rhs, Boolean)] = Frames.ends(fn.body, last = true)
    private val byVar: Map[String, List[Use]] = uses.groupMap(_._1)(_._2)
    private val flows = uses.collect { case (v, Use.Into(x)) => (v, x) }
    private val into: Map[String, List[String]] = flows.groupMap(_._1)(_._2)
    private val sources: Map[String, List[String]] = flows.groupMap(_._2)(_._1)

    /** `roots` and every variable that holds one of them or a part of one. */
    def group(roots: Set[String]): Set[String] = closure(roots, into)

    /** Whether every variable of `group` holds only what `held` holds. */
    def only(group: Set[String], held: Set[String]): Boolean =
      group.forall(z => sources.getOrElse(z, Nil).forall(held))

    /** Whether every use of `group` keeps nothing: it is held by another variable (which is in the
      * group), read, `match`ed or lent to a call whose parameter `lent` says is not kept, or `more`
      * accepts it.
      */
    def harmless(group: Set[String], lent: (String, Int) => Boolean)(more: Use => Boolean): Boolean =
      group.forall(byVar.getOrElse(_, Nil).forall {
        case Use.Into(_) | Use.Read => true
        case Use.Arg(g, i, _)       => lent(g, i)
        case other                  => more(other)
      })

    /** The constructors and the calls that the values of `vs` come from or are read out of, but static cells; none where
      * one may come from anything else.
      */
    def origins(vs: Set[String]): Option[Set[String]] =
      closure(vs, sources).foldLeft(Option(Set.empty[String])) { (acc, z) =>
        acc.flatMap(found =>
          defs.get(z).collect {
            case Rhs.Con(_, Nil) | Rhs.Closure(_, Nil, _)                                       => found
            case _: Rhs.Con | Rhs.Call(_, _, false)                                             => found + z
            case Rhs.Field(o, _) if Core.countedVar(o).isDefined                                => found
            case _: Rhs.Move | _: Rhs.If | _: Rhs.Switch | Rhs.Call(Accessors.openGet, _, true) => found
          }
        )
      }

    /** The [[origins]] of the function's result. */
    def results: Option[Set[String]] = origins(uses.collect { case (v, Use.Result) => v }.toSet)

    /** The function `x` is the result of a direct call of. */
    def callee(x: String): Option[String] = defs(x) match
      case Rhs.Call(g, _, false) => Some(g)
      case _                     => None

  /** Every cell on the heap (`--no-frames`). */
  def none(fns: List[Fn]): Frames = Frames(fns, Map.empty, Map.empty, Map.empty, Map.empty)

  def apply(fns: List[Fn], memory: MemoryTable, exported: Set[String] = Set.empty): Frames =
    val facts = fns.map(f => f.name -> Facts(f)).toMap
    val indirect = Core.indirectEntries(fns)
    val (areas, frame) = place(facts, memory, indirect, exported)
    val own = areas.map((f, in) => f -> owned(in))
    val caught = fns.flatMap(f => Core.lets(f.body).collect { case (_, Rhs.Catch(g, _)) => g }).toSet
    val bareParams = bareParameters(facts, caught ++ indirect + "main")
    val bareRoots = bareCells(facts, own, frame, bareParams)
    val bare = facts.map((f, fs) => f -> fs.group(bareRoots(f)))
    val bareOf = bareClones(facts, bare)
    val made = bareOf.map { case (c, (g, vs)) => facts(g).fn.copy(name = c, body = rename(facts(g).fn.body, vs)) }
    Frames(
      fns.map(f => f.copy(body = rename(f.body, bare(f.name)))) ++ made,
      areas ++ bareOf.map { case (c, (g, _)) => c -> areas(g) },
      frame ++ bareOf.map { case (c, (g, vs)) => c -> (frame(g) ++ vs) },
      bareOf.map { case (c, (g, _)) => c -> g },
      bare ++ bareOf.map { case (c, (_, vs)) => c -> vs }
    )

  /** `roots` and every variable `edges` reaches from them. */
  private def closure(roots: Set[String], edges: Map[String, List[String]]): Set[String] =
    @annotation.tailrec
    def go(todo: List[String], seen: Set[String]): Set[String] =
      todo match
        case Nil       => seen
        case x :: rest =>
          val next = edges.getOrElse(x, Nil).distinct.filterNot(seen)
          go(next ++ rest, seen ++ next)
    go(roots.toList, roots)

  private def vars(as: List[Atom]): List[String] = as.flatMap(Core.countedVar).map(_.name)

  /** The uses in `e` of counted variables; `into` is the variable a `Ret` flows into, if a branch's; `last` says
    * whether `e`'s result is the function's.
    */
  private def uses(e: Expr, into: Option[String], last: Boolean): List[(String, Use)] =
    e match
      case Ret(a)            => vars(List(a)).map(_ -> into.fold(Use.Result)(Use.Into(_)))
      case Expr.Dup(_, b)    => uses(b, into, last)
      case Expr.Drop(_, b)   => uses(b, into, last)
      case Let(x, rhs, body) =>
        val ends = last && body == Ret(x)
        def all(as: List[Atom], u: Use) = vars(as).map(_ -> u)
        def args(f: String, as: List[Atom]) =
          as.zipWithIndex.flatMap((a, i) => vars(List(a)).map(_ -> Use.Arg(f, i, ends)))
        def branch(b: Expr) = uses(b, Some(x.name), ends)
        lazy val read = if x.ctype.counted then Use.Into(x.name) else Use.Read
        val here = rhs match
          case Rhs.Move(a)                                             => all(List(a), Use.Into(x.name))
          case Rhs.Field(o, _)                                         => all(List(o), read)
          case Rhs.Call(Accessors.openGet, o :: _, true)               => all(List(o), read)
          case Rhs.Call(f, as, true) if DiagnosticRuntime.isRuntime(f) => all(as, Use.Shown)
          case Rhs.Call(f, as, true) if RuntimeCalls.borrows(f)        => all(as, Use.Read)
          case Rhs.Switch(s, cases)   => all(List(s), Use.Read) ++ cases.flatMap(c => branch(c._2))
          case Rhs.If(_, t, f)        => branch(t) ++ branch(f)
          case Rhs.Con(_, fs)         => all(fs, Use.In(x.name))
          case Rhs.Call(f, as, false) => args(f, as)
          case Rhs.Catch(f, as)       => args(f, as)
          case other                  => all(Core.atoms(other), Use.Out)
        here ++ uses(body, into, last)

  /** The right-hand sides of `e`, each with whether its value is the function's result; `last`, whether that of `e` is. */
  private def ends(e: Expr, last: Boolean): List[(Rhs, Boolean)] =
    e match
      case Ret(_)          => Nil
      case Expr.Dup(_, b)  => ends(b, last)
      case Expr.Drop(_, b) => ends(b, last)
      case Let(x, rhs, b)  =>
        val here = last && b == Ret(x)
        (rhs, here) :: Core.branches(rhs).flatMap(ends(_, here)) ++ ends(b, last)

  /** The variables of `e` whose value is in its result, itself or in a field of a cell there, on every path that
    * returns from where they are bound; `all`, every variable, where no path returns (a panic, or the unit that stands
    * for the value of dead code after an abort; a function that returns a unit has no cell in its result to place).
    */
  private def surely(e: Expr, all: Set[String]): Set[String] =
    e match
      case Ret(Atom.UnitC)                              => all
      case Ret(a)                                       => vars(List(a)).toSet
      case Expr.Dup(_, b)                               => surely(b, all)
      case Expr.Drop(_, b)                              => surely(b, all)
      case Let(_, _: Rhs.Panic | Rhs.Switch(_, Nil), _) => all
      case Let(x, rhs, body)                            =>
        val rest = surely(body, all)
        if !rest(x.name) then rest
        else
          rest ++
            (rhs match
              case _: Rhs.Move | _: Rhs.Con => vars(Core.atoms(rhs))
              case _                        =>
                val branches = Core.branches(rhs).map(b => (surely(b, all), Core.lets(b).map(_._1.name)))
                branches.map(_._1).reduceOption(_ & _).getOrElse(Set.empty) ++
                  branches.flatMap((s, bound) => bound.filter(s)))

  /** The parameters a function may keep beyond a call: those that reach anything but a read, a
    * `match` or another call's parameter that is not kept. The least such set, grown from none over
    * the call graph, so a parameter only passed round a recursion is not kept.
    */
  private def kept(facts: Map[String, Facts]): Set[(String, Int)] =
    Core.fix(Set.empty[(String, Int)]) { keeps =>
      keeps ++ facts.values.flatMap { fs =>
        fs.fn.params.zipWithIndex.collect {
          case (p, i)
              if p.ctype.counted && !keeps((fs.fn.name, i)) &&
                !fs.harmless(fs.group(Set(p.name)), (g, j) => facts.contains(g) && !keeps((g, j)))(_ == Use.Shown) =>
            (fs.fn.name, i)
        }
      }
    }

  /** A constructor or a call that may have an area: what its fields come from ([[Facts.origins]]), and the cells that
    * hold it or a part of it.
    */
  final private case class Root(area: Area, content: Set[String], cells: List[String])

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
    * without a tail call too, as a `fip fn` is judged without the functions it does not reach (Rule MM18.1.b).
    */
  private def place(
      facts: Map[String, Facts],
      memory: MemoryTable,
      indirect: Set[String],
      exported: Set[String]
  ): (Map[String, Map[String, Area]], Map[String, Set[String]]) =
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

        case Rhs.Call(g, _, true) if g.contains("::") => unknown
        case _                                        => Nil
    val callers = facts.toList.flatMap((f, fs) => fs.ends.flatMap((rhs, _) => targets(rhs)).distinct.map(_ -> f))
      .groupMap(_._1)(_._2)

    /** The functions a call of which may lead to a call of `f`.
      * ponytail: a walk for each; the call graph's components once, if large programs make this show up.
      */
    def leadTo(f: String) = closure(Set(f), callers)

    val candidates = facts.map { (f, fs) =>
      val framed = memory.framed.getOrElse(f, Set.empty)
      val counted = Core.lets(fs.fn.body).collect { case (x, _) if x.ctype.counted => x.name }.toSet
      val returned = if heap(f) then Set.empty else surely(fs.fn.body, counted) -- framed
      lazy val back = leadTo(f)
      val lives = (framed.map(_ -> Area.Own) ++ returned.map(_ -> Area.Dest)).toMap
      f ->
        (for
          (x, area) <- lives
          content <- fs.defs.get(x).flatMap {
            case Rhs.Con(_, as) if as.nonEmpty => fs.origins(vars(as).toSet)
            case Rhs.Call(_, _, false)         => Some(Set.empty)
            case _                             => None
          }
          group = fs.group(Set(x))
          if fs.harmless(group, (g, i) => facts.contains(g) && !keeps((g, i))) {
            case Use.In(_) | Use.Shown => true
            case Use.Result            => area == Area.Dest
            case _                     => false
          }
          if !fs.uses.exists {
            case (v, Use.Arg(g, _, true)) => group(v) && back(g)
            case _                        => false
          }
        yield x -> Root(area, content, fs.uses.collect { case (v, Use.In(z)) if group(v) => z }))
    }

    /** The functions that may pass their destination on. */
    val passing = candidates.collect {
      case (f, rs) if rs.exists((x, r) => r.area == Area.Dest && facts(f).callee(x).isDefined) => f
    }.toSet
    val roots = candidates.map { (f, rs) =>
      lazy val nests =
        val back = leadTo(f)
        facts(f).ends.exists((rhs, last) => !last && targets(rhs).exists(back))
      f -> rs.filterNot((x, r) => r.area == Area.Own && facts(f).callee(x).exists(passing) && nests)
    }
    val results = facts.flatMap((f, fs) => fs.results.map(f -> _))

    /** Whether all of `from`, in `f`, is of `area`; `returning`, the functions whose every result is a static cell or
      * one of their destination.
      */
    def whole(f: String, from: Set[String], area: Area, in: Map[String, Area], returning: Set[String]) =
      from.forall(z => in.get(z).contains(area) && facts(f).callee(z).forall(returning))
    val (areas, returning) =
      Core.fix((roots.map((f, rs) => f -> rs.view.mapValues(_.area).toMap), results.keySet)) { (areas, returning) =>
        val next = areas.map { (f, in) =>
          f -> in.filter { (x, area) =>
            val root = roots(f)(x)
            whole(f, root.content, area, in, returning) && root.cells.forall(in.get(_).contains(area))
          }
        }
        (next, returning.filter(f => whole(f, results(f), Area.Dest, areas(f), returning)))
      }

    val builds = Core.fix(Set.empty[String])(bs =>
      areas.collect {
        case (f, in) if in.exists((x, area) => area == Area.Dest && facts(f).callee(x).forall(bs)) => f
      }.toSet
    )
    val offered = Core.fix(Set.empty[String])(os =>
      areas.toList.flatMap((f, in) =>
        in.toList.flatMap((x, area) => if area == Area.Own || os(f) then facts(f).callee(x) else None)
      ).toSet
    )
    val takes = builds & offered
    val placed = areas.map((f, in) =>
      f -> in.filter((x, area) => (area == Area.Own || takes(f)) && facts(f).callee(x).forall(takes))
    )

    /** By `areas`: a call that lost its area as its callee takes none returns static cells only. */
    val frame = facts.map((f, fs) =>
      f -> fs.group(owned(placed(f))).filter(v =>
        fs.origins(Set(v)).exists(whole(f, _, Area.Own, areas(f), returning))
      )
    )
    (placed, frame)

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
        fs.results.exists(_.forall(z => fs.callee(z).fold(!Core.atoms(fs.defs(z)).exists(_.tpe.counted))(fns)))
      }
    )
    Core.fix(own.map((f, xs) => f -> xs.filter(x => facts(f).callee(x).forall(g => flat(g) && frame(f)(x))))) {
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
