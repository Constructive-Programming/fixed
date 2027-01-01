package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** Reference-count insertion (`spec/memory_management.md` §10). A function owns its counted
  * parameters (references and slots, [[CType.counted]]), except the borrowed ones (`read` demand,
  * Rule PR8.2, or a source its callers keep, Rule PR8.2.a), and every counted `Let` result; a slot's
  * `Dup` and `Drop` go through its witness.
  * A consuming use of a variable that is still live afterwards is preceded by a `Dup`, and so is
  * any consuming use of a borrowed parameter, which this function does not own; an owned variable
  * that is dead is dropped at the earliest point. A `Field` read (and those that read like one, [[Accessors.Read]]:
  * of an open instance, of an array's element) and an argument passed to a borrowed parameter
  * borrow: the variable is dropped only after the use, and a counted `Field` result is dup'ed to own it, unless its object is borrowed: then the field is borrowed too
  * ([[Results.lentParts]]). So is the result of a function that lends it ([[Results]]). A `Hole` borrows its cell as a `Field` read does, and a `Fill` consumes its
  * value. A `Reuse` does not use its cell: the cell dies at its last other use, and its
  * drop there becomes the reuse token. A `Reuse` of a cell that does not end before it, as one live
  * after the branch that holds the `Reuse`, is an error of the pass that made it ([[Demands]] picks none).
  *
  * ponytail: free variables are recomputed per node (quadratic in function size); cache them per
  * node if large functions make this show up.
  *
  * @param borrowed the indices of each function's borrowed parameters
  * @param lends the functions that lend their result, and whose part it is ([[Results]])
  * @param frame the variables that surely hold cells of the function's own frame or static ones ([[Frames]]), parameters
  *   of a `#bare` clone included: never counted (Rule PR3.2)
  * @param borrowing the constructors whose cells borrow their fields ([[Loans]]): they read them, as a borrowed argument
  */
object Rc:

  /** The ends of a cell whose fields the code took over: the cell, a mask of the slots of those ([[places]]). */
  val moving: Set[String] = Set("fx_drop_moved", "fx_reuse_moved", "fx_reuse_excl_moved")

  /** What follows the cell in a call of [[moving]]: the mask of the slots known here, then for each field that lies past
    * others of unknown size its slot, counting one for each of those, and their witnesses.
    */
  def places(moved: List[Atom]): (BigInt, List[(Int, List[Atom])]) =
    def go(as: List[Atom]): List[(Int, List[Atom])] =
      as match
        case Atom.IntC(slot, _) :: rest =>
          val (ws, more) = rest.span(_.tpe == CType.Witness)
          (slot.toInt, ws) :: go(more)
        case _ => Nil
    go(moved) match
      case (still, _) :: placed => (BigInt(still) & 0xffffffffL, placed)
      case Nil                  => (BigInt(0), Nil)

  /** `fn` reference-counted. With `built`, as the code generator receives it: the drops of a `handle` subject's result
    * where the subject aborted are left out ([[caught]]); without, as [[Specialise]] weighs a baseline version.
    */
  def apply(
      fn: Fn,
      borrowed: String => Set[Int] = _ => Set.empty,
      frame: Set[String] = Set.empty,
      built: Boolean = true,
      lends: Results.Lends = Results.none,
      borrowing: Set[String] = Set.empty
  ): Fn =
    val lent = fn.params.zipWithIndex.collect { case (p, i) if p.ctype.counted && borrowed(fn.name)(i) => p }.toSet
    val owned = fn.params.filter(p => p.ctype.counted && !frame(p.name) && !captureless(fn, p)).toSet -- lent
    val parts = Results.held(fn.body, Results.lentParts(fn.body, lent, lends), lends)
    val uncounted = frame ++ statics(fn.body)
    val walked =
      Walk(borrowed, lends, parts, uncounted, borrowing, places(fn.body), Iterator.from(1)).go(
        fn.body,
        owned,
        lending = lends(fn.name).nonEmpty
      )
    val counted = if built then caught(walked) else walked
    val taken = tokens(counted, Iterator.from(1))
    Results.reused(taken).filterNot(token).foreach(c =>
      sys.error(s"internal: `${fn.name}` reuses the cell of `${c.name}`, which does not end before it")
    )
    fn.copy(body = appended(moved(taken, Set.empty, Map.empty)))

  /** `e` with each concatenation right after which its first text ends as one that takes that text over
    * ([[RuntimeCalls.append]]). One whose first text is borrowed stays: a lane may read a text made outside it, and
    * counts nothing of it.
    */
  private def appended(e: Expr): Expr =
    e match
      case Let(s, Rhs.Call("fx_str_concat", as @ List(a: Var, b), true), rest)
          if a != b && undropped(rest, a) != rest =>
        Let(s, Rhs.Call(RuntimeCalls.append, as, runtime = true), appended(undropped(rest, a)))
      case Let(x, rhs, b) => Let(x, rhs.mapBranches(appended), appended(b))
      case Dup(x, b)      => Dup(x, appended(b))
      case Drop(x, b)     => Drop(x, appended(b))
      case Ret(_)         => e

  /** Whether `e` has a yield-primitive call or a split around one, so its subject result may be a zero placeholder. */
  private def hasYieldOps(e: Expr): Boolean =
    e match
      case Let(_, rhs, b) =>
        val inRhs = rhs match
          case Rhs.Call(f, _, true) => f.startsWith("fx_yield") || f.startsWith(Yields.resume)
          case Rhs.Catch(f, _)      => f.startsWith(Yields.resume)
          case _                    => Core.branches(rhs).exists(hasYieldOps)
        inRhs || hasYieldOps(b)
      case Dup(_, b)  => hasYieldOps(b)
      case Drop(_, b) => hasYieldOps(b)
      case Ret(_)     => false

  /** `e` without the drop of a `handle` subject's result where its dispatch ([[Handlers.handle]]) found the subject
    * aborted: a clause that caught the abort, or the way out of one it did not catch. The result there is the zero an
    * aborted call returns ([[Aborts]]), null for a reference, so its drop does nothing and counts nothing.
    */
  private def caught(e: Expr): Expr =
    val wide = hasYieldOps(e)
    caught(e, wide)

  private def caught(e: Expr, wide: Boolean): Expr =
    e match
      case Let(v, rhs: Rhs.Catch, body) => Let(v, rhs, dispatch(caught(body, wide), v, wide))
      case Let(x, rhs, body)            => Let(x, rhs.mapBranches(caught(_, wide)), caught(body, wide))
      case Dup(x, b)                    => Dup(x, caught(b, wide))
      case Drop(x, b)                   => Drop(x, caught(b, wide))
      case Ret(_)                       => e

  /** The dispatch after subject result `v` with its drops where the subject aborted taken out: the spine of tests of
    * `fx_abort_catch` and the final `fx_aborting`, under the branch that `handle` wraps it in, whose other side never
    * runs. On a yield path `v` is dropped (a null reference is dropped safely), so all branches agree on its ownership.
    */
  private def dispatch(e: Expr, v: Var, wide: Boolean): Expr =
    e match
      case Let(x, Rhs.If(Atom.BoolC(true), d, o), b) =>
        Let(x, Rhs.If(Atom.BoolC(true), dispatch(d, v, wide), undropped(o, v)), b)
      case Let(flag, test @ Rhs.Call(f, _, true), Let(out, Rhs.If(c, yes, no), b))
          if c == flag &&
            (f == "fx_abort_catch" || f == Aborts.test ||
              (wide && (f == "fx_yield_catch" || f == "fx_yielding"))) =>
        val aborts = f == "fx_abort_catch" || f == Aborts.test
        Let(flag, test, Let(out, Rhs.If(c, if aborts then undropped(yes, v) else yes, dispatch(no, v, wide)), b))
      case Let(x, rhs @ Rhs.Call("fx_ev_leave" | "fx_ev_back" | "fx_abort_caught_end", _, true), b) if wide =>
        Let(x, rhs, dispatch(b, v, wide))
      case Let(x, rhs @ Rhs.Field(o: Atom.Var, _, _), b) if o == v && wide =>
        Let(x, rhs, dispatch(b, v, wide))
      case Dup(x, b)  => Dup(x, dispatch(b, v, wide))
      case Drop(x, b) => Drop(x, dispatch(b, v, wide))
      case _          => e

  /** `e` without the drop of `v` among the count operations it starts with. */
  private[backend] def undropped(e: Expr, v: Var): Expr =
    e match
      case Drop(`v`, b)        => b
      case Drop(x, b)          => Drop(x, undropped(b, v))
      case Dup(x, b) if x != v => Dup(x, undropped(b, v))
      case _                   => e

  /** The variables bound to a static object, a nullary variant, a closure with no captures or a constant's cell
    * (Rule PR3.2.a), and to what is read out of a constant: no count operation, as their count never changes. A
    * reference, not a slot, whose `dup` and `drop` go through the witness, and not a cell some `Reuse` names.
    */
  private[backend] def statics(e: Expr): Set[String] =
    val cells = Results.reused(e).map(_.name)
    val lets = Core.lets(e).filter((x, _) => x.ctype == CType.Boxed && !cells(x.name))
    val constants = lets.foldLeft(Set.empty[String]) {
      case (known, (x, _: Rhs.Static))                            => known + x.name
      case (known, (x, Rhs.Field(o: Var, _, _))) if known(o.name) => known + x.name
      case (known, _)                                             => known
    }
    constants ++ lets.collect { case (x, Rhs.Con(_, Nil) | Rhs.Closure(_, Nil, _) | Rhs.Call(Variants.mark, _, true)) =>
      x.name
    }

  /** Whether `v` is a reuse token [[tokens]] made: the memory of a cell whose children are gone. */
  private[backend] def token(v: Var): Boolean = v.name.contains(".tok")

  /** Whether `p` is the closure of code `fn` without captures: always static (Rule PR3.2.a). Its code never reads it,
    * which says so only while `Lower.closure` loads every capture from the closure and no pass removes a load. */
  private def captureless(fn: Fn, p: Var): Boolean =
    fn.name.startsWith("lambda.") && fn.params.headOption.contains(p) && p.name.startsWith("env.") &&
      !Core.operands(fn.body).contains(p)

  /** For each variable of `e` read out of another, or another name of it: where its value lives, a root variable and the
    * slots below it.
    */
  private def places(e: Expr): Map[Var, (Var, List[Int])] =
    Core.lets(e).foldLeft(Map.empty[Var, (Var, List[Int])]) {
      case (acc, (x, Accessors.Read(o: Var, slot))) =>
        val (root, slots) = acc.getOrElse(o, (o, Nil))
        acc.updated(x, (root, slots :+ slot))
      case (acc, (x, Rhs.Move(o: Var))) => acc.updated(x, acc.getOrElse(o, (o, Nil)))
      case (acc, _)                     => acc
    }

  /** Drop-guided reuse (Rule MM11.5): where a cell that a later `Reuse` names is dropped, take a
    * token from it instead (`fx_reuse_excl` if every such `Reuse` is unconditional, else Koka's
    * `fx_reuse`), and let the `Reuse` consume the token. From the slot of an open instance
    * ([[Accessors]]) the token is taken only where its witness says it holds a cell
    * (`fx_reuse_open`, `fx_reuse_excl_open`); else it is null, and the constructor allocates. Taking the token releases the cell's
    * children, so a field moved on to an exclusive call is exclusive there. A path on which no
    * `Reuse` consumes the token drops it ([[release]]).
    */
  private def tokens(e: Expr, ids: Iterator[Int]): Expr =
    e match
      case Drop(v, rest) =>
        reuses(rest, v) match
          case Nil   => Drop(v, tokens(rest, ids))
          case flags =>
            val tok: Var = Var(s"${v.name}.tok${ids.next()}", CType.Boxed)
            val take = if flags.forall(identity) then "fx_reuse_excl" else "fx_reuse"
            val taken = Core.witnessOf(v).fold(Rhs.Call(take, List(v), runtime = true))(w =>
              Rhs.Call(s"${take}_open", List(v, w), runtime = true)
            )
            Let(tok, taken, tokens(release(rename(rest, v, tok), tok), ids))
      case Dup(v, rest)      => Dup(v, tokens(rest, ids))
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(tokens(_, ids)), tokens(tested(body, x), ids))
      case Ret(_)            => e

  /** `e`, which follows the binding of `x`, with the drop of `x` that gives a token moved past the tests for an abort
    * ([[Aborts]]) and a yield ([[Yields]]) before which it stands: such a call returned a zero, no cell to take a token
    * from.
    */
  private def tested(e: Expr, x: Var): Expr =
    def past(e: Expr): Expr =
      e match
        case Drop(y, b) => Drop(y, past(b))
        case Let(flag, test @ Rhs.Call(Aborts.test | "fx_yielding", _, true), Let(out, Rhs.If(c, yes, no), r))
            if c == flag && reuses(r, x).isEmpty =>
          Let(flag, test, Let(out, Rhs.If(c, Drop(x, yes), past(no)), r))
        case _ => Drop(x, e)
    e match
      case Drop(`x`, b) if reuses(b, x).nonEmpty => past(b)
      case Drop(y, b)                            => Drop(y, tested(b, x))
      case _                                     => e

  /** Fields moved out of a cell taken apart (Rule PR6.1.a): a field read `f` of cell `x` whose `dup`
    * is followed by `x`'s end (its `drop`, or the reuse token taken from it) before any use of `f`
    * loses that `dup`, and the end names `f`'s slot in a mask: `fx_drop_moved`,
    * `fx_reuse_excl_moved` or `fx_reuse_moved`. Where `x` is uniquely held at run time (its count
    * 1, which `fx_reuse_excl`'s exclusivity guarantees), the masked children pass to the fields
    * and the others are released with the cell; where it is shared, each masked child is duplicated
    * and the cell released, as before (nothing to do for a static or a frame cell). A `drop` of a cell a `Switch`
    * took apart (`apart`) is `fx_drop_moved` with what it moved, possibly nothing, so that the cell
    * is freed, not counted. References only: a slot's `dup` goes through its witness. A field that lies past others of
    * unknown size has its bit at run time only: its slot and their witnesses follow the mask ([[Rc.places]]).
    */
  private def moved(e: Expr, apart: Set[Var], read: Map[Var, Map[Int, List[Atom]]]): Expr =
    def ended(x: Var, end: Var, take: String, rest: Expr) =
      val (still, placed) = read.getOrElse(x, Map.empty).toList.sortBy(_._1).partition(_._2.isEmpty)
      val number = (n: BigInt) => Atom.IntC(n, CType.Int(32, false))
      val mask = number(still.map(BigInt(1) << _._1).sum) :: placed.flatMap((slot, ws) => number(slot) :: ws)
      Let(end, Rhs.Call(take, x :: mask, runtime = true), moved(rest, apart, read - x))
    e match
      case Let(f, rhs @ Rhs.Field(x: Var, slot, past), Dup(g, body))
          if g == f && reference(f) && reference(x) &&
            !read.get(x).exists(_.contains(slot)) && endsFirst(body, x, f) =>
        Let(f, rhs, moved(body, apart, read.updated(x, read.getOrElse(x, Map.empty).updated(slot, past.witnesses))))
      case Drop(x, rest) if reference(x) && (apart(x) || read.contains(x)) =>
        ended(x, Var(s"${x.name}.free", CType.Unit), "fx_drop_moved", rest)
      case Let(tok, Rhs.Call(take @ ("fx_reuse_excl" | "fx_reuse"), List(x: Var), true), rest) if read.contains(x) =>
        ended(x, tok, s"${take}_moved", rest)
      case Let(x, Rhs.Switch(s: Var, cases), body) =>
        Let(x, Rhs.Switch(s, cases.map((tag, c) => tag -> moved(c, apart + s, read))), moved(body, apart, read))
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(moved(_, apart, read)), moved(body, apart, read))
      case Dup(v, rest)      => Dup(v, moved(rest, apart, read))
      case Drop(v, rest)     => Drop(v, moved(rest, apart, read))
      case Ret(_)            => e

  private def reference(v: Var): Boolean = v.ctype == CType.Boxed

  /** Whether the end of cell `x` (its `drop` or reuse token) comes on `e`'s straight path before
    * any use of `f` and before any branch.
    */
  @annotation.tailrec
  private def endsFirst(e: Expr, x: Var, f: Var): Boolean =
    e match
      case Drop(v, _) if v == x                                                       => true
      case Let(_, Rhs.Call("fx_reuse_excl" | "fx_reuse", List(v), true), _) if v == x => true
      case Let(_, rhs, b) => Core.branches(rhs).isEmpty && !Core.atoms(rhs).contains(f) && endsFirst(b, x, f)
      case Dup(v, b)      => v != f && endsFirst(b, x, f)
      case Drop(v, b)     => v != f && endsFirst(b, x, f)
      case Ret(_)         => false

  /** The `unconditional` flags of the `Reuse`s of cell `v` in `e`. */
  private def reuses(e: Expr, v: Var): List[Boolean] =
    Core.lets(e).collect { case (_, Rhs.Reuse(c, _, _, u)) if c == v => u }

  /** `e` with token `tok` dropped as soon as no `Reuse` ahead on the path consumes it: in a branch
    * of an `If` or `Switch` that does not reuse it, where another branch does.
    */
  private def release(e: Expr, tok: Var): Expr =
    e match
      case _ if reuses(e, tok).isEmpty                     => Drop(tok, e)
      case Let(x, rhs, body) if reuses(body, tok).nonEmpty => Let(x, rhs, release(body, tok))
      case Let(x, rhs, body)                               => Let(x, rhs.mapBranches(release(_, tok)), body)
      case Dup(y, b)                                       => Dup(y, release(b, tok))
      case Drop(y, b)                                      => Drop(y, release(b, tok))
      case Ret(_)                                          => e

  private def rename(e: Expr, v: Var, tok: Var): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Reuse(c, tag, fs, u)) if c == v => Rhs.Reuse(tok, tag, fs, u)
      case (_, rhs)                                => rhs
    }

  final private class Walk(
      borrowed: String => Set[Int],
      lends: Results.Lends,
      lent: Set[Var],
      frame: Set[String],
      borrowing: Set[String],
      places: Map[Var, (Var, List[Int])],
      ids: Iterator[Int]
  ):

    /** The variable `a` is, if reference counting tracks it: counted and not holding a frame cell. */
    private def tracked(a: Atom): Option[Var] = Core.countedVar(a).filterNot(v => frame(v.name))

    /** `lending`: the value of `e` is lent, so nothing makes a reference for it. */
    def go(e: Expr, owned: Set[Var], lending: Boolean): Expr =
      e match

        /** Never returns: nothing counts what follows, so no cell ends there for a `Reuse` to take. */
        case Let(_, Rhs.Switch(_, Nil), _)                  => Results.unreused(e)
        case Ret(a: Var) if !lending && lentWords(a)        => go(rejoined(a)(Ret(_)), owned, lending)
        case Let(x, FlatValues.Joined(ws), body) if lent(x) =>
          walked(x, Rhs.Call(FlatValues.joinLent, ws, runtime = true), body, owned, lending)
        case Let(x, Rhs.Call(FlatValues.word, as @ List(o: Var, _), true), body) if lent(o) =>
          walked(x, Rhs.Call(FlatValues.wordLent, as, runtime = true), body, owned, lending)
        case Let(x, rhs, body) if Core.branches(rhs).isEmpty && Core.atoms(rhs).exists(lentWords) =>
          val taken = Core.atoms(rhs).collectFirst { case a: Var if lentWords(a) => a }
          go(
            taken.fold(e)(a => rejoined(a)(b => Let(x, rhs.mapAtoms(c => if c == a then b else c), body))),
            owned,
            lending
          )
        case Ret(a) =>
          val out = drops(owned -- tracked(a), e)
          tracked(a).filter(v => lent(v) && !lending).fold(out)(Dup(_, out))
        case Let(x, rhs @ (_: Rhs.If | _: Rhs.Switch), body) =>
          val live = free(body)
          val handed = consumed(rhs).toSet -- lent
          val (dead, waiting) = ready(owned -- live -- handed, owned & (live ++ handed), e)
          val inside = waiting & Results.reused(Let(x, rhs, Ret(x)))

          /** A variable live after a branch is lent to it, with the fields it reads there: a guard borrows. Not so each
            * field of a [[Results.held]] one, whose value may end in the branch. */
          val again = renewed(handed, live, body)
          val kept = (handed & live) ++ again
          val inner =
            if kept.isEmpty then this
            else
              Walk(
                borrowed,
                lends,
                lent ++ Results.lentParts(Let(x, rhs, Ret(x)), kept, lends),
                frame,
                borrowing,
                places,
                ids
              )
          val mine = tracked(x).filterNot(lent)
          val rest = after(again, (owned & live) ++ (waiting -- inside) ++ mine, body, lending)
          drops(dead, Let(x, rhs.mapBranches(inner.go(_, handed -- kept ++ inside, lending = lent(x))), rest))
        case Let(x, rhs, body)      => walked(x, rhs, body, owned, lending)
        case Dup(_, _) | Drop(_, _) => e

    /** Whether `a` is several words that are lent as one: who keeps them makes a reference for each ([[rejoined]]). */
    private def lentWords(a: Atom): Boolean =
      a match
        case v: Var => !v.ctype.counted && lent(v)
        case _      => false

    /** The words of `a`, taken out and joined again as `k` gets them: [[go]] makes a reference for each it takes out. */
    private def rejoined(a: Var)(k: Var => Expr): Expr =
      val (all, ws) = fresh(a)
      ws.zipWithIndex.foldRight(Let(all, Rhs.Call(FlatValues.join, ws, runtime = true), k(all)): Expr) {
        case ((w, i), b) => Let(w, FlatValues.Word(a, i), b)
      }

    private def fresh(a: Var): (Var, List[Var]) =
      val name = s"${a.name}.own${ids.next()}"
      (Var(name, a.ctype), a.ctype.words.zipWithIndex.map((t, i) => Var(s"$name.$i", t)))

    /** `x = rhs`, with no branches, before `body`. */
    private def walked(x: Var, rhs: Rhs, body: Expr, owned: Set[Var], lending: Boolean): Expr =
      val live = free(body)
      val (taken, read) = if borrowing(x.name) then (Nil, consumed(rhs).toSet) else (consumed(rhs), reads(rhs))
      val uses = taken.groupMapReduce(identity)(_ => 1)(_ + _)
      val (dead, waiting) =
        ready(owned -- live -- uses.keySet -- read, owned & (live ++ uses.keySet ++ read), Let(x, rhs, body))
      val again = renewed(uses.keySet -- lent, live, body) -- read
      val deadAfter = ((owned & read) -- live -- (uses.keySet -- read)) ++ again
      val mine = tracked(x).filterNot(lent)
      val inner = after(deadAfter, (owned & live) ++ waiting ++ mine, body, lending)
      val (out, owning) =
        if !Results.reads(rhs, lends) || lent(x) then (x, inner)
        else if !x.ctype.counted && x.ctype.refs then
          val (all, ws) = fresh(x)
          val joined = Let(x, Rhs.Call(FlatValues.join, ws, runtime = true), inner)
          val counts = ws.flatMap(tracked).foldRight(joined: Expr)(Dup(_, _))
          (
            all,
            ws.zipWithIndex.foldRight(counts) { case ((w, i), b) =>
              Let(w, FlatValues.Word(all, i, lent = true), b)
            }
          )
        else (x, mine.fold(inner)(Dup(_, inner)))

      /** One more for a variable live after or lent by the caller, and for one this call also
            * borrows: the callee may reuse what it owns while it reads the borrowed alias, so the
            * caller keeps that count across the call and drops it after (`deadAfter`). So it does for a cell it
            * reuses later.
            */
      val held = live ++ lent ++ read ++ again
      val dups = uses.toList.flatMap((v, n) => List.fill(n - 1 + (if held(v) then 1 else 0))(v))
      drops(dead, dups.foldLeft(Let(out, rhs, owning): Expr)((acc, v) => Dup(v, acc)))

    /** Those of `vs` dead in `body` but for a `Reuse` of their cell, which a call or a branch reads yet may end: a loop
      * owns what it reads ([[Consume]]), and a branch what only an erased argument uses after it. One count more is held
      * until then, whose end gives the token.
      */
    private def renewed(vs: Set[Var], live: Set[Var], body: Expr): Set[Var] =
      val dead = vs -- live
      if dead.isEmpty then dead else dead & reused(body)

    /** `body` with `staying` owned, after the variables `vs` that died just before it. */
    private def after(vs: Set[Var], staying: Set[Var], body: Expr, lending: Boolean): Expr =
      val (dead, waiting) = ready(vs, staying, body)
      drops(dead, go(body, staying ++ waiting, lending))

    /** The dead variables `vs` split into those dropped before `e` and those that wait: a slot whose
      * witness `e` binds (a closure's capture, loaded on entry) is dropped once the witness is bound, and a cell that a
      * later `Reuse` names once none of the variables `staying` holds it: [[Versions]] judged it exclusive there.
      */
    private def ready(vs: Set[Var], staying: Set[Var], e: Expr): (Set[Var], Set[Var]) =
      lazy val bound = Core.lets(e).map(_._1).toSet
      lazy val cells = reused(e)
      vs.partition(v => !Core.witnessOf(v).exists(bound) && !(staying.exists(holds(_, v)) && cells(v)))

    /** Whether `u` is the value `v` was read out of, however deep, or another name of `v`. */
    private def holds(u: Var, v: Var): Boolean =
      val (root, slots) = place(u)
      place(v)._1 == root && place(v)._2.startsWith(slots)

    private def place(v: Var): (Var, List[Int]) = places.getOrElse(v, (v, Nil))

    /** The drops of `vs`, then `e`: a value before the cells read out of it that `e` reuses. */
    private def drops(vs: Set[Var], e: Expr): Expr =
      lazy val cells = reused(e)
      vs.toList.sortBy(v => (if cells(v) then place(v)._2.size + 1 else 0, v.name)).foldRight(e)(Drop(_, _))

    private def counted(as: List[Atom]) = as.flatMap(tracked)

    /** The counted arguments of a call of `f`, split into consumed and borrowed. */
    private def args(f: String, as: List[Atom], runtime: Boolean): (List[Var], List[Var]) =
      val (kept, owned) = RuntimeCalls.split(as, if runtime then RuntimeCalls.lent(f) else borrowed(f))
      (counted(owned), counted(kept))

    /** Counted variables `rhs` consumes, with multiplicity. A branch consumes what its branches use. */
    private def consumed(rhs: Rhs): List[Var] =
      rhs match
        case Rhs.Move(a)                            => counted(List(a))
        case Rhs.Prim(_, as)                        => counted(as)
        case Rhs.Call(f, as, runtime)               => args(f, as, runtime)._1
        case Rhs.Con(_, fs)                         => counted(fs)
        case Rhs.Closure(_, cs, _)                  => counted(cs)
        case Rhs.CallClosure(c, as, _)              => counted(c :: as)
        case Rhs.CallTable(_, _, as, _)             => counted(as)
        case Rhs.Catch(f, as)                       => args(f, as, runtime = false)._1
        case Rhs.Reuse(_, _, fs, _)                 => counted(fs)
        case Rhs.Field(_, _, _) | Rhs.Hole(_, _, _) => Nil
        case Rhs.Fill(_, v)                         => counted(List(v))
        case Rhs.If(c, t, f)                        => (counted(List(c)).toSet ++ free(t) ++ free(f)).toList
        case Rhs.Switch(s, cases) => (counted(List(s)).toSet ++ cases.flatMap((_, c) => free(c))).toList
        case _: Rhs.Static | _: Rhs.Panic | _: Rhs.Needs => Nil

    /** Counted variables `rhs` only borrows. */
    private def reads(rhs: Rhs): Set[Var] =
      rhs match
        case Rhs.Field(o, _, _)       => tracked(o).toSet
        case Rhs.Hole(c, _, _)        => tracked(c).toSet
        case Rhs.Call(f, as, runtime) => args(f, as, runtime)._2.toSet
        case Rhs.Catch(f, as)         => args(f, as, runtime = false)._2.toSet
        case _                        => Set.empty

    private def free(e: Expr): Set[Var] = known(frees, e) {
      case Let(x, rhs, body) => free(body) - x ++ consumed(rhs) ++ reads(rhs)
      case Ret(a)            => tracked(a).toSet
      case Dup(x, b)         => free(b) + x
      case Drop(x, b)        => free(b) + x
    }

    /** The cells some `Reuse` in `e` names ([[Results.reused]]). */
    private def reused(e: Expr): Set[Var] = known(cells, e) {
      case Let(_, _: Rhs.Needs, body) => reused(body)
      case Let(_, rhs, body)          =>
        val own = rhs match
          case Rhs.Reuse(c: Var, _, _, _) => Set(c)
          case _                          => Set.empty
        Core.branches(rhs).foldLeft(reused(body) ++ own)(_ ++ reused(_))
      case Ret(_)     => Set.empty
      case Dup(_, b)  => reused(b)
      case Drop(_, b) => reused(b)
    }

    /** What the walk asks of each expression for every `let` around it, computed once. */
    private val frees, cells = java.util.IdentityHashMap[Expr, Set[Var]]()

    private def known(in: java.util.IdentityHashMap[Expr, Set[Var]], e: Expr)(of: Expr => Set[Var]): Set[Var] =
      Option(in.get(e)).getOrElse {
        val made = of(e)
        in.put(e, made)
        made
      }
