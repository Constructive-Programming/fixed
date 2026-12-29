package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Fusion.Kind
import fixed.core.{SymbolId, Type}
import fixed.typer.Unfolding
import fixed.util.Span

/** Guaranteed fusion (`spec/type_system.md` Rule 7.4.b.1) as a pass over the lowered Core, before
  * any analysis: a derived `unfold` whose result is consumed by one derived `fold`, or by the left
  * fold of a list, is replaced by a loop over the seed that builds no structure. Every later pass
  * sees an ordinary function.
  *
  * A site is fused when all of these hold:
  *   1. `let xs = D.unfold(seed, step)`, or `let xs = b(args)` for a builder `b` ([[builder]]),
  *      optionally followed by derived `map`s of linear data, each `let ys = xs.map(g)`, and the
  *      last of them consumed as the receiver of a derived `fold` (Rule 7.4.a) or a left fold of
  *      the same data type `D`; the fold may be in a function `xs` is passed to, inlined first
  *      ([[consumed]]), and a `map` in one between ([[builder]]);
  *   2. each of `xs`, `ys`, … occurs exactly once in the function (its receiver position);
  *   3. the step and every `map` function have an empty effect row (Rule 7.4.b.1, condition 4):
  *      they are lambdas typed pure, or function values whose arrow type has no effect, so their
  *      integer arithmetic is proved in range. The steps then run at the fold, between its
  *      callbacks, and stop where it stops; the fold's functions may have effects, which run in the
  *      unfused order. What a row does not show still moves: a step that never ends now does so
  *      after the fold's earlier effects, or not at all if the fold aborts first;
  *   4. the shape is one of: a left fold of list-shaped data (a loop with the accumulator); a
  *      `fold` of linear data whose one recursive variant has no field but `Self` (`Nat`: a loop
  *      that counts, then a loop that applies the callback); a `fold` of other data whose
  *      recursive fields are all `Self` itself (a tree: a recursive function, one native frame per
  *      level, Rule 7.4.b.3). `map` stages are fused into a left fold only.
  *
  * A function argument that is a closure built in view (the site, or the builder) is inlined
  * (Rule 7.4.b.2): its captures become parameters of the loop, and a step that returns a
  * constructor hands its fields on with no layer cell. Another function value is called through
  * its closure, and its layer is a cell read and dropped each step.
  *
  * Once no fold is left to fuse, a tree's `unfold` left unfused gets the same inlined step when the
  * step is a closure built in view ([[alone]]): its nodes are built with no layer cell.
  */
private[backend] trait Fusion:
  this: Lower =>

  /** The derived members built, by name: what each is, and of which data type. */
  private[backend] val derivedKinds = mutable.Map.empty[String, (Kind, SymbolId)]

  /** Derived members of a statically known data type whose known callbacks are mandatory specialisations
    * (Rule 7.4.b.2, Rule CM5.5): `fold`, `unfold`, `unfoldN` and their generated loops.
    */
  private[backend] val mandatoryDerived = mutable.Set.empty[String]

  /** The derived unfolds whose step may return `build(seed)` itself: the next seed in the layer's place. */
  private[backend] val skipping = mutable.Set.empty[String]

  /** The derived unfolds whose step may capture: a node is built after its children, never with a hole
    * (`spec/memory_management.md` Rule MM7.1, "Trees").
    */
  private[backend] val holeless = mutable.Set.empty[String]

  /** The code of each lambda whose effect row is empty. */
  private[backend] val pureCode = mutable.Set.empty[String]

  /** Variables bound to `D.unfold(...)` calls whose termination was not proved (Rule 7.4.i). */
  private[backend] val unprovedUnfolds = mutable.Set.empty[String]

  /** The fused loops each closure's code is inlined into, and the callers each consumer is. */
  private val inlinedInto = mutable.Map.empty[String, Set[String]].withDefaultValue(Set.empty)

  /** The clones a site needs (`spec/compilation_model.md` Rule CM5.5, item 1): the keys requested
    * of a baseline version that would be inlined as a builder, transformer or consumer but for its
    * witnesses and tables. In the clone it is monomorphic again, and the site fuses; [[Specialise]]
    * builds these in every mode, uncharged.
    */
  private[backend] val needed = mutable.Set.empty[(String, String)]

  /** Per function, the folds left unfused whose structure a fresh producer builds, each as the
    * name of the variable its result is bound to and why ([[MemoryReport]], `spec/type_system.md` Rule 7.4.b.1).
    */
  private[backend] val unfused = mutable.Map.empty[String, List[(String, String)]]

  /** The function whose sites are being examined, and the consumers and builders whose bodies are
    * being inlined into it: the code whose requests (Rule CM5.4) a site makes.
    */
  private val examined = scala.util.DynamicVariable(Set.empty[String])

  /** A function argument of a site: `arg` at the caller; with `code`, the closure's code, its
    * captured variables and its body after loading them, inlined; else called through the
    * parameter `params.head`. `params` are the loop's parameters it needs, with the caller's
    * argument for each; `own` is the Core type of what it returns.
    */
  final private case class Bound(
      arg: Atom,
      code: Option[(Fn, List[Var], Expr)],
      params: List[(Var, Atom)],
      own: CType
  )

  /** The call that consumes a producer: the variable its result is bound to, the derived member
    * called (a fold, or an unfold alone) and of which data type, and its arguments after the
    * structure.
    */
  final private case class FoldCall(result: Var, kind: Kind, data: SymbolId, args: List[Atom])

  /** The structure feeding a fold: seed and step of its `unfold`, the variable bound to the
    * unfold's result, the `map` functions after it with the variables their results are bound to,
    * the variables whose lets the rewrite removes, and the lets of an inlined builder.
    */
  final private case class Producer(
      seed: Atom,
      step: Atom,
      unfolded: Var,
      maps: List[(Atom, Var)],
      dropped: Set[String],
      prefix: List[(Var, Rhs)],
      bound: Option[(Atom, Atom)] = None,
      skips: Boolean = false,
      holeless: Boolean = false
  )

  final private case class Site(
      fold: Var,
      kind: Kind,
      data: SymbolId,
      args: List[Type],
      seed: Atom,
      seedC: CType,
      step: Bound,
      stages: List[Bound],
      consumer: List[Bound],
      init: Atom,
      bound: Option[(Atom, Atom)],
      endLeaf: Option[(Int, List[Atom])],
      unfolded: String,
      dropped: Set[String],
      prefix: List[(Var, Rhs)],
      skips: Boolean,
      holeless: Boolean
  ):
    def rt: CType = fold.ctype
    def bounds: List[Bound] = step :: stages ++ consumer

  /** A function's lets by variable, and how often each variable occurs. */
  final private case class View(defs: Map[String, Rhs], uses: Map[String, Int]):
    def once(v: Var): Boolean = uses.get(v.name).contains(1)

  /** Fuse every site, then move the clone requests (Rule CM5.4) of inlined code to the loops it is
    * inlined into, and forget those of the calls fusion removed: of code `main` no longer reaches,
    * and of a call no longer made. Last, record the folds left unfused ([[unfused]]).
    */
  private[backend] def fuse(): Unit =
    val folded = fuseAll(found = false, lone = false)
    left()
    val lone = fuseAll(found = folded, lone = true)
    if folded || lone then
      val live = Core.reach(roots.toSet + "main", fns)
      val moved = requests.toList.flatMap(r => (into(r.owner) + r.owner).toList.map(o => r.copy(owner = o)))
      requests.clear()
      requests ++= moved.filter(r =>
        live(r.owner) && fns.get(r.owner).exists(f =>
          Core.callees(f.body).exists(g => g == r.of || typeClones.get(g).contains((r.of, r.key)))
        )
      )
    DirectEvidence.promote(fns, yieldClosures)

  /** [[unfused]]: in each function `main` reaches, a derived fold of a structure, or a call of a
    * function that folds its parameter, whose argument is bound by a producer's call and used once.
    */
  private def left(): Unit =
    Core.reach(Set("main"), fns).flatMap(fns.get).foreach { f =>
      val view = viewOf(f.body)
      val found = Core.lets(f.body).flatMap((r, rhs) => why(rhs, view).map(r.name -> _))
      if found.nonEmpty then unfused(f.name) = found
    }

  /** Why the fold `rhs` (of a structure, or through a consumer) of a fresh producer's structure
    * was not fused; `None` if it is not one.
    */
  private def why(rhs: Rhs, view: View): Option[String] =
    rhs match
      case Rhs.Call(g, as, false) =>
        val (consumer, data, args) = (derivedKinds.contains(g), foldOf(g, as)) match
          case (_, Some((_, d, xs :: _))) => (None, Some(d), List(xs))
          case (true, _)                  => (None, None, Nil)
          case _                          => fns.get(g).fold((None, None, Nil))(c => (Some(c), folded(c.body), as))
        val structure = (d: SymbolId) => (v: Var) => types.get(v.name).flatMap(dataOf).exists(_._1 == d)
        data.flatMap(d =>
          fresh(args, view, _ => true).find(structure(d)).map(xs => reason(xs, d, view, consumer))
        )
      case _ => None

  /** The variables among `as` used once and bound by a call of a function `made` accepts. */
  private def fresh(as: List[Atom], view: View, made: String => Boolean): List[Var] =
    as.collect { case v: Var if view.once(v) => v }.filter(v =>
      view.defs.get(v.name).exists {
        case Rhs.Call(u, _, false) => made(u)
        case _                     => false
      }
    )

  /** The reason [[why]] gives for the fold of `xs`, of `data`, directly or in `consumer`. */
  private def reason(xs: Var, data: SymbolId, view: View, consumer: Option[Fn]): String =
    val p = producer(xs, data, view)
    val all = view.defs ++ p.toList.flatMap(_.prefix.map((x, q) => x.name -> q))
    val effect = p.exists(q =>
      unprovedUnfolds(q.unfolded.name) || !(q.step :: q.maps.map(_._1)).forall(a => pure(bind(a, all, CType.Boxed)))
    )
    val why = if effect then
      p.toList.flatMap(q => arithmeticAt(q.step, q.unfolded)) match
        case Nil   => "a step or `map` function has an effect in its row (condition 4)"
        case sites =>
          s"a step or `map` function has an effect in its row (condition 4): ${sites.mkString("; ")}"
    else ""
    (consumer, p) match
      case _ if effect                        => why
      case _ if p.exists(q => panics(q, all)) =>
        "a step or `map` function may reach a language panic before the fold interleaves it"
      case (Some(c), _) if baselines(c.name) =>
        s"`${c.name}` is a baseline version: its type arguments are not known here"
      case (_, None) if made(xs, view).exists(Unfolding.plainCall) =>
        "its `unfold` is a call for each level and no loop (`unfolds` says why)"
      case (_, None) if made(xs, view).flatMap(derivedKinds.get).exists(_._1 == Kind.UnfoldDone) =>
        "a branch of the step returns a finished value without `build`"
      case (_, None) =>
        "its producer is not an `unfold`, a builder or a transformer that fusion inlines, or a structure on the way is used again (condition 2)"
      case (Some(c), _) => s"`${c.name}` is not a consumer fusion inlines"
      case (None, _)    => "no fused form is built for this shape"

  /** The unproved arithmetic sites in the step of `atoms`, as `unproved Effect at line:col`, from the final typer
    * state. The closure variable may have no span; the call that receives the step covers its body.
    */
  private def arithmeticAt(atoms: Atom*): List[String] =
    val at = atoms.iterator.flatMap(a => Core.vars(a).iterator.flatMap(v => spans.get(v.name))).find(_ != Span.NoSpan)
    at.toList.flatMap { span =>
      unit.typing.toList.flatMap(_.entries.toList.collect {
        case ((opSpan, effect), _)
            if span.encloses(opSpan) && Set("Overflow", "DivideByZero")(symbols(effect).name) =>
          val source = opSpan.file.getOrElse(unit.source)
          val (line, column) = source.lineColumn(opSpan.start)
          s"unproved ${symbols(effect).name} at $line:$column"
      })
    }.distinct.sorted

  /** The function whose call `xs` is bound to. */
  private def made(xs: Var, view: View): Option[String] =
    view.defs.get(xs.name).collect { case Rhs.Call(g, _, false) => g }

  /** The data type of a derived fold on the spine of `e` (not in a branch), if there is one. */
  private def folded(e: Expr): Option[SymbolId] =
    e match
      case Expr.Let(_, Rhs.Call(u, as, false), b) => foldOf(u, as).map(_._2).orElse(folded(b))
      case Expr.Let(_, _, b)                      => folded(b)
      case _                                      => None

  /** A derived fold or left fold `g` called with `as`: its kind, data type, and the arguments from
    * the structure on.
    */
  private def foldOf(g: String, as: List[Atom]): Option[(Kind, SymbolId, List[Atom])] =
    derivedKinds.get(g).collect { case (k @ (Kind.Fold | Kind.FoldLeft), d) =>
      (k, d, as.drop(as.size - (if k == Kind.FoldLeft then 3 else 1 + symbols.variantsOf(d).size)))
    }

  /** A function body's lets by variable, and its variables' counts. */
  private def viewOf(e: Expr): View = View(Core.lets(e).map((x, r) => x.name -> r).toMap, counts(e))

  /** The functions `o`'s code is inlined into, transitively. */
  private def into(o: String): Set[String] = inlinedInto(o).flatMap(t => into(t) + t)

  /** Record the keys of `g` that the [[examined]] code requests, its own or code inlined into it:
    * `g` is a baseline version a site would inline ([[needed]]).
    */
  private def need(g: String): Unit =
    val fs = examined.value
    needed ++= requests.collect { case r if r.of == g && (fs(r.owner) || into(r.owner).exists(fs)) => (r.of, r.key) }

  /** Fuse sites until none is left, in the loops built too (a fold inside a fold's function); whether any was.
    * With `lone`, the sites are lone unfolds ([[alone]]), fused once no fold is left to fuse.
    */
  @annotation.tailrec
  final private def fuseAll(found: Boolean, lone: Boolean): Boolean =
    fns.values.toList.iterator.map(f => f.name -> fused(f, lone)).collectFirst { case (n, Some(g)) => n -> g } match
      case Some((n, g)) =>
        fns(n) = g
        fuseAll(found = true, lone)
      case None => found

  /** `f` with its first fusible site fused, if it has one. */
  private def fused(f: Fn, lone: Boolean): Option[Fn] = examined.withValue(Set(f.name)):
    val view = viewOf(f.body)
    Core.lets(f.body).iterator.flatMap((r, rhs) =>
      if lone then alone(r, rhs, view).flatMap(rewrite(f, _))
      else site(r, rhs, view).flatMap(rewrite(f, _)).orElse(consumed(f, r, rhs, view))
    ).nextOption()

  /** A derived `unfold` that fold fusion left, of a branching tree (condition 4's third shape, with
    * a variant of two `Self` fields or more), whose step is a closure built in view: the step is
    * inlined (Rule 7.4.b.2) into a recursive function that builds each node from the constructor the
    * step returns, so no layer cell is allocated. Nothing moves: the steps run in the order the
    * derived `unfold` runs them, so the step need not be pure. Only a branching tree: the inlined
    * step makes each native frame larger, and a list-like shape (`Snoc(init: Self, last: A)`) would
    * recurse as deep as it is long.
    */
  private def alone(r: Var, rhs: Rhs, view: View): Option[Site] =
    val branching = (d: SymbolId) => declaredFields(d).exists(_.count(_ == declaredSelf(d)) >= 2)
    val tree = rhs match
      case Rhs.Call(g, as, false) =>
        derivedKinds.get(g).flatMap {
          case (Kind.Unfold, d) if branching(d) =>
            as.takeRight(2) match
              case List(seed, step) => Some((d, seed, step, None, g))
              case _                => None
          case (Kind.UnfoldN, d) if branching(d) =>
            as.takeRight(4) match
              case List(lim, seed, step, end) => Some((d, seed, step, Some((lim, end)), g))
              case _                          => None
          case _ => None
        }
      case _ => None
    tree.flatMap { (data, seed, step, bound, g) =>
      val p = Producer(seed, step, r, Nil, Set.empty, Nil, bound, skipping(g), holeless(g))
      val kind = if bound.isDefined then Kind.UnfoldN else Kind.Unfold
      assemble(FoldCall(r, kind, data, Nil), p, view).filter(_.step.code.isDefined)
    }

  /** `f` with the call `r = c(args)` of a consumer `c` inlined, if a fold in it then fuses. `c` is
    * known, monomorphic, binds no witness or table (a baseline version is not, but the clone it
    * stands for is [[needed]]), does not reach itself, and returns at the end of its body a value of
    * the call's type. An argument `xs` is bound by a call (a producer, see
    * [[producer]]) and occurs once in `f`; in `c`'s body, its parameters replaced by the arguments,
    * a let on its spine (not in a branch) is a site ([[site]]) whose producer chain removes `xs`,
    * so the parameter occurs once in `c` too; every let before that one is a `Move`, `Prim`, `Con`,
    * `Field` or closure, or one the fusion removes. What follows the fold is any code. Inlined
    * only where the fold fuses: elsewhere nothing would be gained.
    */
  private def consumed(f: Fn, r: Var, rhs: Rhs, view: View): Option[Fn] =
    rhs match
      case Rhs.Call(g, as, false) if !derivedKinds.contains(g) =>
        val produced = fresh(as, view, producing(_, Set.empty)).map(_.name).toSet
        def spine(e: Expr): List[(Var, Rhs)] =
          e match
            case Expr.Let(x, q, b) => (x, q) :: spine(b)
            case _                 => Nil
        def bound(e: Expr, b: Expr): Option[Expr] =
          e match
            case Expr.Let(x, q, rest)            => bound(rest, b).map(Expr.Let(x, q, _))
            case Expr.Ret(a) if a.tpe == r.ctype => Some(Expr.Let(r, Rhs.Move(a), b))
            case _                               => None
        candidate(g, as.size, produced.nonEmpty).filter(c => bound(c.body, c.body).isDefined).flatMap { c =>
          val body = rename(c.body, c.params.zip(as).toMap)
          def place(e: Expr): Expr =
            e match
              case Expr.Let(`r`, _, b) => bound(body, b).getOrElse(e)
              case Expr.Let(x, q, b)   => Expr.Let(x, q.mapBranches(place), place(b))
              case _                   => e
          val inlined = f.copy(body = place(f.body))
          val within = viewOf(inlined.body)
          val ls = spine(body)
          val found = examined.withValue(examined.value + c.name)(ls.indices.iterator.flatMap { i =>
            site(ls(i)._1, ls(i)._2, within).filter(s =>
              s.dropped.exists(produced) && ls.take(i).forall((y, q) => s.dropped(y.name) || plain(q, closures = true))
            )
          }.nextOption())
          found.flatMap(rewrite(inlined, _)).map { g =>
            inlinedInto(c.name) = inlinedInto(c.name) + f.name
            g
          }
        }
      case _ => None

  /** The function `g`, called with `arity` arguments of which some are fresh producers', if it may
    * be a consumer: it folds on its spine, does not reach itself, and is monomorphic
    * ([[monomorphicOrNeeded]]).
    */
  private def candidate(g: String, arity: Int, produced: Boolean): Option[Fn] =
    fns.get(g).filter(c =>
      produced && c.params.size == arity && folded(c.body).isDefined &&
        !Core.reach(Core.callees(c.body), fns).contains(g)
    ).filter(c => monomorphicOrNeeded(c, c.params ++ Core.lets(c.body).map(_._1)))

  private def counts(e: Expr): Map[String, Int] =
    Core.operands(e).flatMap(Core.vars).groupMapReduce(_.name)(_ => 1)(_ + _)

  private def site(r: Var, rhs: Rhs, view: View): Option[Site] =
    rhs match
      case Rhs.Call(g, as, false) =>
        foldOf(g, as).flatMap {
          case (kind, data, (xs: Var) :: rest) if view.once(xs) =>
            producer(xs, data, view).flatMap(p => assemble(FoldCall(r, kind, data, rest), p, view))
          case _ => None
        }
      case _ => None

  private def assemble(fold: FoldCall, p: Producer, view: View): Option[Site] =
    val FoldCall(r, kind, data, rest) = fold
    val all = view.defs ++ p.prefix.map((x, rhs) => x.name -> rhs)
    val step = bind(p.step, all, CType.Boxed)
    val outs = p.maps.map((_, out) => types.get(out.name).flatMap(element))
    val stages = p.maps.zip(outs).map { case ((g, _), out) => bind(g, all, out.getOrElse(CType.Unit)) }
    val (init, fs) = if kind == Kind.FoldLeft then (rest.head, rest.tail) else (Atom.UnitC, rest)
    val consumer = fs.map(bind(_, all, r.ctype))
    val seedC = step.code.fold(p.seed.tpe)(_._1.params(1).ctype)
    val inlined = (step :: stages ++ consumer).filter(_.code.isDefined).map(_.arg).collect { case v: Var => v.name }

    /** An unfold alone ([[alone]]) reorders nothing, so its step need not be pure. An unproved
      * `unfold` carries traversal-induced `Diverge` (Rule 7.4.i) and is not fused with a `fold`.
      */
    val lone = kind == Kind.Unfold || kind == Kind.UnfoldN
    val tail = kind == Kind.Fold && stages.isEmpty && tailOnly(step, data)
    val unproved = !lone && !tail && unprovedUnfolds(p.unfolded.name)
    def rhsOperands(r: Rhs): List[Atom] = Core.atoms(r) ++ Core.branches(r).flatMap(Core.operands)
    val endLeaf = if kind == Kind.UnfoldN then None
    else
      p.bound.flatMap { (_, e) =>
        val once = e match
          case v: Var =>
            val viewUses = view.uses.getOrElse(v.name, 0)
            val prefixUses =
              p.prefix.toList.flatMap((_, r) => rhsOperands(r)).flatMap(Core.vars).count(_.name == v.name)
            prefixUses == 0 && viewUses <= 1
          case _ => true
        Option.when(once)(leafEndOf(e, all, data)).flatten
      }.filter((_, args) => !linear(data) || args.isEmpty)
    val ok =
      !unproved &&
        (lone || tail || !panics(p, all)) &&
        (lone || tail || pure(step)) &&
        stages.forall(pure) && outs.forall(_.isDefined) &&
        shaped(kind, data, stages.nonEmpty) &&
        p.seed.tpe == seedC &&
        (kind != Kind.FoldLeft || init.tpe == r.ctype)
    val endLeafVar = if endLeaf.isDefined then p.bound.map(_._2).collect { case v: Var => v.name }.toList else Nil
    val dead = inlined ++ endLeafVar
    types.get(p.unfolded.name).flatMap(dataOf).filter(_ => ok).collect { case (`data`, args) =>
      Site(
        r,
        kind,
        data,
        args,
        p.seed,
        seedC,
        step,
        stages,
        consumer,
        init,
        p.bound,
        endLeaf,
        p.unfolded.name,
        p.dropped ++ dead.filter(n => view.uses.get(n).contains(1) && !p.prefix.exists((_, q) => reads(q, n))),
        p.prefix.filterNot((x, _) => dead.contains(x.name)),
        p.skips,
        p.holeless
      )
    }

  /** A finished value that is a leaf variant: its tag and its field arguments, all literals or variables. */
  private def leafEndOf(endAtom: Atom, defs: Map[String, Rhs], data: SymbolId): Option[(Int, List[Atom])] =
    def leaf(tag: Int, args: List[Atom]): Option[(Int, List[Atom])] =
      val nonRecursive = Fusion.leafVariant(declaredFields(data), declaredSelf(data), data, tag)
      def value(a: Atom): Boolean = a match
        case _: Var | _: Atom.IntC | _: Atom.FloatC | _: Atom.BoolC | _: Atom.StrC | Atom.UnitC => true
        case _                                                                                  => false
      Option.when(nonRecursive && args.forall(value))(tag -> args)
    def from(rhs: Rhs): Option[(Int, List[Atom])] = rhs match
      case Rhs.Con(tag, args) => leaf(tag, args)
      case Rhs.Move(v: Var)   => defs.get(v.name).flatMap(from)
      case _                  => None
    endAtom match
      case v: Var                       => defs.get(v.name).flatMap(from)
      case Atom.IntC(tag, _: CType.Imm) =>
        Option.when(declaredFields(data).lift(tag.toInt).exists(_.isEmpty))(tag.toInt -> Nil)
      case _ => None

  /** Whether every tail of the inlined step is dead or returns a non-recursive leaf or `$skip(seed)`, so the
    * producer never interleaves a constructed child with the fold's callbacks. */
  private def tailOnly(step: Bound, data: SymbolId): Boolean =
    step.code.exists { (_, _, body) =>
      val skip = skipTag(data)
      def leaf(tag: Int): Boolean = tag == skip ||
        Fusion.leafVariant(declaredFields(data), declaredSelf(data), data, tag)
      def go(e: Expr): Boolean =
        e match
          case Expr.Ret(Atom.UnitC)                                => true
          case Expr.Let(x, Rhs.Con(tag, _), Expr.Ret(y)) if x == y => leaf(tag)
          case Expr.Let(x, Rhs.If(_, t, f), b)                     =>
            if b == Expr.Ret(x) then go(t) && go(f) else go(b)
          case Expr.Let(x, Rhs.Switch(_, cases), b) =>
            if b == Expr.Ret(x) then cases.forall((_, c) => go(c)) else go(b)
          case Expr.Let(_, _, b) => go(b)
          case _                 => false
      go(body)
    }

  /** The Core type of the elements of a `map`'s result type. */
  private def element(t: Type): Option[CType] = dataOf(t).flatMap(_._2.lastOption).map(ctype(_, Span.NoSpan))

  /** Whether `kind` of `data` has a fused form (condition 4 of [[Fusion]]). */
  private def shaped(kind: Kind, data: SymbolId, stages: Boolean): Boolean =
    val self = declaredSelf(data)
    val fields = declaredFields(data)
    kind match
      case Kind.FoldLeft     => true
      case _ if stages       => false
      case _ if linear(data) => fields.filter(_.contains(self)) == List(List(self))
      case _                 => fields.flatten.forall(t => t == self || !t.refersTo(data))

  private def producer(xs: Var, data: SymbolId, view: View): Option[Producer] =
    view.defs.get(xs.name).collect { case Rhs.Call(g, as, false) => (g, as) }.flatMap { (g, as) =>
      derivedKinds.get(g) match
        case Some((Kind.Unfold, `data`)) =>
          as.takeRight(2) match
            case List(seed, step) => Some(Producer(seed, step, xs, Nil, Set(xs.name), Nil, skips = skipping(g)))
            case _                => None
        case Some((Kind.UnfoldN, `data`)) =>
          as.takeRight(4) match
            case List(lim, seed, step, end) =>
              Some(Producer(seed, step, xs, Nil, Set(xs.name), Nil, Some((lim, end)), skipping(g)))
            case _ => None
        case Some((Kind.Map, `data`)) =>
          as.takeRight(2) match
            case List(ys: Var, f) if view.once(ys) =>
              producer(ys, data, view).map(p => p.copy(maps = p.maps :+ (f, xs), dropped = p.dropped + xs.name))
            case _ => None
        case Some(_) => None
        case None    => builder(g, as, data, view).map(p => p.copy(dropped = p.dropped + xs.name))
    }

  /** A builder: a known, monomorphic (else its clone is [[needed]]), non-recursive function `g`
    * whose body is calls, the last of which it returns, among lets of `Move`, `Prim`, `Con`,
    * `Field` or of a closure used once (which run first): one derived `unfold` of `data`, or a chain of producers ([[producer]]:
    * a derived `map`, other builders and transformers), each used once, all removed by the fusion.
    * Its body, with `args` for its parameters, is inlined at the fold: the lets before the fold (so
    * they too run there), the chain fused. Rule 7.4.b.1 speaks of the result of an `unfold`; this
    * inlining, which changes no meaning, is what brings `upto(n).fold(…)` under it. A transformer is
    * the same with a `map` of a parameter in the chain (`bumped(bumped(xs))` too); the parameter
    * occurs once in it, and its argument, once in the caller, is itself a producer.
    */
  private def builder(g: String, args: List[Atom], data: SymbolId, view: View): Option[Producer] =
    fns.get(g).filter(b =>
      b.params.size == args.size && !Core.reach(Core.callees(b.body), fns).contains(g)
    ).filter(b => producing(g, Set.empty) && monomorphicOrNeeded(b, b.params)).flatMap { b =>
      val body = rename(b.body, b.params.zip(args).toMap)
      examined.withValue(examined.value + b.name)(chain(body, data, view))
    }

  /** A builder's `body`, its parameters replaced, as a producer of `data` ([[builder]]). */
  private def chain(body: Expr, data: SymbolId, view: View): Option[Producer] =
    val uses = counts(body)

    /** A let that reads a list of the chain makes it used twice, or keeps its call off the chain. */
    calls(body, uses).flatMap { (cs, lets, y) =>
      /** A variable of the body is used once in it, a caller's once in both. */
      val once = uses.map((n, k) => n -> view.uses.get(n).fold(k)(_ max k))
      val inner = View(view.defs ++ cs.map((x, q) => x.name -> q), view.uses ++ once)
      producer(y, data, inner).filter(p => inner.once(y) && cs.forall((x, _) => p.dropped(x.name))).map(p =>
        p.copy(prefix = lets ++ p.prefix)
      )
    }

  /** Whether `f`, whose hidden parameters and lets are among `vs`, binds no witness or table; if
    * it does, it is a baseline version, and the keys of it the examined function requests are
    * [[needed]].
    */
  private def monomorphicOrNeeded(f: Fn, vs: List[Var]): Boolean =
    val generic = vs.exists(hidden)
    if generic && baselines(f.name) then need(f.name)
    !generic

  /** Whether a call of `g` may build what a fold's site removes: a derived `unfold` or `map`, or a
    * function whose body ends in calls and returns what the last binds, a call of such a `g`
    * ([[builder]], generic ones included).
    */
  private def producing(g: String, seen: Set[String]): Boolean =
    derivedKinds.get(g) match
      case Some((k, _)) => Set(Kind.Unfold, Kind.UnfoldN, Kind.UnfoldDone, Kind.Map)(k)
      case None         =>
        !seen(g) && fns.get(g).exists(b =>
          calls(b.body, counts(b.body)).exists((cs, _, y) =>
            cs.lastOption.exists {
              case (x, Rhs.Call(u, _, false)) => x == y && producing(u, seen + g)
              case _                          => false
            }
          )
        )

  /** A builder's body `e` as the lets of its calls, the lets among them that may run later, at
    * the fold (plain ones and closures used once, by `uses`, wherever they stand), and the variable
    * it returns: the calls are a builder's `unfold`, a transformer's `map`, or calls of other
    * builders and transformers ([[producer]] decides).
    */
  private def calls(e: Expr, uses: Map[String, Int]): Option[(List[(Var, Rhs)], List[(Var, Rhs)], Var)] =
    e match
      case Expr.Let(x, q: Rhs.Call, b) if !q.runtime => calls(b, uses).map((cs, ls, y) => ((x, q) :: cs, ls, y))
      case Expr.Let(x, q, b) if plain(q, closures = uses.get(x.name).contains(1)) =>
        calls(b, uses).map((cs, ls, y) => (cs, (x, q) :: ls, y))
      case Expr.Ret(y: Var) => Some((Nil, Nil, y))
      case _                => None

  /** A `Move`, `Prim` but a checked one, `Con` or `Field`, or with `closures` a closure: a let
    * without effects that cannot abort, so it may run later than written. An integer `Div` or `Rem`
    * that is not `Checked` had its divisor proved (`spec/effects.md` Rule E3.6.d), so it stays.
    */
  private def plain(rhs: Rhs, closures: Boolean): Boolean =
    rhs match
      case Rhs.Prim(_: PrimOp.Checked | PrimOp.Saturating(PrimOp.Div, _), _) => false
      case _: Rhs.Move | _: Rhs.Prim | _: Rhs.Con | _: Rhs.Field             => true
      case _: Rhs.Closure                                                    => closures
      case Rhs.If(_, t, f) => plainBranch(t, closures) && plainBranch(f, closures)
      case _               => false

  /** A branch of a plain conditional let: plain lets ending in a return, no calls or effects. */
  private def plainBranch(e: Expr, closures: Boolean): Boolean =
    e match
      case Expr.Let(_, q, b) => plain(q, closures) && plainBranch(b, closures)
      case Expr.Ret(_)       => true
      case _                 => false

  private def reads(rhs: Rhs, n: String): Boolean = Core.atoms(rhs).flatMap(Core.vars).exists(_.name == n)

  private def hidden(v: Var): Boolean = v.ctype == CType.Witness || v.ctype == CType.Table

  /** `a` as a function argument of a site: inlined if it is a closure built in view whose code loads its captures first.
    * `forAnalysis` keeps no fresh names: the may-panic analysis needs the closure's captures and body,
    * not a rewritten parameter list, and must not shift the names of later code.
    */
  private def bind(a: Atom, defs: Map[String, Rhs], own: CType, forAnalysis: Boolean = false): Bound =
    val closure = a match
      case v: Var => defs.get(v.name).collect { case Rhs.Closure(c, cs, _) => (c, cs) }
      case _      => None
    closure
      .flatMap((c, cs) =>
        fns.get(c).flatMap(code =>
          strip(code, cs.size).map((vs, body) =>
            val params =
              if forAnalysis then vs.zip(cs)
              else vs.zip(cs).map((v, x) => (if hidden(v) then v else copyOf(v)) -> x)
            Bound(a, Some((code, vs, body)), params, own)
          )
        )
      )
      .getOrElse(Bound(a, None, if forAnalysis then Nil else List(fresh("fn", CType.Boxed) -> a), own))

  /** The variables a closure's code loads its `n` captures into, and the body after the loads. */
  private def strip(code: Fn, n: Int): Option[(List[Var], Expr)] =
    def go(e: Expr, left: Int, got: List[Var]): Option[(List[Var], Expr)] =
      e match
        case _ if left == 0 => Option.when(!e.freeVars.contains(code.params.head))((got.reverse, e))
        case Expr.Let(c, Rhs.Field(env, _, _), b) if env == code.params.head => go(b, left - 1, c :: got)
        case _                                                               => None
    code.params.headOption.flatMap(_ => go(code.body, n, Nil))

  /** Whether the producer `p`, its builder's inlined lets, its step or a `map` function may
    * reach a language panic, through known callbacks and transitive calls (`spec/type_system.md`
    * Rule 7.4.b.1, condition 4): unknown callbacks and dispatch are possibly panicking.
    */
  private def panics(p: Producer, all: Map[String, Rhs]): Boolean =
    val run = Panics.Run(fns.toMap)
    val st = bind(p.step, all, CType.Boxed, forAnalysis = true)
    val stages = p.maps.map((g, _) => bind(g, all, CType.Boxed, forAnalysis = true))
    p.prefix.exists((_, rhs) => run.rhsMayPanic(rhs, Map.empty, all)) ||
    (st :: stages).exists(b => !panicFree(b, all, run))

  private def panicFree(b: Bound, all: Map[String, Rhs], run: Panics.Run): Boolean =
    (b.code, b.arg) match
      case (Some((_, vs, body)), _) =>
        val captures = vs.zip(b.params.map(_._2)).map((v, a) => v.name -> Panics.opaque(run.resolve(a, all))).toMap
        !run.closureMayPanic(body, captures)
      case (None, v: Var) =>
        run.resolve(v, all) match
          case Panics.FnVal(code, caps) => !run.closureCallMayPanic(code, caps)
          case _                        => false
      case _ => false

  /** Condition 3 of [[Fusion]]. */
  private def pure(b: Bound): Boolean =
    (b.code, b.arg) match
      case (Some((code, _, _)), _) => pureCode(code.name)
      case (None, v: Var)          =>
        types.get(v.name).exists {
          case Type.ArrowType(_, _, fx) => fx.effects.isEmpty
          case _                        => false
        }
      case _ => false

  /** `f` with site `s` fused: the loop gets the witnesses and tables `f` has, and the captures. */
  private def rewrite(f: Fn, s: Site): Option[Fn] =
    def loaded(e: Expr): List[Var] =
      e match
        case Expr.Let(x, _: Rhs.Field, b) => x :: loaded(b)
        case _                            => Nil
    val witnesses = (f.params ++ loaded(f.body)).filter(hidden).map(v => v -> (v: Atom))
    val leafCaps = s.endLeaf.toList.flatMap(_._2).flatMap(Core.vars).distinctBy(_.name).map(v => v -> (v: Atom))
    val caps = (witnesses ++ leafCaps ++ s.bounds.flatMap(_.params)).distinctBy(_._1.name)
    def hoistSafe(call: Rhs): Boolean =
      if !crossesLeave(f.body, s) then true
      else
        val read = Core.atoms(call).flatMap(Core.vars).map(_.name).toSet ++
          s.prefix.flatMap((_, rhs) =>
            (Core.atoms(rhs) ++ Core.branches(rhs).flatMap(Core.operands)).flatMap(Core.vars)
          )
            .map(_.name)
        betweenVars(f.body, s).intersect(read).isEmpty
    loops(s, caps).filter(hoistSafe).map(call => f.copy(body = edit(f.body, s, call)))

  /** Variables bound by non-dropped lets strictly between the producer let and the fold let. */
  private def betweenVars(e: Expr, s: Site): Set[String] =
    def go(cur: Expr, seen: Boolean, acc: Set[String]): Set[String] =
      cur match
        case Expr.Let(x, _, b) =>
          if x == s.fold then acc
          else if seen && !s.dropped(x.name) then go(b, seen, acc + x.name)
          else go(b, seen || x.name == s.unfolded, acc)
        case Expr.Dup(_, b)  => go(b, seen, acc)
        case Expr.Drop(_, b) => go(b, seen, acc)
        case _               => acc
    go(e, false, Set.empty)

  /** Whether a handler bracket leaves after the producer let and before the fold let: the fused call must stay
    * inside that bracket so the effect-polymorphic producer keeps its handlers.
    */
  private def crossesLeave(e: Expr, s: Site): Boolean =
    def leave(rhs: Rhs): Boolean = rhs match
      case Rhs.Call("fx_ev_leave", _, _) => true
      case _                             => false
    def go(cur: Expr, seen: Boolean): Boolean =
      cur match
        case Expr.Let(x, rhs, b) =>
          if x == s.fold then false
          else if seen && leave(rhs) then true
          else go(b, seen || x.name == s.unfolded)
        case Expr.Dup(_, b)  => go(b, seen)
        case Expr.Drop(_, b) => go(b, seen)
        case _               => false
    go(e, false)

  /** `e` without the lets of `s.dropped`, and with the fold bound to `call` after the builder's lets. Where a
    * bracket ends between the producer and fold, `call` is bound at the producer's place instead, inside it.
    */
  private def edit(e: Expr, s: Site, call: Rhs): Expr =
    val inside = crossesLeave(e, s)
    def withPrefix(x: Var, next: Expr): Expr =
      s.prefix.foldRight(Expr.Let(x, call, next): Expr)((l, acc) => Expr.Let(l._1, l._2, acc))
    def go(cur: Expr, placed: Boolean): Expr =
      cur match
        case Expr.Let(x, _, b) if s.dropped(x.name) && inside && !placed && x.name == s.unfolded =>
          withPrefix(s.fold, go(b, true))
        case Expr.Let(x, _, b) if s.dropped(x.name) => go(b, placed)
        case Expr.Let(x, _, b) if x == s.fold       =>
          if placed then go(b, true) else withPrefix(x, go(b, false))
        case Expr.Let(x, rhs, b) => Expr.Let(x, rhs.mapBranches(go(_, placed)), go(b, placed))
        case _                   => cur
    go(e, false)

  /** The fused functions of `s`, registered if their bodies need nothing beyond their parameters,
    * and the call of the first.
    */
  private def loops(s: Site, caps: List[(Var, Atom)]): Option[Rhs] =
    val seedOf = s.step.code.fold(s.seed)(_._1.params(1))
    val (name, seed, acc) = (s"fused.${ids.next()}", like("seed", s.seedC, seedOf), like("acc", s.rt, s.fold))
    def callNext(to: String, ps: List[(Var, Atom)], next: Map[Var, Atom]): Rhs.Call =
      Rhs.Call(to, ps.map((p, _) => next.getOrElse(p, p)), runtime = false)
    def again(to: String, ps: List[(Var, Atom)])(next: Map[Var, Atom]): Expr =
      result(callNext(to, ps, next), s.rt)
    val u64 = CType.Int(64, signed = false)
    val one = Atom.IntC(1, u64)
    val limParam = s.bound.map((lim, _) => fresh("lim", u64) -> lim)
    val endParam = Option.when(s.endLeaf.isEmpty)(s.bound.map(_._2)).flatten.map(e => like("end", e.tpe, e) -> e)
    val emptyEndTag = s.endLeaf.map(_._1).getOrElse(emptyTag(s.data))
    val boundParams = limParam.toList ++ endParam.toList
    def nextMap(rem: Option[Var], updates: (Var, Atom)*): Map[Var, Atom] =
      limParam.map(_._1).zip(rem).toMap ++ updates
    def guarded(onZero: => Expr)(stepBody: Option[Var] => Expr): Expr =
      limParam match
        case None           => stepBody(None)
        case Some((lim, _)) =>
          val rem = fresh("rem", u64)
          depthGuard(lim, rem, onZero, stepBody(Some(rem)), s.rt)

    /** Build the optional `.end` helper function for a non-empty `unfoldN` end value. */
    def withEnd(onEmpty: => Expr, extra: List[(Var, Atom)])(
        branch: (String, List[(Var, Atom)], Var, Int, List[Atom]) => Expr
    ): (List[(String, List[(Var, Atom)], Expr)], () => Expr) =
      endParam match
        case None            => (Nil, () => onEmpty)
        case Some((endV, _)) =>
          val endFn = s"$name.end"
          val endXs = like("end", endV.ctype, endV)
          val endPs = (endXs -> endV) :: extra ++ caps
          val branches = perVariant(s.data, s.args, endXs, Span.NoSpan)((tag, ls) =>
            branch(endFn, endPs, endXs, tag, ls.map(_._2))
          )
          val init = (endXs -> (endV: Atom)) :: extra
          (List((endFn, endPs, switch(endXs, branches, s.rt))), () => again(endFn, endPs)(init.toMap))

    /** One layer of the step in the loop with parameters `ps`, which a skipped level only gives the next seed. */
    def turn(ps: List[(Var, Atom)], rem: Option[Var])(on: (Int, List[Atom]) => Expr): Expr =
      layer(s, seed, x => again(name, ps)(nextMap(rem, seed -> x)))(on)
    val parts = s.kind match
      case Kind.FoldLeft =>
        val ps = boundParams ++ ((seed -> s.seed) :: (acc -> s.init) :: caps)
        def stepFold(tag: Int, fs: List[Atom], curAcc: Var, cont: (Atom, Atom) => Expr): Expr =
          val rec = recursiveField(s.data, tag)
          if rec < 0 then Expr.Ret(curAcc)
          else
            staged(s.stages, fs(1 - rec), s.rt) { y =>
              apply(s.consumer.head, List(curAcc, y), s.rt)(value(_)(v => cont(fs(rec), v)))
            }
        val endAcc = like("acc", s.rt, s.fold)
        val (endParts, onZero) = withEnd(Expr.Ret(acc), List(endAcc -> acc))((ef, eps, ex, tag, fs) =>
          stepFold(tag, fs, endAcc, (nextXs, v) => again(ef, eps)(Map(ex -> nextXs, endAcc -> v)))
        )
        val body = guarded(onZero())(rem =>
          turn(ps, rem)((tag, fs) =>
            stepFold(tag, fs, acc, (nextS, v) => again(name, ps)(nextMap(rem, seed -> nextS, acc -> v)))
          )
        )
        (name, ps, body) :: endParts
      case _ if linear(s.data) =>
        val (n, m, up) = (fresh("n", u64), fresh("n", u64), s"$name.up")
        val rec = symbols.variantsOf(s.data).toList.indices.find(recursiveField(s.data, _) >= 0).getOrElse(0)
        val (downs, ups) =
          (boundParams ++ ((seed -> s.seed) :: (n -> Atom.IntC(0, u64)) :: caps), (m -> m) :: (acc -> acc) :: caps)

        /** The callback of variant `tag` on `args`, then `up` with `count` layers left. */
        def upward(tag: Int, args: List[Atom], count: Atom) =
          apply(s.consumer(tag), args, s.rt)(value(_)(v => again(up, ups)(Map(m -> count, acc -> v))))
        def stepDown(tag: Int, fs: List[Atom], count: Var, cont: (Atom, Atom) => Expr): Expr =
          if tag == rec then bound(Rhs.Prim(PrimOp.Add, List(count, one)), u64)(k => cont(fs.head, k))
          else upward(tag, fs, count)
        val endN = fresh("n", u64)
        val (endParts, onZero) = withEnd(upward(emptyEndTag, Nil, n), List(endN -> n))((ef, eps, ex, tag, fs) =>
          stepDown(tag, fs, endN, (nextXs, k) => again(ef, eps)(Map(ex -> nextXs, endN -> k)))
        )
        val down = guarded(onZero())(rem =>
          turn(downs, rem)((tag, fs) =>
            stepDown(tag, fs, n, (nextS, k) => again(name, downs)(nextMap(rem, seed -> nextS, n -> k)))
          )
        )
        val more = bound(Rhs.Prim(PrimOp.Sub, List(m, one)), u64)(upward(rec, List(acc), _))
        val finished = bound(Rhs.Prim(PrimOp.Eq, List(m, Atom.IntC(0, u64))), CType.Bool)(z =>
          result(Rhs.If(z, Expr.Ret(acc), more), s.rt)
        )
        List((name, downs, down), (up, ups, finished)) ++ endParts
      case _ =>
        val ps = boundParams ++ ((seed -> s.seed) :: caps)
        val self = declaredSelf(s.data)
        val lone = s.kind == Kind.Unfold || s.kind == Kind.UnfoldN
        val node = Type.TypeRef(s.data, s.args)
        def foldBranch(tag: Int, fs: List[Atom], child: Atom => K => Expr): Expr =
          val declared = fs.zip(declaredFields(s.data)(tag))
          def go(rest: List[(Atom, Type)], done: List[Atom]): Expr =
            rest match
              case Nil if lone =>
                val r = typed(fresh("r", s.rt), node, Span.NoSpan)
                Expr.Let(r, Rhs.Con(tag, done.reverse), Expr.Ret(r))
              case Nil                 => apply(s.consumer(tag), done.reverse, s.rt)(value(_)(Expr.Ret(_)))
              case (a, `self`) :: more => child(a)(r => go(more, r :: done))
              case (a, _) :: more      => go(more, a :: done)
          if lone && !s.holeless then
            nodeFirst(
              tag,
              declared.map((a, d) => if d == self then Right(child(a)) else Left(a)),
              node
            )
          else go(declared, Nil)
        def zeroBranch: Expr = s.endLeaf match
          case Some((tag, args)) => apply(s.consumer(tag), args, s.rt)(value(_)(Expr.Ret(_)))
          case None              => apply(s.consumer(emptyEndTag), Nil, s.rt)(value(_)(Expr.Ret(_)))
        val (endParts, onZero) =
          if s.kind == Kind.UnfoldN then
            (Nil, () => Expr.Ret(endParam.fold[Atom](Atom.UnitC)(_._1)))
          else if s.kind == Kind.Unfold then (Nil, () => Expr.Ret(Atom.UnitC))
          else
            withEnd(zeroBranch, Nil)((ef, eps, ex, tag, fs) =>
              foldBranch(tag, fs, a => bound(callNext(ef, eps, Map(ex -> a)), s.rt))
            )
        val stepCase = (rem: Option[Var]) =>
          turn(ps, rem)((tag, fs) =>
            foldBranch(tag, fs, a => bound(callNext(name, ps, nextMap(rem, seed -> a)), s.rt))
          )
        (name, ps, guarded(onZero())(stepCase)) :: endParts
    Option.when(parts.forall((_, ps, body) => (body.freeVars -- ps.map(_._1)).isEmpty)) {
      parts.foreach((n, ps, body) => fns(n) = Fn(n, ps.map(_._1), s.rt, body))
      if s.args.forall(typeParamsIn(_).isEmpty) && s.kind == Kind.FoldLeft then
        mandatoryDerived ++= parts.map(_._1)
      val codes = s.bounds.flatMap(_.code).map(_._1.name)
      codes.foreach(c => inlinedInto(c) = inlinedInto(c) ++ parts.map(_._1))
      Rhs.Call(name, parts.head._2.map(_._2), runtime = false)
    }

  /** One layer of `s`'s step from `seed`, its variant and fields handed to `on`: the fields of the
    * constructor an inlined step returns, else those loaded from the layer it returns; or the next seed, to `skip`.
    */
  private def layer(s: Site, seed: Var, skip: Atom => Expr)(on: (Int, List[Atom]) => Expr): Expr =
    apply(s.step, List(seed), s.rt) {
      case Expr.Let(_, Rhs.Con(tag, List(x)), _) if tag == skipTag(s.data) => skip(x)
      case Expr.Let(_, Rhs.Con(tag, fs), _)                                => on(tag, fs)
      case t                                                               =>
        value(t) {
          case v: Var =>
            val variants =
              perVariant(s.data, s.args, v, Span.NoSpan, Some(s.seedC))((tag, ls) => on(tag, ls.map(_._2)))
            switch(v, variants ++ Option.when(s.skips)(skipped(s.data, v, s.seedC, skip)), s.rt)
          case _ => t
        }
    }

  /** The `map` stages applied to `x` in order, the last result handed to `k`. */
  private def staged(stages: List[Bound], x: Atom, rt: CType)(k: Atom => Expr): Expr =
    stages match
      case Nil       => k(x)
      case g :: rest => apply(g, List(x), rt)(value(_)(staged(rest, _, rt)(k)))

  /** `b` applied to `args`, each result handed to `k` as the expression that returns it, at each
    * tail of an inlined body; `rt` is the type of what `k` builds.
    */
  private def apply(b: Bound, args: List[Atom], rt: CType)(k: Expr => Expr): Expr =
    b.code match
      case None =>
        val v = fresh("v", b.own)
        Expr.Let(v, Rhs.CallClosure(b.params.head._1, args), k(Expr.Ret(v)))
      case Some((code, captured, body)) =>
        val moved = code.params.tail.zip(args).map { (p, a) =>
          if p.ctype == a.tpe then (p, a, None) else { val q = copyOf(p); (p, q, Some(q -> a)) }
        }
        val sub = captured.zip(b.params.map(_._1)).toMap ++ moved.map((p, a, _) => p -> a)
        moved.flatMap(_._3).foldRight(tails(rename(body, sub), code.ret, rt)(k))((qa, e) =>
          Expr.Let(qa._1, Rhs.Move(qa._2), e)
        )

  /** `e` with `k` applied to each tail, a `Ret` or a constructor returned at once; a unit returned
    * where `own` is not unit is dead code after an abort and stays.
    */
  private def tails(e: Expr, own: CType, rt: CType)(k: Expr => Expr): Expr =
    e match
      case Expr.Ret(Atom.UnitC) if own != CType.Unit                             => e
      case Expr.Ret(_)                                                           => k(e)
      case Expr.Let(x, _: Rhs.Con, Expr.Ret(y)) if y == x                        => k(e)
      case Expr.Let(x, rhs @ (_: Rhs.If | _: Rhs.Switch), Expr.Ret(y)) if y == x =>
        val res = fresh("res", rt)
        Expr.Let(res, rhs.mapBranches(tails(_, own, rt)(k)), Expr.Ret(res))
      case Expr.Let(x, rhs, b) => Expr.Let(x, rhs, tails(b, own, rt)(k))
      case _                   => e

  /** `k` of the value the tail `t` returns. */
  private def value(t: Expr)(k: Atom => Expr): Expr =
    t match
      case Expr.Let(x, rhs, _) => Expr.Let(x, rhs, k(x))
      case Expr.Ret(a)         => k(a)
      case _                   => t

  /** `e` with `sub` applied and every variable it binds renamed, but witnesses and tables. */
  private[backend] def rename(e: Expr, sub: Map[Var, Atom]): Expr =
    def at(a: Atom): Atom =
      a match
        case v: Var               => sub.getOrElse(v, v)
        case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(at))
        case _                    => a
    e match
      case Expr.Let(x, rhs, b) =>
        val y = if hidden(x) then x else copyOf(x)
        if unprovedUnfolds(x.name) then unprovedUnfolds += y.name
        Expr.Let(y, rhs.mapAtoms(at).mapBranches(rename(_, sub)), rename(b, sub + (x -> y)))
      case Expr.Ret(a) => Expr.Ret(at(a))
      case _           => e

  /** A fresh variable of Core type `t` with the typer type of `from`, if it has one: what makes its
    * cell a candidate for reuse (`Demands`).
    */
  private def like(base: String, t: CType, from: Atom): Var =
    val y = fresh(base, t)
    Core.vars(from).headOption.flatMap(v => types.get(v.name)).foreach(types(y.name) = _)
    y

  /** A fresh variable like `x`, with its type and span. */
  private def copyOf(x: Var): Var =
    val y = fresh(x.name.takeWhile(_ != '.'), x.ctype)
    types.get(x.name).foreach(types(y.name) = _)
    spans.get(x.name).foreach(spans(y.name) = _)
    if yieldClosures(x.name) then yieldClosures += y.name
    if yieldTables(x.name) then yieldTables += y.name
    y

object Fusion:

  /** Whether variant `tag` of `declared` has no field that is `self` or mentions `data`. */
  private[backend] def leafVariant(declared: List[List[Type]], self: Type, data: SymbolId, tag: Int): Boolean =
    declared.lift(tag).exists(fs => !fs.exists(t => t == self || t.refersTo(data)))

  /** Whether `callee`, called from `caller`, is a fused loop other than `caller` itself. */
  def loop(callee: String, caller: String): Boolean = callee.startsWith("fused.") && callee != caller

  /** The derived members fusion recognises. */
  enum Kind:
    case Unfold, UnfoldN, UnfoldDone, Map, FoldLeft, Fold
