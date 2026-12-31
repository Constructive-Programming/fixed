package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.VarType

/** Rule 7.4.i: termination of a derived `unfold`.
  *
  * An `unfold` whose step is proved to terminate adds no traversal-induced `Diverge` (any effects
  * performed by the step itself, including `Diverge`, still pass through per Rule E5.5.a). An
  * `unfold` whose termination is not established performs `Diverge`.
  *
  * Two shapes are proved without an explicit measure:
  *   1. **A counter**: the seed is, or holds in a single-variant wrapper / tuple, a bounded integer
  *      that every recursive seed moves strictly toward a bound by a non-zero constant without
  *      wraparound, and every path reaching a recursive seed has a guard ensuring the bound has
  *      not been reached or passed; or that the guard itself compares with the new one (`p < i`).
  *   2. **A structure**: every recursive seed is a strict sub-value of the step's seed parameter
  *      (bound by matching the seed or a sub-value of it).
  *
  * A step whose layer constructor has no recursive positions (e.g. a non-recursive data type or a
  * variant with no `Self` field) terminates in one step.
  */
object UnfoldTermination:

  /** Whether `call` (`D.unfold(seed, step)`) is proved to terminate. */
  def proved(s: TyperState, data: SymbolId, call: Trees.StaticCall): Boolean =
    val args = call.args.getOrElse(Nil)
    if args.size != 2 then false
    else checkStepExpr(s, data, args.head, args(1))

  private def checkStepExpr(s: TyperState, data: SymbolId, seedArg: Tree, stepExpr: Tree): Boolean =
    stepExpr match
      case Trees.Ascribed(inner, _, _) => checkStepExpr(s, data, seedArg, inner)
      case Trees.IfExpr(_, a, b, _)    => checkStepExpr(s, data, seedArg, a) && checkStepExpr(s, data, seedArg, b)
      case step: Trees.LambdaExpr if step.params.size == 1 =>
        val seedParam = step.params.head.name
        val seedTy = s.typeOf(step.params.head).orElse(s.typeOf(seedArg))
        checkStep(s, data, seedParam, seedTy, step.body)
      case _ => false

  /** Check `call` (`D.unfold(...)`) and perform `Diverge` if termination is not established. */
  def check(s: TyperState, data: SymbolId, call: Trees.StaticCall): TyperState =
    if proved(s, data, call) then s
    else
      val recorded = s.copy(types = s.types.resolved(call, Resolution.UnprovedUnfold))
      Effects.perform(recorded, Effects.diverge(s), call.span)

  /** A condition captured with the lexical environment in force where the condition was evaluated,
    * so later shadowing of names cannot alter what the condition referred to.
    */
  final private case class Cond(expr: Tree, env: Map[String, LocalInfo])

  /** One recursive seed occurrence in a step body, with the branch conditions that hold there and
    * the local bindings in scope.
    */
  final private case class RecSite(
      expr: Tree,
      conds: List[Cond],
      locals: Map[String, LocalInfo]
  )

  final private case class WalkCtx(
      s: TyperState,
      data: SymbolId,
      conds: List[Cond],
      locals: Map[String, LocalInfo]
  ):
    def withCond(c: Tree): WalkCtx = copy(conds = Cond(c, locals) :: conds)
    def withLocals(ls: Map[String, LocalInfo]): WalkCtx = copy(locals = ls)

  /** Lexical binding info for a name inside the step body. `Alias` captures the lexical environment
    * in force at the `let` binding site, so re-binding a name later never alters an earlier alias.
    */
  private enum LocalInfo:
    case StrictSub
    case SeedField(path: List[Int])
    case Alias(expr: Tree, env: Map[String, LocalInfo])
    case Build
    case Other

  /** Analyze `body` of `(seedParam) -> body` for `data.unfold`. */
  private def checkStep(
      s: TyperState,
      data: SymbolId,
      seedParam: String,
      seedTy: Option[Type],
      body: Tree
  ): Boolean =
    ends(s, seedTy, collectSites(body, WalkCtx(s, data, Nil, Map(seedParam -> LocalInfo.SeedField(Nil)))))

  private def ends(s: TyperState, seedTy: Option[Type], sites: Option[List[RecSite]]): Boolean =
    sites match
      case None        => false
      case Some(Nil)   => true
      case Some(found) => structural(s, found) || counter(s, seedTy, found)

  /** Whether a plain `unfold` ([[Unfolding]]) of `seedArg` is proved to terminate: every use of `build` in `step` is a
    * call, wherever it stands, and the seeds of all of them shrink as those of a layered step do.
    */
  def plain(s: TyperState, seedArg: Tree, step: Tree): Boolean =
    step match
      case Trees.IfExpr(_, a, b, _)                     => plain(s, seedArg, a) && plain(s, seedArg, b)
      case Trees.LambdaExpr(List(seed, build), body, _) =>
        val at = Map(seed.name -> LocalInfo.SeedField(Nil), build.name -> LocalInfo.Build)
        val seedTy = s.typeOf(seed).orElse(s.typeOf(seedArg))
        ends(s, seedTy, seeds(body, WalkCtx(s, SymbolId(-1), Nil, at)))
      case _ => false

  /** The seed of each call of `build` in `t`; `None` where `build` is used otherwise. */
  private def seeds(t: Tree, w: WalkCtx): Option[List[RecSite]] =
    def builds(f: Tree) = f match
      case Trees.Ident(n, _) => w.locals.get(n).contains(LocalInfo.Build)
      case _                 => false
    def hiding(names: Iterable[String]) = w.withLocals(w.locals ++ names.map(_ -> LocalInfo.Other))
    def next(seed: Tree) = seeds(seed, w).map(RecSite(seed, w.conds, w.locals) :: _)
    def every(ts: List[Tree], in: WalkCtx) = all(ts.map(seeds(_, in)))
    t match
      case f if builds(f)                          => None
      case Trees.Apply(f, List(e), _) if builds(f) => next(e)
      case Trees.Pipe(e, f, _) if builds(f)        => next(e)
      case i: Trees.IfExpr                         => all(List(seeds(i.cond, w), bothBranches(i, w)(seeds)))
      case Trees.MatchExpr(on, cases, _)           =>
        val info = infoOf(w.s, on, w.locals)
        all(seeds(on, w) :: cases.map { c =>
          val in = w.withLocals(bindPattern(w.s, c.pattern, info, w.locals))
          all(List(every(c.guard.toList, in), seeds(c.body, c.guard.fold(in)(in.withCond))))
        })
      case Trees.Block(stmts, _)    => inOrder(stmts, w)
      case Trees.DoExpr(stmts, _)   => inOrder(stmts, w)
      case l: Trees.LambdaExpr      => every(List(l.body), hiding(l.params.map(_.name)))
      case f: Trees.FnLike          => every(f.body.toList, hiding(f.params.map(_.name)))
      case o: Trees.OperationClause => every(Trees.children(o), hiding(o.params.flatMap(Patterns.binders)))
      case r: Trees.ReturnClause    => every(Trees.children(r), hiding(Patterns.binders(r.param)))
      case other                    => every(Trees.children(other), w)

  /** The seeds in statements in order, each `let` known to those after it. */
  private def inOrder(stmts: List[Tree], w: WalkCtx): Option[List[RecSite]] =
    val (_, found) = stmts.foldLeft((w, List.empty[Option[List[RecSite]]])) { case ((in, before), stmt) =>
      (after(stmt, in), seeds(stmt, in) :: before)
    }
    all(found.reverse)

  /** `w` for the statements after `stmt`: what it binds is known. */
  private def after(stmt: Tree, w: WalkCtx): WalkCtx =
    w.withLocals(stmt match
      case l: Trees.LetExpr => bindPattern(w.s, l.pattern, infoOf(w.s, l.init, w.locals), w.locals)
      case b: Trees.DoBind  => bindPattern(w.s, b.pattern, LocalInfo.Other, w.locals)
      case f: Trees.FnDecl  => w.locals.updated(f.name, LocalInfo.Other)
      case _                => w.locals)

  private def all(found: List[Option[List[RecSite]]]): Option[List[RecSite]] =
    Option.when(found.forall(_.isDefined))(found.flatten.flatten)

  /** Collect every recursive-seed expression returned by `t` in layer position. Returns `None` if an
    * opaque/unanalysable expression could produce arbitrary recursive seeds.
    */
  private def collectSites(t: Tree, w: WalkCtx): Option[List[RecSite]] =
    t match
      case Trees.Ascribed(inner, _, _)      => collectSites(inner, w)
      case Trees.Block(stmts, _)            => collectBlock(stmts, w)
      case Trees.DoExpr(stmts, _)           => collectBlock(stmts, w)
      case ifE: Trees.IfExpr                => bothBranches(ifE, w)(collectSites)
      case Trees.MatchExpr(scrut, cases, _) =>
        val scrutInfo = infoOf(w.s, scrut, w.locals)
        cases.foldLeft(Option(List.empty[RecSite])) { (accOpt, c) =>
          for
            acc <- accOpt
            bound = bindPattern(w.s, c.pattern, scrutInfo, w.locals)
            w1 = c.guard.fold(w.withLocals(bound))(g => w.withLocals(bound).withCond(g))
            bodySites <- collectSites(c.body, w1)
          yield acc ++ bodySites
        }
      case Trees.StaticCall(_, Unfolding.skip, Some(List(seed)), _)   => Some(List(RecSite(seed, w.conds, w.locals)))
      case Trees.StaticCall(_, Unfolding.done, _, _)                  => Some(Nil)
      case sc: Trees.StaticCall if isDataConstructor(w.s, sc, w.data) =>
        w.s.symbols.variantsOf(w.data).find(_.name == sc.method) match
          case Some(v) =>
            val declared = w.s.symbols.fieldsOf(v.id).map(_.info).toList
            val args = sc.args.getOrElse(Nil)
            if args.size != declared.size then None
            else
              declared.zip(args).foldLeft(Option(List.empty[RecSite])) { case (accOpt, (ft, arg)) =>
                for
                  acc <- accOpt
                  more <- extractRecSeeds(ft, arg, w)
                yield acc ++ more
              }
          case None => None
      case _ =>
        if w.s.typeOf(t).contains(Type.NeverType) then Some(Nil) else None

  /** Verify `sc` actually constructs a variant of `expectedData` (not a same-named variant of a
    * different type or a static method).
    */
  private[typer] def isDataConstructor(s: TyperState, sc: Trees.StaticCall, expectedData: SymbolId): Boolean =
    s.typeOf(sc).exists {
      case Type.Layer(d, _, _) => d == expectedData
      case Type.TypeRef(d, _)  => d == expectedData
      case _                   => false
    }

  private def bothBranches(ifE: Trees.IfExpr, w: WalkCtx)(
      walk: (Tree, WalkCtx) => Option[List[RecSite]]
  ): Option[List[RecSite]] =
    val neg = Trees.UnaryOp(Trees.UnaryOperator.Not, ifE.cond, ifE.cond.span)
    for
      la <- walk(ifE.thenBranch, w.withCond(ifE.cond))
      lb <- walk(ifE.elseBranch, w.withCond(neg))
    yield la ++ lb

  private def collectBlock(stmts: List[Tree], w: WalkCtx): Option[List[RecSite]] =
    stmts match
      case Nil          => Some(Nil)
      case List(last)   => collectSites(last, w)
      case stmt :: rest => collectBlock(rest, after(stmt, w))

  /** Extract recursive seed expressions from `arg` matching declared field type `ft` of `w.data`. */
  private def extractRecSeeds(ft: Type, arg: Tree, w: WalkCtx): Option[List[RecSite]] =
    if ft == Members.declaredSelf(w.s.symbols, w.data) then Some(List(RecSite(arg, w.conds, w.locals)))
    else
      Members.through(w.s.symbols, ft) match
        case None           => Some(Nil)
        case Some((f, fAs)) =>
          val innerFt = fAs.last
          if !mentionsSelf(w.s, w.data, innerFt) then Some(Nil)
          else extractThrough(f, innerFt, arg, w)

  private def mentionsSelf(s: TyperState, data: SymbolId, t: Type): Boolean =
    if t == Members.declaredSelf(s.symbols, data) then true
    else Members.through(s.symbols, t).exists((_, as) => mentionsSelf(s, data, as.last))

  /** Extract recursive seed expressions inside a functor container `container` (e.g., `List`,
    * `Maybe`, `Pair`). Only statically visible container literals / constructors are unpacked;
    * opaque expressions (such as a callback returning `List of S`) return `None`.
    */
  private def extractThrough(container: SymbolId, innerFt: Type, arg: Tree, w: WalkCtx): Option[List[RecSite]] =
    arg match
      case Trees.Ascribed(inner, _, _) => extractThrough(container, innerFt, inner, w)
      case Trees.ListExpr(elems, _) if w.s.symbols.prelude.get("List").contains(container) =>
        elems.foldLeft(Option(List.empty[RecSite])) { (accOpt, e) =>
          for
            acc <- accOpt
            more <- extractRecSeeds(innerFt, e, w)
          yield acc ++ more
        }
      case ifE: Trees.IfExpr => bothBranches(ifE, w)(extractThrough(container, innerFt, _, _))
      case sc: Trees.StaticCall if isDataConstructor(w.s, sc, container) =>
        w.s.symbols.variantsOf(container).find(_.name == sc.method) match
          case Some(v) =>
            val cFields = w.s.symbols.fieldsOf(v.id).map(_.info).toList
            val cParams = w.s.symbols.typeParamsOf(container)
            val lastParam = cParams.lastOption.map(Type.TypeRef(_, Nil))
            val cArgs = sc.args.getOrElse(Nil)
            if cArgs.size != cFields.size then None
            else
              cFields.zip(cArgs).foldLeft(Option(List.empty[RecSite])) { case (accOpt, (cf, ca)) =>
                for
                  acc <- accOpt
                  more <-
                    if lastParam.contains(cf) then extractRecSeeds(innerFt, ca, w)
                    else if cf == Members.declaredSelf(w.s.symbols, container) then
                      extractThrough(container, innerFt, ca, w)
                    else Some(Nil)
                yield acc ++ more
              }
          case None => None
      case _ =>
        if w.s.typeOf(arg).contains(Type.NeverType) then Some(Nil) else None

  private def infoOf(s: TyperState, t: Tree, locals: Map[String, LocalInfo]): LocalInfo =
    t match
      case Trees.Ascribed(inner, _, _) => infoOf(s, inner, locals)
      case Trees.Ident(n, _)           => locals.getOrElse(n, LocalInfo.Other)
      case other                       => readInfo(s, other, locals).getOrElse(LocalInfo.Alias(other, locals))

  /** What the field that `t` reads is, where `t` reads one of a part of the seed: what a pattern there would bind. Only
    * single-variant data has fields that are read by name.
    */
  private def readInfo(s: TyperState, t: Tree, locals: Map[String, LocalInfo]): Option[LocalInfo] =
    t match
      case read: Trees.MethodCall if read.args.forall(_.isEmpty) =>
        s.types.resolution(read).collect { case Resolution.Field(_, i) => i }.flatMap(i =>
          deref(s, read.receiver, locals)._2.map(fieldInfo(_, keepPath = true)(i))
        )
      case _ => None

  /** Bind pattern variables given the scrutinee's `LocalInfo`. */
  private def fieldInfo(scrut: LocalInfo, keepPath: Boolean)(i: Int): LocalInfo =
    scrut match
      case LocalInfo.SeedField(path) if keepPath        => LocalInfo.SeedField(path :+ i)
      case LocalInfo.SeedField(_) | LocalInfo.StrictSub => LocalInfo.StrictSub
      case _                                            => LocalInfo.Other

  private def bindFields(
      s: TyperState,
      ps: List[Tree],
      scrut: LocalInfo,
      keepPath: Boolean,
      locals: Map[String, LocalInfo]
  ): Map[String, LocalInfo] =
    ps.zipWithIndex.foldLeft(locals) { case (acc, (p, i)) => bindPattern(s, p, fieldInfo(scrut, keepPath)(i), acc) }

  private def bindPattern(
      s: TyperState,
      pat: Tree,
      scrut: LocalInfo,
      locals: Map[String, LocalInfo]
  ): Map[String, LocalInfo] =
    pat match
      case Trees.BinderPat(n, _)             => locals.updated(n, scrut)
      case Trees.TuplePat(es, _)             => bindFields(s, es, scrut, true, locals)
      case Trees.DataVariantPat(_, _, fs, _) =>
        val singleVariant = s.typeOf(pat).exists {
          case Type.TypeRef(d, _) if s.symbols(d).kind == SymKind.Data => s.symbols.variantsOf(d).size == 1
          case _                                                       => false
        }
        bindFields(s, fs.getOrElse(Nil), scrut, singleVariant, locals)
      case Trees.StructDestructurePat(_, fs, _, _) =>
        fs.foldLeft(locals) { case (acc, (_, subPat)) => bindPattern(s, subPat, LocalInfo.Other, acc) }
      case Trees.OrPat(l, r, _) =>
        val ml = bindPattern(s, l, scrut, locals)
        val mr = bindPattern(s, r, scrut, locals)
        (ml.keySet ++ mr.keySet).map { k =>
          val vl = ml.getOrElse(k, LocalInfo.Other)
          val vr = mr.getOrElse(k, LocalInfo.Other)
          k -> (if vl == vr then vl else LocalInfo.Other)
        }.toMap
      case _ => locals

  /** Shape 2: every recursive seed is a strict sub-value of the step's seed parameter. */
  private def structural(s: TyperState, sites: List[RecSite]): Boolean =
    sites.forall(site => hasInfo(s, site.expr, site.locals, LocalInfo.StrictSub))

  /** Unwrap ascriptions and local aliases, and follow the read of a field, switching to each alias's
    * defining lexical environment.
    */
  @annotation.tailrec
  private def deref(
      s: TyperState,
      t: Tree,
      locals: Map[String, LocalInfo]
  ): (Tree, Option[LocalInfo], Map[String, LocalInfo]) =
    t match
      case Trees.Ascribed(inner, _, _) => deref(s, inner, locals)
      case Trees.Ident(n, _)           =>
        locals.get(n) match
          case Some(LocalInfo.Alias(e, defEnv)) => deref(s, e, defEnv)
          case other                            => (t, other, locals)
      case other => (other, readInfo(s, other, locals), locals)

  private def hasInfo(s: TyperState, t: Tree, locals: Map[String, LocalInfo], want: LocalInfo): Boolean =
    deref(s, t, locals)._2.contains(want)

  /** Shape 1: bounded integer counter.
    *
    * Either the seed itself is a bounded integer (`path = Nil`) or it is a single-variant wrapper /
    * tuple holding a bounded integer at `path`. Every recursive seed must:
    *   - move that counter by a non-zero constant in one consistent direction (all decreasing or all
    *     increasing), without silent wraparound, and
    *   - be guarded by a condition on that counter proving it has not reached/passed a fixed bound
    *     in that direction.
    */
  final private case class CounterTarget(path: List[Int], vt: VarType, steps: List[(Int, Option[SymbolId])])

  private def counter(
      s: TyperState,
      seedTy: Option[Type],
      sites: List[RecSite]
  ): Boolean =
    val candidates = seedTy.toList.flatMap(counterPaths(s, _, Nil, Set.empty))
    candidates.exists(checkCounterPath(s, _, sites))

  /** All paths (of field indices through tuples or single-variant data types) from `t` to a bounded
    * integer type, paired with the expected container type (`Option[SymbolId]`: `None` for tuple,
    * `Some(dataId)` for single-variant data) at each step of the path. Path-local `seen` tracks
    * visited data `SymbolId`s so direct, mutual, and polymorphic-recursive single-variant data
    * types terminate without expanding infinitely.
    */
  private def counterPaths(
      s: TyperState,
      t: Type,
      path: List[(Int, Option[SymbolId])],
      seen: Set[SymbolId]
  ): List[CounterTarget] =
    s.unifier.resolve(t) match
      case Type.PrimType(n) =>
        VarType.named(n).filter(_ != VarType.Bool).map(vt => CounterTarget(path.map(_._1), vt, path)).toList
      case Type.TupleType(es) =>
        es.zipWithIndex.flatMap { case (e, i) => counterPaths(s, e, path :+ (i -> None), seen) }
      case Type.TypeRef(d, args) if s.symbols(d).kind == SymKind.Data && !seen(d) =>
        val vs = s.symbols.variantsOf(d).toList
        if vs.size != 1 then Nil
        else
          val sigma = s.symbols.argumentsOf(d, args)
          val nextSeen = seen + d
          s.symbols.fieldsOf(vs.head.id).toList.zipWithIndex.flatMap { case (f, i) =>
            counterPaths(s, f.info.substituted(sigma), path :+ (i -> Some(d)), nextSeen)
          }
      case _ => Nil

  enum Dir:
    case Up, Down

  /** The direction in which every recursive seed of `step` moves the integer component of the seed at `path`, if it
    * moves at all: `Down` where none makes it greater, `Up` where none makes it less. No guard for the end is needed.
    */
  def moves(s: TyperState, data: SymbolId, step: Trees.LambdaExpr, path: List[Int]): Option[Dir] =
    for
      seed <- step.params.headOption
      at = Map(seed.name -> LocalInfo.SeedField(Nil))
      sites <- collectSites(step.body, WalkCtx(s, data, Nil, at))
      target <- s.typeOf(seed).toList.flatMap(counterPaths(s, _, Nil, Set.empty)).find(_.path == path)
      found <- sites.foldLeft(Option(Set.empty[Dir])) { (acc, site) =>
        for
          before <- acc
          (next, env) <- extractAtPath(s, site.expr, target.steps, site.locals)
          dir <-
            if hasInfo(s, next, env, LocalInfo.SeedField(path)) then Some(Nil)
            else
              stepDirection(s, next, path, target.vt, env)
                .orElse(comparedDirection(s, next, path, env, site.conds)).map(List(_))
        yield before ++ dir
      }
      if found.size == 1
    yield found.head

  /** Check whether every recursive seed in `sites` moves the counter at `path` strictly toward a
    * bound in one consistent direction without silent wraparound.
    */
  private def checkCounterPath(
      s: TyperState,
      target: CounterTarget,
      sites: List[RecSite]
  ): Boolean =
    val analyzed = sites.map(analyzeCounterSite(s, target, _))
    if analyzed.exists(_.isEmpty) then false
    else analyzed.flatten.distinct.size == 1

  /** For one recursive seed site, extract the new counter expression at `target`, verify it changes
    * the old counter by a non-zero constant without wraparound, and verify the site's branch
    * conditions bound the counter in the direction of movement.
    */
  private def analyzeCounterSite(s: TyperState, target: CounterTarget, site: RecSite): Option[Dir] =
    extractAtPath(s, site.expr, target.steps, site.locals).flatMap { case (nextCounter, nextEnv) =>
      stepDirection(s, nextCounter, target.path, target.vt, nextEnv).filter { dir =>
        hasBoundGuard(s, dir, target.path, target.vt, site.conds)
      }.orElse(comparedDirection(s, nextCounter, target.path, nextEnv, site.conds))
    }

  /** The direction that a condition states of the next counter itself: `p` in `let p = e; if p < c: … build(p)` is below
    * `c`, whatever `e` is, and an integer type has finitely many values below it. The two names must be of one `let`,
    * the same object here: a name bound again may have another value.
    */
  private def comparedDirection(
      s: TyperState,
      next: Tree,
      path: List[Int],
      env: Map[String, LocalInfo],
      conds: List[Cond]
  ): Option[Dir] =
    def bound(t: Tree, in: Map[String, LocalInfo]): Option[LocalInfo.Alias] = t match
      case Trees.Ascribed(inner, _, _) => bound(inner, in)
      case Trees.Ident(n, _)           => in.get(n).collect { case a: LocalInfo.Alias => a }
      case _                           => None
    bound(next, env).flatMap { p =>
      def past(small: Tree, large: Tree, in: Map[String, LocalInfo], dir: Dir) =
        val (moved, counter) = if dir == Dir.Down then (small, large) else (large, small)
        bound(moved, in).exists(_ eq p) && hasInfo(s, counter, in, LocalInfo.SeedField(path))
      List(Dir.Down, Dir.Up).find(dir =>
        conds.exists(states(_) {
          case (Trees.BinOperator.Lt, l, r, in) => past(l, r, in, dir)
          case (Trees.BinOperator.Gt, l, r, in) => past(r, l, in, dir)
          case _                                => false
        })
      )
    }

  /** Extract the expression placed at `steps` inside a new seed expression `t`, together with the
    * lexical environment in force where that expression was written.
    */
  private def extractAtPath(
      s: TyperState,
      t: Tree,
      steps: List[(Int, Option[SymbolId])],
      locals: Map[String, LocalInfo]
  ): Option[(Tree, Map[String, LocalInfo])] =
    steps match
      case Nil                     => Some((t, locals))
      case (idx, expected) :: rest =>
        val (u, _, rem) = deref(s, t, locals)
        (expected, u) match
          case (None, Trees.TupleExpr(es, _)) => es.lift(idx).flatMap(extractAtPath(s, _, rest, rem))
          case (Some(d), sc @ Trees.StaticCall(_, _, Some(args), _)) if isDataConstructor(s, sc, d) =>
            args.lift(idx).flatMap(extractAtPath(s, _, rest, rem))
          case _ => None

  /** Check whether `expr` moves the counter at `path` strictly up or strictly down by a non-zero
    * constant, without silent wraparound (Rule 7.4.i).
    *
    * Checked integer `+`/`-` in Fixed never wrap silently (overflow performs `Overflow`, which
    * aborts unless handled; `wrappingAdd`/`wrappingSub` are method calls and are NOT accepted here).
    * Recognises:
    *   - `c + k` (k > 0) or `k + c` (k > 0) -> Up
    *   - `c - k` (k > 0) -> Down
    *   - `k * c + m` or `m + k * c` (k >= 1, m > 0) on unsigned types -> Up (e.g. heap indexing `2 * i + 1`)
    *   - `c / k` (k >= 2) on unsigned types -> Down (strictly smaller for c > 0)
    *   - `x % c` on unsigned types -> Down (a remainder is below its divisor, as in Euclid's algorithm)
    *   - constant `0` on unsigned types -> Down (strictly smaller when guarded by c > 0 / c != 0)
    *   - `if cond: a else: b` where both branches move in the same direction
    */
  private def stepDirection(
      s: TyperState,
      expr: Tree,
      path: List[Int],
      vt: VarType,
      locals: Map[String, LocalInfo]
  ): Option[Dir] =
    import Trees.BinOperator.*
    val (u, _, rem) = deref(s, expr, locals)
    def counts(x: Tree, in: Map[String, LocalInfo]) = hasInfo(s, x, in, LocalInfo.SeedField(path))

    /** Whether `x` is `k * c` or `c * k` for a constant `k >= 1`, so that `x + m` with `m > 0` is above any unsigned `c`. */
    def scaled(x: Tree) = deref(s, x, rem) match
      case (Trees.BinOp(Mul, l, r, _), _, in) =>
        (counts(l, in) && posConst(r).isDefined) || (counts(r, in) && posConst(l).isDefined)
      case _ => false
    val upTerm = (x: Tree) => counts(x, rem) || (vt.lo >= 0 && scaled(x))
    u match
      case Trees.BinOp(Add, l, r, _) if (upTerm(l) && posConst(r).isDefined) || (upTerm(r) && posConst(l).isDefined) =>
        Some(Dir.Up)
      case Trees.BinOp(Sub, l, r, _) if counts(l, rem) && posConst(r).isDefined =>
        Some(Dir.Down)
      case Trees.BinOp(Div, l, r, _) if vt.lo >= 0 && counts(l, rem) && posConst(r).exists(_ >= 2) =>
        Some(Dir.Down)
      case Trees.BinOp(Mod, _, r, _) if vt.lo >= 0 && hasInfo(s, r, rem, LocalInfo.SeedField(path)) =>
        Some(Dir.Down)
      case Trees.IntLit(v, _) if vt.lo >= 0 && v == 0 =>
        Some(Dir.Down)
      case Trees.IfExpr(_, a, b, _) =>
        for
          da <- stepDirection(s, a, path, vt, rem)
          db <- stepDirection(s, b, path, vt, rem)
          if da == db
        yield da
      case _ => None

  private def posConst(t: Tree): Option[BigInt] = t match
    case Trees.IntLit(v, _) if v > 0 => Some(v)
    case Trees.Ascribed(inner, _, _) => posConst(inner)
    case _                           => None

  /** Whether the branch conditions `conds` establish a bound on the counter in direction `dir`:
    *   - For `Dir.Down`: `c > lo`, `lo < c`, `!(c <= lo)`, `!(lo >= c)`, or (unsigned) `c != 0` / `!(c == 0)`
    *   - For `Dir.Up`: `c < hi`, `hi > c`, `!(c >= hi)`, `!(hi <= c)`
    *   - The same with `c >= k` or `c <= k`, for a number `k` that is not the last one of the type in that direction:
    *     `c >= 2` is `c > 1`
    * Each condition is checked in the lexical environment where it was evaluated.
    */
  private def hasBoundGuard(
      s: TyperState,
      dir: Dir,
      path: List[Int],
      vt: VarType,
      conds: List[Cond]
  ): Boolean =
    import Trees.BinOperator.*
    conds.exists(states(_) { (op, l, r, locals) =>
      val cOnLeft = hasInfo(s, l, locals, LocalInfo.SeedField(path)) && !mentionsCounter(s, r, path, locals)
      val cOnRight = hasInfo(s, r, locals, LocalInfo.SeedField(path)) && !mentionsCounter(s, l, path, locals)
      val inside = List(l -> cOnRight, r -> cOnLeft).exists((bound, facing) => facing && isInside(bound, dir, vt))
      (dir, op) match
        case (Dir.Down, Gt) if cOnLeft                              => true
        case (Dir.Down, Lt) if cOnRight                             => true
        case (Dir.Down, Neq) if vt.lo >= 0 && cOnLeft && isZero(r)  => true
        case (Dir.Down, Neq) if vt.lo >= 0 && cOnRight && isZero(l) => true
        case (Dir.Up, Lt) if cOnLeft                                => true
        case (Dir.Up, Gt) if cOnRight                               => true
        case (Dir.Down, Ge) | (Dir.Up, Le) if cOnLeft               => inside
        case (Dir.Down, Le) | (Dir.Up, Ge) if cOnRight              => inside
        case _                                                      => false
    })

  /** Whether `t` is a number with another one of the type `vt` after it in direction `dir`. */
  private def isInside(t: Tree, dir: Dir, vt: VarType): Boolean = t match
    case Trees.IntLit(v, _)          => if dir == Dir.Down then v > vt.lo else v < vt.hi
    case Trees.Ascribed(inner, _, _) => isInside(inner, dir, vt)
    case _                           => false

  /** Whether `cond` states a comparison that `holds` accepts, with the environment to read its sides in: by itself, in a
    * conjunction, or negated.
    */
  private def states(cond: Cond)(
      holds: (Trees.BinOperator, Tree, Tree, Map[String, LocalInfo]) => Boolean
  ): Boolean =
    import Trees.BinOperator.*
    def in(t: Tree, negated: Boolean): Boolean = t match
      case Trees.Ascribed(inner, _, _)                  => in(inner, negated)
      case Trees.UnaryOp(Trees.UnaryOperator.Not, c, _) => in(c, !negated)
      case Trees.BinOp(And, l, r, _) if !negated        => in(l, false) || in(r, false)
      case Trees.BinOp(Or, l, r, _) if negated          => in(l, true) || in(r, true)
      case Trees.BinOp(op, l, r, _)                     => holds(if negated then negateCmp(op) else op, l, r, cond.env)
      case _                                            => false
    in(cond.expr, false)

  private def negateCmp(op: Trees.BinOperator): Trees.BinOperator =
    import Trees.BinOperator.*
    op match
      case Eq  => Neq
      case Neq => Eq
      case Lt  => Ge
      case Le  => Gt
      case Gt  => Le
      case Ge  => Lt
      case _   => op

  private def isZero(t: Tree): Boolean = t match
    case Trees.IntLit(v, _)          => v == 0
    case Trees.Ascribed(inner, _, _) => isZero(inner)
    case _                           => false

  private def mentionsCounter(s: TyperState, t: Tree, path: List[Int], locals: Map[String, LocalInfo]): Boolean =
    val (u, info, rem) = deref(s, t, locals)
    if info.contains(LocalInfo.SeedField(path)) then true
    else Trees.children(u).exists(mentionsCounter(s, _, path, rem))
