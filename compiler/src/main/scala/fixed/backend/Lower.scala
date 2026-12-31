package fixed.backend

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.backend.Atom.Var
import fixed.core.*
import fixed.diagnostics.*
import fixed.qtt.LinearEffects
import fixed.source.Span
import fixed.typer.{Members, OperationCall, Stdlib, TyperPhase}

/** Metadata for a capturing handler site, passed from lowering to yield splitting. */
final case class YieldSite(
    id: Int,
    prompt: String,
    subject: CType,
    opRets: List[CType],
    local: Boolean,
    mono: Option[(CType, CType)],
    driver: String,
    resumes: List[String]
)

/** Typed tree to Core (slice §4.1–§4.4), in continuation-passing style: `expr(t, sc)(k)` lowers `t`
  * and hands its atom to `k`, which builds the rest of the function. Starts at `main`, then at each
  * of `roots` (the unreached `fip fn`s the check lowers), and lowers each function it reaches; with `checking`,
  * for the `fip` check alone, a nested `fip fn` is a `fip fn` to versioning too (one body, Rule MM18.3). A polymorphic function is lowered once under its own name where it
  * can be (Rule CM3.1, [[baselineOf]]): it takes a witness and the tables of the bound set per type
  * parameter, and a value of a type parameter is a slot named by its witness. Derived members
  * (`fold`, `unfold`, `Folding.fold`) are generated as Core functions ([[Generated.member]]). A call
  * whose type arguments are all known requests the clone for them ([[specialised]], Rule CM5.4):
  * it calls that clone, the function lowered again at those types (`sc.sigma` maps its type
  * parameters to them), if the key is in `chosen` ([[Specialise]]), and else the baseline version
  * with static witnesses and tables (Rule CM5.6). A function whose baseline version cannot be
  * built is lowered per instance. Constructs beyond the current milestone are `B005`, and so is a
  * cell with a reference beyond its header's reference map (`refMapLimit`). Calls with a receiver
  * or a qualifier are in [[Methods]], abortive operations and `handle` in [[Handlers]], `match` in
  * [[Cases]], operators and integer literals in [[Operators]]. An instance of a parameterised type
  * at known arguments may be an immediate, and one whose arguments mention a type parameter is laid
  * out by its arguments' witnesses at run time ([[Immediates]], [[Accessors]]). With `scalar`, a
  * cell that is only read is not built, after fusion ([[ScalarReplace]]).
  */
final class Lower(
    private[backend] val unit: Checked,
    chosen: Set[(String, String)] = Set.empty,
    fusion: Boolean = true,
    scalar: Boolean = true,
    private[backend] val roots: List[String] = Nil,
    private[backend] val checking: Boolean = false,
    selections: Map[List[SymbolId], SymbolId] = Map.empty,
    private[backend] val flat: Boolean = false
) extends Cases, RowByRow, Nested, Places, Immediates, Accessors, Methods, Handlers, Fusion, Arith, Operators,
      ScalarReplace, Diagnostics, LowerEvidence, Cleanups, CleanupPlacement, Callees, Arrays, ReadVersions,
      Derivations:
  private[backend] type Env = Map[String, Var]
  private[backend] type Sigma = Map[SymbolId, Type]

  /** Lexical bindings and the type substitution of the instance being lowered. */
  final private[backend] case class Scope(
      env: Env,
      sigma: Sigma,
      bounds: Map[Type, Type],
      generic: Map[Var, SymbolId] = Map.empty,
      evidence: Map[String, Var] = Map.empty,
      pending: List[Cleanups.Pending] = Nil,
      atCall: Option[Cleanups.AtCall] = None,
      rest: Option[Var] = None,
      fields: Map[String, K => Expr] = Map.empty,
      done: List[(Tree, Atom)] = Nil
  ):
    def bind(name: String, v: Var): Scope = copy(env = env.updated(name, v))

  /** The operation's effect arguments at the call, concretized in `sc`. */
  private[backend] def operationArgs(s: Trees.StaticCall, effect: SymbolId, sc: Scope): List[Type] =
    concreteTypes(optionOperation(s).toList.flatMap(o => LinearEffects.effectArgsOf(o.signature, effect)), sc)

  private lazy val operationTable: java.util.IdentityHashMap[Trees.StaticCall, OperationCall] =
    val m = java.util.IdentityHashMap[Trees.StaticCall, OperationCall]()
    unit.typing.foreach(_.operations.foreach(o => m.put(o.call, o): Unit))
    m

  private[backend] def optionOperation(s: Trees.StaticCall): Option[OperationCall] =
    Option(operationTable.get(s))

  /** What a function instance takes and returns: the witnesses and tables `hidden`, then `params`, and
    * the declared result type `ret`.
    */
  final private[backend] case class Signature(hidden: List[Var], params: List[Param], ret: Type)

  /** A declared parameter: `name` at `span`, of declared type `tpe`. */
  final private[backend] case class Param(name: String, span: Span, tpe: Type)

  /** A call of capability `cap`'s member `member` with `args` (the receiver first, if any, Rule CM4.6),
    * through the table of type parameter `on`'s bound set that holds `cap`'s members ([[tableCall]]).
    */
  final private[backend] case class TableCall(on: Type, cap: SymbolId, member: String, args: List[Atom])

  /** A value a pattern meets: `value`, of typer type `tpe`. */
  final private[backend] case class Scrutinee(value: Atom, tpe: Type)

  /** Pattern `pat` met by the field of type `tpe` `at` a place of a value ([[Layout.fieldsOf]]). */
  final private[backend] case class FieldPat(pat: Tree, tpe: Type, at: Layout.Place)

  private[backend] val ids = Iterator.from(1)
  private[backend] val problems = mutable.ArrayBuffer.empty[Diagnostic]

  /** Hidden evidence parameters created for functions and closures: known handler specialisation
    * treats these as mandatory (Rule CM5.5 item 4). */
  val evidenceVars: mutable.Set[String] = mutable.HashSet.empty

  /** The evidence parameters among [[evidenceVars]] for a `Cleanup of T`: a cleanup closure, not a handler, so
    * they do not make the specialisation of known closures mandatory ([[Steps]]).
    */
  val cleanupEvidenceVars: mutable.Set[String] = mutable.HashSet.empty
  val handlerCodes: mutable.Set[String] = mutable.HashSet.empty
  val yieldSites: mutable.LinkedHashMap[String, YieldSite] = mutable.LinkedHashMap.empty
  private[backend] def nextYieldSite(): Int = yieldSites.size + 1

  /** Closure variables whose call may start a yield in a package compiled apart. */
  val yieldClosures: mutable.Set[String] = mutable.HashSet.empty
  private[backend] def markYieldClosure(a: Atom): Unit =
    if unit.packageName.nonEmpty then
      a match
        case v: Var => yieldClosures += v.name
        case _      => ()

  /** Capability tables whose entry may perform a capturing operation. */
  val yieldTables: mutable.Set[String] = mutable.HashSet.empty
  private[backend] def markYieldTable(a: Atom): Unit =
    a match
      case v: Var => yieldTables += v.name
      case _      => ()

  private[backend] val symbols: SymbolTable = unit.symbols
  private[backend] val fns = mutable.LinkedHashMap.empty[String, Fn]
  private[backend] val represent = Representation(unit, selections)

  /** Concrete typer type of each Core variable lowering could type (by variable name), and the
    * source span of each variable and function. Read by `Demands` (3.4.M2).
    */
  val types: mutable.Map[String, Type] = mutable.HashMap.empty
  val spans: mutable.Map[String, Span] = mutable.HashMap.empty

  /** Types of nested `fip fn` parameters, for the check alone: in [[types]] they would change the program's demands. */
  val fipTypes: mutable.Map[String, Type] = mutable.HashMap.empty

  /** The name a `let` or a pattern first binds to a variable lowering made (`let l = inc(xs)` names `t.12` `l`), for
    * messages.
    */
  val bound: mutable.Map[String, String] = mutable.HashMap.empty

  /** The function instances declared `fip fn`, with their contract (3.4.M5); apart, for the check alone, the code of
    * each nested one with its contract, name and position; and each of [[roots]] that did not lower, with why.
    */
  val fips: mutable.Map[String, Trees.Fip] = mutable.HashMap.empty
  val nestedFips: mutable.Map[String, (Trees.Fip, String, Span)] = mutable.HashMap.empty

  /** The function instances whose row has `Diverge`, and the derived `unfold`s not proved to end: what no lane runs
    * ([[Lanes]]).
    */
  val diverging: mutable.Set[String] = mutable.HashSet.empty
  private[backend] def diverges(row: fixed.core.EffectRow): Boolean =
    row.effects.exists(e => symbols.prelude.get("Diverge").contains(e.sym))

  /** The code of `zero` and `combine` of each type lowered whose `combine` lanes may regroup ([[Reductions]]). */
  val monoids: mutable.Map[(Type, String), String] = mutable.HashMap.empty

  /** The name in the source of each nested function's code, `fip` or not, for messages. */
  val nestedNames: mutable.Map[String, String] = mutable.HashMap.empty

  /** The `name @ file:line` a function or closure prints as (Rule DG3.4), by code name. */
  private[backend] val diagNames: mutable.Map[String, String] = mutable.HashMap.empty
  private[backend] def diagnosticNames: Map[String, String] = diagNames.toMap
  private[backend] def diagLocation(span: Span): String =
    val p = position(span)
    val at = p.lastIndexOf(':')
    if at >= 0 then p.substring(0, at) else p
  val unlowered: mutable.Map[String, String] = mutable.LinkedHashMap.empty

  /** The facts-lane props: proved or explicitly assumed ones (`spec/properties.md` Rule P7.8), by span. */
  private lazy val factsLane: Span => Boolean =
    at => unit.props.exists(v => v.span == at && v.status.counts)

  /** Whether the path to each panic site is excluded by its context and relevant facts-lane props. */
  private val excludedPanics = new java.util.IdentityHashMap[Tree, java.lang.Boolean]()
  private[backend] def pathExcluded(tree: Tree): Boolean =
    Option(excludedPanics.get(tree)).fold {
      val excluded = unit.typing.exists(s =>
        s.contextOf(tree).exists(ctx => fixed.typer.Ranges.pathUnreachable(unit, s, ctx, tree.span, factsLane))
      )
      excludedPanics.put(tree, excluded)
      excluded
    }(_.booleanValue)

  /** An internal language panic (`unreachable`, an impossible constructor mapping), with whether a
    * proved or assumed fact excludes the path. */
  private[backend] def panic(message: String, tree: Tree, sc: Scope)(k: K): Expr =
    val x = typed(fresh("panic", CType.Unit), typeOf(tree, sc), tree.span)
    Expr.Let(x, Rhs.Panic(message, pathExcluded(tree)), k(x))

  private lazy val impossibleConstructors: Map[(SymbolId, SymbolId, String), String] =
    LinearEffects.impossibleConstructors(unit, symbols)

  /** The panic message for an impossible capability constructor `ctor` of `cap` at `t`, if `t`'s
    * satisfaction maps it `impossible`.
    */
  private[backend] def impossibleConstructor(cap: SymbolId, ctor: String, t: Type): Option[String] =
    dataOf(t).flatMap((d, _) =>
      impossibleConstructors.get((d, cap, ctor)).map(name => s"impossible constructor '$ctor' invoked on $name")
    )

  /** Top-level functions, by [[declKey]]: those with bodies, the prelude's and the unit's, and those that dependency
    * packages export.
    */
  private[backend] val decls =
    val imported =
      for
        (pkg, items) <- unit.externalModules
        case f: Trees.FnDecl <- items
        id <- symbols.modules.get(pkg).flatMap(_.get(f.name))
      yield id -> f
    (fixed.typer.Stdlib.functions(unit.tree, symbols) ++ imported).map((id, f) => declKey(id) -> (id, f))

  /** The name of function `id`, after its package's if that is a dependency. */
  private def declKey(id: SymbolId): String =
    symbols.ownerPackage(id).fold("")(_ + ".") + symbols(id).name

  /** Whether the unit is a package that exports function `name` of its own. */
  private[backend] def exported(name: String): Boolean = unit.packageName.isDefined && roots.contains(name)

  /** The baseline versions built: functions and generated members compiled once for all
    * instantiations of their type parameters (Rule CM3.1).
    */
  val baselines: mutable.Set[String] = mutable.LinkedHashSet.empty

  /** The polymorphic functions and generated members lowered per instance, each with the reason
    * its baseline version could not be built.
    */
  val instances: mutable.Map[String, String] = mutable.LinkedHashMap.empty

  /** Whether each polymorphic function tried has a baseline version, or why not. */
  private[backend] val tried = mutable.Map.empty[String, Either[String, List[(Type, Type)]]]

  /** The anonymous bound each implicit type parameter stands for ([[baselineOf]]). */
  private[backend] val implicitBounds: mutable.Map[Type, Type] = mutable.HashMap.empty

  /** The type parameters, each with its key ([[baselineOf]]), of each baseline version being built:
    * what a recursive call passes; a finished version drops its phantom ones unless one reached it ([[recursed]]).
    */
  private[backend] val building = mutable.Map.empty[String, List[(Type, Type)]]
  private[backend] val recursed = mutable.Set.empty[String]

  /** The entries of its tables each type parameter's code calls, directly or by passing the table on. */
  private[backend] val calledEntries = mutable.Map.empty[Type, Set[String]].withDefaultValue(Set.empty)

  /** The entries that the code of an imported function does not call of the tables of each of its type parameters: a type
    * without that member has a null entry there.
    */
  private[backend] val uncalledEntries = mutable.Map.empty[Type, Set[String]]

  /** The call sites that request a clone (Rule CM5.4), in the order lowered; and each clone built,
    * with the baseline version it specialises and its key.
    */
  val requests: mutable.ListBuffer[Request] = mutable.ListBuffer.empty
  val typeClones: mutable.Map[String, (String, String)] = mutable.LinkedHashMap.empty

  /** The function whose code is being lowered, which owns the requests its call sites make. */
  private[backend] val owner = scala.util.DynamicVariable("")

  /** Each type parameter of the clones and instances being lowered, as what it derives from ([[recursionFrame]]). */
  private[backend] val frame = scala.util.DynamicVariable(Map.empty[SymbolId, Type])

  /** Every function instance built so far, including copies and table entries requested after [[program]]. */
  def functions: List[Fn] =
    fns.mapValuesInPlace((_, f) => opened(f))
    fns.values.toList

  private[backend] def functionNamed(name: String): Fn = fns(name)

  /** Whether `t` mentions no type parameter: the part keys of its values are the same everywhere. */
  def known(t: Type): Boolean = typeParamsIn(t).isEmpty

  /** Every function instance reachable from `main` (or from `roots` in a library package), or the problems found. */
  def program: Either[List[Diagnostic], List[Fn]] = fixed.stack.Deep.run {
    if !decls.contains("main") && roots.isEmpty then
      Left(List(problem(DiagCode.B003, Span.NoSpan, "no `main` function")))
    else
      twoInstantiations()
      if decls.contains("main") then
        val _ = instance("main")(function(decls("main"), Scope(Map.empty, Map.empty, Map.empty), "main", Nil))
      roots.filterNot(_ == "main").foreach(r => attempt(root(r)).left.foreach(unlowered(r) = _))
      finishSuppressed()
      val relied = (unit.typing.toList :+ TyperPhase.prelude).flatMap(_.goals.relied)
      val span = spans.getOrElse(_, Span.NoSpan)
      val trees = unit.tree.toList ++ Stdlib.prelude ++ unit.externalModules.values.flatten
      lazy val lambdas = trees.flatMap(Trees.subtrees).collect { case l: Trees.LambdaExpr => l.span }
      val around = mutable.HashMap.empty[Span, Option[Span]]
      val lambda = (t: Span) =>
        around.getOrElseUpdate(t, lambdas.filter(_.encloses(t)).minByOption(l => l.end - l.start))
      val names = Iterator.from(1).map[Var](i => Var(s"needs.$i", CType.Unit))
      fns.mapValuesInPlace((_, f) => Needs.placed(f, relied, span, lambda, names))
      if fusion then fuse()
      fns.values.foreach(refMapLimit)
      if scalar then scalarReplace()
      fns.mapValuesInPlace((_, f) => f.copy(body = same(f.body)))
      val all = functions
      if problems.isEmpty then Right(all) else Left(problems.toList.distinct)
  }

  /** Extra root `r` of the `fip` check, after `main`; what it adds meets the reference-map limit inside its [[attempt]],
    * so that a construct lowering refuses skips `r` and refuses nothing else.
    */
  private def root(r: String): Unit =
    if r.startsWith(Cleanups.releasePrefix) then releaseRoot(r)
    else if r.startsWith(fixed.typer.Imports.memberPrefix) then memberRoot(r)
    else if exported(r) && TypeOps.polymorphic(symbols, decls(r)._1) then
      val _ = baselineRoot(r)
    else
      val before = fns.keySet.toSet
      attempt {
        val _ = instance(r)(function(decls(r), Scope(Map.empty, Map.empty, Map.empty), r, Nil))

        /** Reports here, not after `program`, layout witnesses the root does not bind. */
        val _ = opened(fns(r))
      }.left.foreach { why =>
        /** Code that needs the witnesses of its type parameters (a generic result's layout, Rule CM3.7) takes them:
          * the root is its baseline version (Rules CM3.1, CM3.2), under its own name.
          */
        if !baselineRoot(r) then report(why)
      }
      fns.keys.filterNot(before).toList.foreach(n => refMapLimit(fns(n)))

  /** Build the baseline version of root `r`, or report why it has none; false if `r` is monomorphic. */
  private def baselineRoot(r: String): Boolean =
    val id = decls(r)._1
    val (declared, ret) = TypeOps.signature(symbols(id).info)
    val version = baselineOf(r, symbols.typeParamsOf(id), declared, ret)
    version.foreach(_.left.foreach(no => report(s"`$r` has no baseline version ($no)")))
    version.isDefined

  /** For each function the package exports with type parameters, the entries its code may call of each table it is passed,
    * with the place of that table among its parameters ([[TableUse]]).
    */
  private[backend] def exportedNeeds: Map[String, List[(Int, Int)]] =
    def known(at: TableUse.At) =
      unit.externalNeeds.get(at.fn.replace("::", ".")).map(_.filter(_._1 == at.param).map(_._2).toSet)
    tried.toMap.collect {
      case (f, Right(params)) if exported(f) =>
        f -> params.flatMap((_, p) => hiddenMembers(p)).zipWithIndex.flatMap { (members, i) =>
          val called = if members.isEmpty then Some(Set.empty[Int]) else TableUse.entries((f, i), fns, known)
          called.fold(members.indices.toList)(_.toList.sorted).map(i -> _)
        }
    }

  /** A cell of `f` with a reference in a slot its header's reference map cannot mark is `B005`. */
  private def refMapLimit(f: Fn): Unit =
    Core.lets(f.body).map(_._2).foreach { r =>
      val refs = r match
        case Rhs.Con(_, fs)        => Layout.refSlotsOf(fs.map(_.tpe))
        case Rhs.Closure(_, cs, _) => Layout.refSlotsOf(cs.map(_.tpe))
        case _                     => Nil
      refs.find(_ >= Layout.refMapBits).foreach { s =>
        problems += problem(
          DiagCode.B005,
          spans.getOrElse(f.name, Span.NoSpan),
          s"`${f.name}` builds a cell with a reference in payload slot $s; a cell can hold references " +
            s"only in its first ${Layout.refMapBits} slots"
        )
      }
    }

  /** Build function `name` once. A request made while `build` runs meets a placeholder with no
    * parameters, which [[code]] replaces with the function's signature before it lowers a body.
    */
  private[backend] def instance(name: String)(build: => Fn): String =
    if !fns.contains(name) then
      fns(name) = Fn(name, Nil, CType.Unit, Expr.Ret(Atom.UnitC))
      fns(name) = owner.withValue(name)(build)
    name

  /** `body`, or why it failed: the first problem it reported. On failure the functions it built, the
    * problems it reported and what it recorded about baseline versions are discarded, so that the
    * caller can lower the same code another way. (Implicit type parameters an abandoned attempt
    * made stay in `implicitBounds`, unused.)
    */
  private[backend] def attempt[A](body: => A): Either[String, A] =
    val (before, count, seen) = (fns.keySet.toSet, problems.size, tried.keySet.toSet)
    val (built, instead, entries) = (baselines.toSet, instances.keySet.toSet, calledEntries.toMap)
    val (asked, cloned, recursing) = (requests.size, typeClones.keySet.toSet, recursed.toSet)
    val (marked, nestedMarked) = (fips.keySet.toSet, nestedFips.keySet.toSet)
    val forgetPrinters = printersMark()
    val result = body
    if problems.size == count then Right(result)
    else
      val why = problems(count).message
      fns.keySet.toList.filterNot(before).foreach(fns.remove)
      problems.remove(count, problems.size - count)
      tried.keySet.toList.filterNot(seen).foreach(tried.remove)
      baselines.filterInPlace(built)
      instances.keySet.toList.filterNot(instead).foreach(instances.remove)
      calledEntries.clear()
      calledEntries ++= entries
      requests.dropRightInPlace(requests.size - asked)
      typeClones.filterInPlace((c, _) => cloned(c))
      recursed.filterInPlace(recursing)
      fips.filterInPlace((f, _) => marked(f))
      nestedFips.filterInPlace((f, _) => nestedMarked(f))
      forgetPrinters()
      Left(why)

  /** Instance `name` of `decl`, its body lowered in `outer`: its `sigma` for the type parameters, its
    * `bounds` for the anonymously bound parameter types (each replaced by the argument type at the call,
    * or in a baseline version by its implicit type parameter); the witnesses and tables `hidden` come
    * before the declared parameters, and `reads` are the reads its callers prove in range ([[ReadVersions]]). One of a
    * dependency package calls the package's, with every hidden parameter.
    */
  private[backend] def function(
      fn: (SymbolId, Trees.FnDecl),
      outer: Scope,
      name: String,
      hidden: List[Var],
      reads: List[fixed.typer.ReadEntry] = Nil
  ): Fn =
    val (id, decl) = fn
    val (paramTypes, ret) = TypeOps.signature(symbols(id).info)

    /** An importer reads the result as it is written, so the bound must say to it what the body says here. */
    if exported(symbols(id).name) then unit.typing.flatMap(_.written.get(id)).foreach(fits(ret, _, outer, decl.span))
    decl.fip.filter(_ => decl.body.isDefined).foreach(fips(name) = _)
    diagNames(name) = s"${symbols(id).name} @ ${diagLocation(decl.span)}"
    val fx = inferredRow(effectRow(symbols(id).info), id)
    if diverges(fx) then diverging += name
    val evidence = evidenceSlots(fx, outer).map(slot => slot.key -> evidenceVar(slot))
    val outerEv = outer.copy(evidence = (outer.evidence -- evidence.map(_._1)) ++ evidence)
    val sig =
      Signature(hidden ++ evidence.map(_._2), decl.params.zip(paramTypes).map((p, t) => Param(p.name, p.span, t)), ret)
    symbols.ownerPackage(id) match
      case Some(pkg) =>
        forward(name, sig, outerEv)(_(Rhs.Call(s"$pkg::${symbols(id).name}", sig.hidden, runtime = true)))
      case None =>
        inPrelude.withValue(symbols(id).owner == SymbolId.Prelude)(granting(reads)(code(name, sig, decl, outerEv)))

  /** Function `name` of signature `sig` over `body`, lowered in `outer` with its parameters bound, its
    * types made concrete by `outer`'s substitution. Run inside `instance(name)`, it records the signature in `fns` before lowering the
    * body, which may need a table with an entry over this very function (`Tables.adapter` reads the
    * parameters and result).
    */
  private[backend] def code(name: String, sig: Signature, body: Trees.FnLike, outer: Scope): Fn =
    val vars = sig.params.map { p =>
      val pt = concrete(p.tpe, outer.sigma, outer.bounds)
      typed(fresh(p.name, ctype(pt, p.span)), pt, p.span)
    }
    spans(name) = body.span
    val bound = sig.params.map(_.name).zip(vars).foldLeft(outer.copy(pending = Nil))((s, b) => s.bind(b._1, b._2))
    val exiting = exitCleanupParams(body)
    val sc = withPending(body.params.filterNot(p => exiting(p.name)).map(p => p -> p.name), body.body.toList, bound)
    val rt = ctype(concrete(sig.ret, outer.sigma, outer.bounds), body.span)
    fns(name) = Fn(name, sig.hidden ++ vars, rt, Expr.Ret(Atom.UnitC))
    val owned = sig.params.zip(vars).collect {
      case (p, v) if exiting(p.name) =>
        (body.params.find(_.name == p.name).getOrElse(body), v, concrete(p.tpe, outer.sigma, outer.bounds))
    }
    returned(body.body, sig.ret, sc)
    val lowered = body.body.fold(Expr.Ret(Atom.UnitC): Expr)(b =>
      withExitCleanup(owned, sc, body.span, rt, concrete(sig.ret, outer.sigma, outer.bounds))((s, ret) =>
        expr(b, s)(ret)
      )
    )
    Fn(name, sig.hidden ++ vars, rt, lowered)

  private[backend] def expr(t: Tree, sc: Scope)(k: K): Expr =
    untilMoved(t, sc)((s, k1) =>
      rawExpr(t, s)(a =>
        t match
          /** Adapted where its value was made, which met the same type. */
          case _: (Trees.Block | Trees.IfExpr | Trees.MatchExpr) => k1(a)
          case _                                                 => adapted(t, a, s)(k1)
      )
    )(k)

  private def rawExpr(t: Tree, sc: Scope)(k: K): Expr =
    sc.done.collectFirst { case (d, a) if d eq t => a } match
      case Some(a) => k(a)
      case None    => writtenOut(t).fold(withTemporaries(t, sc)(written(t, _)(_))(k))(expr(_, sc)(k))

  /** The lambda that the typer writes function `t` out as, where one generic otherwise is needed (Rule 5.1.4). */
  private def writtenOut(t: Tree): Option[Tree] = unit.typing.flatMap(_.types.expanded(t))

  private def written(t: Tree, sc: Scope)(k: K): Expr =
    t match
      case l: Trees.IntLit   => intLit(l.value, l, sc)(k)
      case l: Trees.FloatLit =>
        ctype(typeOf(l, sc), l.span) match
          case c: CType.Float => k(Atom.FloatC(l.value, c))
          case _ => unsupported(l.span, "a float literal at a type other than `f32` or `f64` (no `fromF64`)", k)
      case Trees.BoolLit(v, _)     => k(Atom.BoolC(v))
      case Trees.CharLit(c, _)     => k(Atom.IntC(BigInt(c.toInt), CType.Int(32, signed = false)))
      case Trees.StringLit(s, _)   => k(Atom.StrC(s))
      case Trees.UnitLit(_)        => k(Atom.UnitC)
      case Trees.Ident(name, span) =>
        sc.env.get(name).filterNot(sc.generic.contains) match
          case Some(v) => k(v)
          case None    =>
            fnNamed(name).map(declKey).filter(key => !sc.env.contains(name) && decls.contains(key))
              .fold(unsupported(span, s"`$name` as a value", k))(namedValue(_, t, sc)(k))
      case Trees.TupleExpr(elems, _)           => all(elems, sc)(as => bind(Rhs.Con(0, as), t, sc)(k))
      case b @ Trees.Block(stmts, _)           => block(stmts, sc, Some(b))(k)
      case b: Trees.BinOp                      => binOp(b, sc)(k)
      case Trees.Ascribed(e, l: Trees.Lane, _) => lane(e, l, sc)(k)
      case Trees.Ascribed(e, _, _)             =>
        declared(t).foreach(fits(typeOf(e, sc), _, sc, t.span))
        expr(e, sc)(k)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, l: Trees.IntLit, _) if l.value != 0 => intLit(-l.value, l, sc)(k)
      case u: Trees.UnaryOp                                                           => unaryOp(u, sc)(k)
      case i: Trees.IfExpr if taken(i)                                                => expr(i.thenBranch, sc)(k)
      case i: Trees.IfExpr                                                            =>
        expr(i.cond, sc)(c =>
          val rt = ctype(typeOf(i, sc), i.span)
          bind(
            Rhs.If(
              c,
              tailCleaned(i.thenBranch, sc, None, Some(i.thenBranch), rt),
              tailCleaned(i.elseBranch, sc, None, Some(i.elseBranch), rt)
            ),
            i,
            sc
          )(k)
        )
      case Trees.Apply(Trees.Ident(rest, _), _, _) if sc.fields.contains(rest) => sc.fields(rest)(k)
      case a: Trees.Apply                                                      => application(a, sc)(k)
      case Trees.ListExpr(elems, _)                                            =>
        val listType = typeOf(t, sc)
        unit.typeOf(t).collect { case Type.TypeRef(_, List(e)) => e }.foreach(e =>
          elems.foreach(x => fits(typeOf(x, sc), e, sc, x.span))
        )
        all(elems, sc)(as => listOf(as, listType, t)(k))
      case p: Trees.Pipe                                           => application(p, sc)(k)
      case l: Trees.LambdaExpr                                     => lambda(l, sc)(k)
      case m: Trees.MethodCall if suppressedIntrinsic(m).isDefined =>
        suppressedEntry(m, suppressedIntrinsic(m).get, sc)(k)
      case s: Trees.StaticCall if suppressedIntrinsic(s).isDefined => suppressedLookup(s, sc)(k)
      case m: Trees.MethodCall                                     => method(m, sc)(k)
      case s: Trees.StaticCall                                     => static(s, sc)(k)
      case m: Trees.MatchExpr                                      => matchExpr(m, sc)(k)
      case h: Trees.HandleExpr                                     => handle(h, sc)(k)
      case u: Trees.Unreachable                                    =>
        u.message match
          case Some(lit) => panicMessage(u, lit, sc)(k)
          case None      => panic(s"unreachable at ${position(u.span)}", u, sc)(k)
      case Trees.Resume(v, span) =>
        val argTree = v.getOrElse(Trees.UnitLit(span))
        if clauseTails.containsKey(t) then expr(argTree, sc)(k)
        else
          inCapturingClause.value match
            case Some(target) =>
              def call(arg: Atom): Rhs = target match
                case CapturingResume.Closure(kFn)     => Rhs.CallClosure(kFn, List(arg))
                case CapturingResume.Direct(code, fs) => Rhs.Call(code, fs :+ arg, runtime = false)
              expr(argTree, sc)(arg => bind(call(arg), t, sc)(k))

            /** The check of a linear clause skips an excluded path, where a `resume` may be anywhere. */
            case None if pathExcluded(t) => panic(s"unreachable at ${position(span)}", t, sc)(k)
            case None                    => unsupported(span, "`resume` outside a handler clause", k)
      case other => unsupported(other.span, other.getClass.getSimpleName, k)

  /** The trees in tail position of the verified linear clauses, with the type of their value: a direct tail
    * `resume(v)` yields `v`, so it is the operation's result and not the answer that the typer gives them.
    */
  private[backend] val clauseTails = java.util.IdentityHashMap[Tree, Type]()

  /** How a capturing handler clause reaches its continuation while its body is lowered. */
  private[backend] enum CapturingResume:
    /** Through a continuation closure variable (the escaping or captured case). */
    case Closure(kFn: Var)

    /** Through a direct call of a generated resume function, with the fixed chain and snapshot arguments. */
    case Direct(code: String, fixed: List[Var])

  /** The continuation target of the capturing handler clause whose body is being lowered, if any. */
  private[backend] val inCapturingClause = scala.util.DynamicVariable(Option.empty[CapturingResume])

  /** Lower a clause body with `resume` targeting `resume` (none in a linear, abortive or return clause). */
  private[backend] def inClause[A](resume: Option[CapturingResume])(body: => A): A =
    inCapturingClause.withValue(resume)(body)

  /** Bind `a` widened to `t` and hand it to `rest`. */
  private[backend] def widenFor(a: Atom, t: CType)(rest: Atom => Expr): Expr =
    val w = fresh("wide", t)
    Expr.Let(w, Rhs.Prim(PrimOp.Widen, List(a)), rest(w))

  private[backend] def arrowOfType(t: Type): Type.ArrowType =
    t.function match
      case a: Type.ArrowType => a
      case _                 => Type.ArrowType(Type.TupleType(Nil), Type.UnitType, fixed.core.EffectRow.empty)

  /** The hidden parameters that a closure of function type `t` takes first: those of the type parameters `t` owns. */
  private[backend] def ownHidden(t: Type): List[Var] =
    t match
      case Type.Generic(ps, _, _) => ps.flatMap(p => hiddenOf(Type.TypeRef(p, Nil)))
      case _                      => Nil

  private[backend] def tail(t: Tree, sc: Scope): Expr = expr(t, sc)(Expr.Ret(_))

  /** Call `t`: of a top-level function instance, or of a closure. */
  private def application(t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val (fn, args) = callParts(t)
    val sink = fn match
      case Trees.Ident(name, _) if !sc.env.contains(name) => preludeSink(name)
      case _                                              => None
    sink match
      case Some("inspect") =>
        args match
          case List(arg) => inspectCall(arg, sc)(k)
          case _         => unsupported(t.span, "`inspect` without one argument", k)
      case Some("trace") =>
        args match
          case List(arg) => traceCall(arg, sc)(k)
          case _         => unsupported(t.span, "`trace` without one message", k)
      case _ =>
        fn match
          case Trees.Ident("$text" | "$bytes" | "$code" | "$array", _) =>
            all(args, sc)(as => bind(Rhs.Move(as.head), t, sc)(k))
          case Trees.Ident(name @ ("$block" | "$unset"), _) =>
            all(args, sc)(as => arrayMade(name, as, typeOf(t, sc), t.span)(bind(_, t, sc)(k)))
          case Trees.Ident("$bits" | "$float", _) => all(args, sc)(as => bind(Rhs.Prim(PrimOp.Bits, as), t, sc)(k))
          case Trees.Ident(name, _) if sc.env.get(name).exists(sc.generic.contains) =>
            nestedCall(sc.env(name), t, sc)(k)
          case Trees.Ident(name, _) if sc.env.get(name).exists(selfCalled) => selfCall(sc, sc.env(name))(t, k)
          case Trees.Ident(name, span) if !sc.env.contains(name) && fnNamed(name).isDefined =>
            fnNamed(name).map(declKey).filter(decls.contains)
              .fold(unsupported(span, s"call of `$name`, which has no body", k))(call(_, t, sc)(k))
          case _ =>
            unit.typing.flatMap(_.types.openingOf(fn)).fold(
              expr(fn, sc)(c =>
                all(args, sc) { as =>
                  val row = callRow(arrowOfType(typeOf(fn, sc)).fx, t, sc)
                  if rowMayCaptureNamed(row, sc) then markYieldClosure(c)
                  withCleanupEvidence(row, sc, t.span) { scc =>
                    val evs = evidenceArgs(cleanupRow(row), scc, t.span)
                    callThenClean(Rhs.CallClosure(c, evs ++ as), t, args, as, sc, rowOf(fn))(k)
                  }
                }
              )
            )((generic, at) => openedCall(t, generic, concreteTypes(at, sc), sc)(k))

  /** A call of a closure that is generic, of type `generic`, at the types `at` for the type parameters it owns: their
    * hidden arguments first, then the evidence of its own row.
    */
  private def openedCall(t: Trees.Apply | Trees.Pipe, generic: Type.Generic, at: List[Type], sc: Scope)(k: K): Expr =
    val own = generic.params.map(Type.TypeRef(_, Nil)).zip(at)
    val (fn, args) = callParts(t)
    checkEntries(own).flatMap(_ => hiddenArgs(own)) match
      case Left(why) => unsupported(t.span, s"a call of a generic function ($why)", k)
      case Right(ws) =>
        val callee = GenericCallee(effectRow(zonked(generic)), sc, generic.params.zip(at).toMap)
        expr(fn, sc)(c =>
          callEvidenceWith(fn, args, t, sc, Some(callee), value = true)(k)(as => Rhs.CallClosure(c, ws ++ as))
        )

  /** The function and the arguments of call `t`; a pipe passes its left side first. */
  private[backend] def callParts(t: Trees.Apply | Trees.Pipe): (Tree, List[Tree]) =
    t match
      case Trees.Apply(fn, args, _)                     => (Trees.bare(fn), args)
      case Trees.Pipe(lhs, Trees.Apply(fn, args, _), _) => (Trees.bare(fn), lhs :: args)
      case Trees.Pipe(lhs, fn, _)                       => (Trees.bare(fn), List(lhs))

  private def block(stmts: List[Tree], sc: Scope, of: Option[Tree])(k: K): Expr =
    stmts match
      case Nil                        => k(Atom.UnitC)
      case (l: Trees.LetExpr) :: rest =>
        val tt = typeOf(l.init, sc)
        def bound(body: Scope => Expr) = expr(l.init, sc)(a => bindPattern(l.pattern, Scrutinee(a, tt), sc)(body))
        letCleanup(l, rest, of, sc) match
          case Left(true)   => expr(l.init, sc)(a => droppedValue(a, tt, sc, l.span)(block(rest, sc, of)(k)))
          case Right(owned) =>
            /** The block's value: its last statement's, or unit after a `let` or a nested `fn`. */
            val (rt, result) = rest.lastOption match
              case Some(_: Trees.LetExpr | _: Trees.FnDecl) | None => (CType.Unit, None)
              case Some(e)                                         =>
                /** The owned value the block yields is protected until delivered (`CleanupPlacement.delivering`). */
                (ctype(typeOf(e, sc), e.span), Option.when(ownedArgument(e, sc))(typeOf(e, sc)))
            bound { b =>
              val inner = withPending(patternBinders(l.pattern), rest, b)
              val vars = owned.flatMap((n, t) =>
                inner.env.get(n).map(v =>
                  Cleanups.Pending(patternBinders(l.pattern).find(_._2 == n).fold(l.pattern)(_._1), Nil, v, t)
                )
              )
              exitScoped(vars, rt, inner, l.span, result)((s, ret) => block(rest, s, of)(ret))(k)
            }
          case Left(false) => bound(b => block(rest, withPending(patternBinders(l.pattern), rest, b), of)(k))
      case (f: Trees.FnDecl) :: rest                       => nestedFn(f, sc)(block(rest, _, of)(k))
      case last :: Nil                                     => expr(last, sc)(k)
      case e :: rest if discarded(e, sc, statement = true) =>
        expr(e, sc)(a => droppedValue(a, typeOf(e, sc), sc, e.span)(block(rest, sc, of)(k)))
      case e :: rest => expr(e, sc)(_ => block(rest, sc, of)(k))

  /** Bind `pat` to `s`: binders, `_`, tuple, struct and variant patterns of those. A variant pattern binds the fields of
    * the type's only variant; of a type with several, only where a `match` has decided it: the tree's ([[Decision]])
    * binds what is left, and a case lowered row by row ([[RowByRow]]) binds under `joined`, the type of the case's
    * result, in the branch of a `Switch` on its variant, whose other branches are never taken ([[never]]).
    */
  private[backend] def bindPattern(
      pat: Tree,
      s: Scrutinee,
      sc: Scope,
      joined: Option[CType] = None,
      held: List[Cleanups.Pending] = Nil,
      drops: Boolean = true
  )(k: Scope => Expr): Expr =
    val Scrutinee(a, t) = s
    pat match
      case Trees.BinderPat(name, _) =>
        a match
          case v: Var =>
            val _ = bound.getOrElseUpdate(v.name, name)
            k(sc.bind(name, v))
          case c =>
            val x = fresh(name, c.tpe)
            Expr.Let(x, Rhs.Move(c), k(sc.bind(name, x)))
      case w: Trees.WildcardPat     => if drops then droppedPart(w, a, t, holding(sc, held))(k(sc)) else k(sc)
      case Trees.TuplePat(elems, _) =>
        /** `(A, B)` or `Tuple of (A, B)`; the typer has checked the arity. */
        fields(a, fieldPats(elems, dataOf(t).fold(Nil)(_._2), t, "", pat.span), sc, joined, held, drops)(k)
      case p: Trees.StructDestructurePat =>
        positional(p, t) match
          case v: Trees.DataVariantPat => bindPattern(v, s, sc, joined, held, drops)(k)
          case _                       => unsupportedThen(p.span, "this struct pattern", k(sc))
      case q: Trees.DataVariantPat =>
        val p = dataOf(t).fold(q)((data, _) => retargeted(q, data))
        val bound =
          (types: List[Type]) =>
            fields(a, fieldPats(p.fields.getOrElse(Nil), types, t, p.variant, pat.span), sc, joined, held, drops)(k)
        dataOf(t).filter((data, _) => symbols.variantsOf(data).exists(_.name == p.variant)) match
          case Some((data, dargs)) if symbols.variantsOf(data).size == 1 =>
            bound(fieldTypes(data, dargs, symbols.variantsOf(data).next().id))
          case Some((data, dargs)) if joined.isDefined =>
            val out = fresh("variant", joined.get)
            val branches =
              byVariant(data, dargs)((v, types) => if v == p.variant then bound(types) else never(joined.get))
            Expr.Let(out, Rhs.Switch(a, branches), Expr.Ret(out))
          case _ => unsupportedThen(p.span, "pattern DataVariantPat", k(sc))
      case other => unsupportedThen(other.span, s"pattern ${other.getClass.getSimpleName}", k(sc))

  /** Code of type `t` that the tests before it exclude: a `Switch` with no case, in which reference counting places
    * nothing and the emitter writes `unreachable`, a test build's runtime stopping there.
    */
  private[backend] def never(t: CType): Expr =
    val x = fresh("never", t)
    Expr.Let(x, Rhs.Switch(Atom.UnitC, Nil), Expr.Ret(x))

  /** Each of `pats` with the type and slot of the field it meets of a `t` that is a `variant` with fields of types
    * `types`; a tuple's variant has no name.
    */
  private[backend] def fieldPats(
      pats: List[Tree],
      types: List[Type],
      t: Type,
      variant: String,
      span: Span
  ): List[FieldPat] =
    val tag = dataOf(t).fold(0)((d, _) => symbols.variantsOf(d).indexWhere(_.name == variant).max(0))
    val slots = Layout.fieldsOf(ctype(t, span), types.map(ctype(_, span)), tag, flat)
    pats.zip(types).zip(slots).map { case ((p, ft), at) => FieldPat(p, ft, at) }

  /** Load the fields `pats` bind from `obj`. `held`: the owners still owned besides the pending ones, which a part
    * dropped here protects ([[droppedValue]]). Where a wildcard drops an owned part, every field bound or dropped is
    * loaded first, so that the drop's cleanup also protects its siblings still owned: those bound before it (their
    * binders) and those not yet bound ([[siblings]]). `drops`: false where a pattern is bound again for a guard, whose
    * case, if taken, binds it once more with its drops.
    */
  private[backend] def fields(
      obj: Atom,
      pats: List[FieldPat],
      sc: Scope,
      joined: Option[CType],
      held: List[Cleanups.Pending] = Nil,
      drops: Boolean
  )(k: Scope => Expr): Expr =
    def skipped(f: FieldPat) = f.pat match
      case w: Trees.WildcardPat => !drops || !dropsPart(w, f.tpe, sc)
      case _                    => false
    if !drops || !pats.exists(f => dropsWithin(f.pat)) then
      pats match
        case Nil       => k(sc)
        case f :: rest =>
          if skipped(f) then fields(obj, rest, sc, joined, drops = drops)(k)
          else
            loadField(obj, f)(
              bindPattern(f.pat, _, sc, joined, drops = drops)(fields(obj, rest, _, joined, drops = drops)(k))
            )
    else
      val used = pats.filterNot(skipped)
      def loadAll(
          fs: List[FieldPat],
          acc: List[(FieldPat, Scrutinee)]
      )(body: List[(FieldPat, Scrutinee)] => Expr): Expr =
        fs match
          case Nil       => body(acc.reverse)
          case f :: more => loadField(obj, f)(x => loadAll(more, (f, x) :: acc)(body))
      def bindEach(fs: List[(FieldPat, Scrutinee)], done: List[Cleanups.Pending], s: Scope): Expr =
        fs match
          case Nil            => k(s)
          case (f, x) :: more =>
            val later = more.map((g, y) => Cleanups.Pending(g.pat, Nil, y.value, y.tpe))
            bindPattern(f.pat, x, s, joined, siblings(held ++ done ++ later, s)) { bound =>
              bindEach(more, done ++ boundOwners(f.pat, bound), bound)
            }
      loadAll(used, Nil)(bindEach(_, Nil, sc))

  /** Whether a call site of the code being lowered, which asks for baseline version `of` at the
    * type arguments `types`, calls the clone for them: if they are all known, the site requests
    * the clone (Rule CM5.4), and it calls it if the key is chosen. The key is the types' text.
    */
  private[backend] def specialised(of: String, types: List[Type], force: Boolean = false): Option[String] =
    Option.when(types.nonEmpty && types.forall(typeParamsIn(_).isEmpty))(types.map(symbols.render(_)).mkString(","))
      .flatMap { key =>
        requests += Request(owner.value, of, key)
        if force then needed += ((of, key))
        Option.when(chosen((of, key)))(key)
      }

  /** A lambda becomes a code function taking the closure first; its captures ([[closure]]) are
    * loaded from the closure on entry. The code of one whose row is empty is in `pureCode`.
    */
  private def lambda(l: Trees.LambdaExpr, sc: Scope)(k: K): Expr =
    val of = typeOf(l, sc)
    val own = ownHidden(of)
    val (paramTypes, ret, row) = of.function match
      case Type.ArrowType(lhs, r, fx) => (Members.params(lhs), r, Some(fx.effects.filterNot(emptyRowVariable)))
      case _                          => (Nil, Type.UnitType, None)
    val entry = Entry(expanded(rowOf(l), sc), sc)
    val (params, inner0) = withParams(l.params.map(_.name).zip(paramTypes.map(ctype(_, l.span))), sc)
    params.zip(paramTypes).foreach((p, t) => typed(p, t, l.span))
    val inner = entry.scope(inner0).copy(pending = Nil)
    closure(
      own ++ entry.hidden ++ params,
      entry.read(tailCleaned(l.body, inner, Some(l), None, ctype(ret, l.span))),
      ctype(ret, l.span),
      row.exists(_.isEmpty),
      diag = Some(s"lambda @ ${diagLocation(l.span)}")
    )(k)

  /** A row variable that stands for no effect: solved to none, or left to what no value ever had. */
  private[backend] def emptyRowVariable(e: fixed.core.EffectBound): Boolean =
    def empty(t: Type): Boolean = unit.typing.fold(t)(_.unifier.resolve(t)) match
      case Type.TypeVar(_) | Type.UnitType => true
      case Type.TupleType(items)           => items.forall(empty)
      case _                               => false
    symbols(e.sym).kind == SymKind.TypeParam && e.args.forall(empty)

  /** Fresh variables for parameters `named`, and `sc` with them bound. */
  private[backend] def withParams(named: List[(String, CType)], sc: Scope): (List[Var], Scope) =
    val params = named.map((n, t) => fresh(n, t))
    (params, named.map(_._1).zip(params).foldLeft(sc)((s, np) => s.bind(np._1, np._2)))

  /** The constructor and the fields of the auto-flat-struct `t` represents, if it is one. */
  protected def productFields(t: Type): Option[(String, List[(String, Type)])] =
    t match
      case Type.CapRef(c, args, _) => represent.constructor(c).map(_.name -> represent.fields(c, args))
      case _                       => None

  /** A data type and its arguments: a data reference, a tuple (the prelude's `Tuple`) or an unfold layer. */
  private[backend] def dataOf(t: Type): Option[(SymbolId, List[Type])] =
    t match
      case Type.TypeRef(id, args) if symbols(id).kind == SymKind.Data && !isByteBuffer(t) && !isSuppressedEntry(t) =>
        Some(id -> args)
      case Type.TupleType(ts)     => symbols.prelude.get("Tuple").map(_ -> ts)
      case Type.Layer(d, args, _) => Some(d -> args)
      case _                      => None

  /** A `SuppressedFailure`: an opaque cell the runtime builds and reads (`fx_abort`), no data type. */
  private[backend] def isSuppressedEntry(t: Type): Boolean = t match
    case Type.TypeRef(id, Nil) => symbols.prelude.get("SuppressedFailure").contains(id)
    case _                     => false

  /** A variant's field types for data arguments `args`; inside a layer, recursive fields hold the seed. */
  private[backend] def fieldTypes(data: SymbolId, args: List[Type], variant: SymbolId): List[Type] =
    val sigma = symbols.argumentsOf(data, args)
    symbols.fieldsOf(variant).map(f => concrete(f.info, sigma)).toList

  /** The field types of each variant of `data` for the arguments `args`. */
  private[backend] def variantTypes(data: SymbolId, args: List[Type]): List[List[Type]] =
    symbols.variantsOf(data).toList.map(v => fieldTypes(data, args, v.id))

  /** Evaluate `ts` left to right, owned values among them cleaned if a later one aborts ([[protectedArgs]]). */
  private[backend] def all(ts: List[Tree], sc: Scope)(k: List[Atom] => Expr): Expr = protectedArgs(ts, sc)(k)

  /** Bind `rhs` to a fresh variable of `t`'s type and continue with it. */
  private[backend] def bind(rhs: Rhs, t: Tree, sc: Scope)(k: K): Expr =
    val tt = typeOf(t, sc)
    val x = typed(fresh("t", ctype(tt, t.span)), tt, t.span)
    Expr.Let(x, rhs, k(x))

  /** Record `x`'s typer type and span; returns `x`. */
  private[backend] def typed(x: Var, t: Type, span: Span): Var =
    types(x.name) = t
    spans(x.name) = span
    x

  /** The type of slot `slot` of a value of type `t` (the words of its fields in declaration order, `Layout.slots`),
    * when every variant that has the slot agrees on it.
    */
  def slotType(t: Type, slot: Int): Option[Type] =
    if flat && openData(t).isDefined then
      val (tag, i) = Layout.inVariant(slot)
      dataOf(t).flatMap((d, args) =>
        symbols.variantsOf(d).toList.lift(tag).flatMap(v => fieldTypes(d, args, v.id).lift(i))
      )
    else
      dataOf(t).flatMap { (data, args) =>
        val candidates =
          symbols.variantsOf(data).toList.flatMap(v =>
            cellTypes(fieldTypes(data, args, v.id)).lift(slot).flatten
          ).distinct
        candidates match
          case List(only) => Some(only)
          case _          => None
      }

  /** The type of each slot of a cell with `fields`, but of one whose word is not all of one type. */
  private def cellTypes(fields: List[Type]): List[Option[Type]] =
    fields.map(wordTypes).flatMap(ws => if ws.sizeIs <= Layout.most(fields.size) then ws else List(None))

  /** The number of payload slots of variant `tag` of a value of type `t`; none for an immediate or a flat value,
    * which has no cell to reuse. An open instance has them where its witness says it is a cell; its
    * reuse token is taken only there ([[Rc]]), and nowhere where values are flat.
    */
  def cellSize(t: Type, tag: Int): Option[Int] =
    dataOf(t).filter(_ => immediate(t).isEmpty && flatOf(t).isEmpty && !(flat && openData(t).isDefined))
      .flatMap((data, args) =>
        symbols.variantsOf(data).toList.lift(tag).map(v => cellTypes(fieldTypes(data, args, v.id)).size)
      )

  private[backend] def fresh(base: String, t: CType): Var = Var(s"$base.${ids.next()}", t)

  private[backend] def typeOf(t: Tree, sc: Scope): Type = typeAt(declared(t).getOrElse(Type.NeverType), sc)

  private def declared(t: Tree): Option[Type] = Option(clauseTails.get(t)).orElse(unit.typeOf(t))

  /** A typer type `t` at the scope's concrete types. */
  private[backend] def typeAt(t: Type, sc: Scope): Type = concrete(t, sc.sigma, sc.bounds)

  /** `t` at the instance's concrete types, with capability bounds replaced by their representation. A
    * type parameter written with arguments (`C of T`, the result of a `map` on a `C is Functor`) is the type it stands
    * for with these as its last arguments, where that type takes them and the typer knows them (`T.empty` fixes none).
    */
  private[backend] def concrete(t: Type, sigma: Sigma, bounds: Map[Type, Type] = Map.empty): Type =
    def subst(x: Type, seen: Set[SymbolId]): Type =
      x match
        case Type.TypeRef(p, args) if sigma.contains(p) && !seen(p) =>
          val s = sigma(p)
          if s == x then x
          else
            val replaced = subst(s, seen + p)
            if args.isEmpty || !args.forall(fixed.typer.Members.settled) then replaced
            else
              replaced match
                case Type.TypeRef(d, dargs)
                    if symbols(d).kind == SymKind.Data &&
                      symbols.parametersOf(d).size == args.size + dargs.dropRight(args.size).size =>
                  Type.TypeRef(d, dargs.dropRight(args.size) ++ args.map(subst(_, seen)))
                case other => other
        case other => other.mapChildren(subst(_, seen))
    represent(subst(fixed.typer.Members.replaced(t, bounds), Set.empty))

  /** The top-level function that `name` refers to in the scope of the code being lowered. */
  private[backend] def fnNamed(name: String): Option[SymbolId] = globals.get(name).filter(symbols(_).kind == SymKind.Fn)

  private[backend] def ctype(t: Type, span: Span): CType =
    Scalars.scalar(t).getOrElse(t match
      case _ if arrayElement(t).isDefined => CType.Boxed

      /** Pointer or immediate: Rule CM3.5 as [[Immediates]] applies it to the data type. */
      case _ if isByteBuffer(t) || dataOf(t).isDefined =>
        arrayFields(t, span)
        immediate(t).orElse(openData(t).map(_ => CType.Slot(instanceWitness(t).name))).orElse(flatOf(t))
          .getOrElse(CType.Boxed)
      case _ if isTypeParam(t)                                        => CType.Slot(witnessVar(t).name)
      case _: (Type.ArrowType | Type.Generic)                         => CType.Boxed
      case _ if isSuppressedEntry(t)                                  => CType.Boxed
      case Type.CapRef(c, _, _) if represent.constructor(c).isDefined => CType.Boxed
      case _                                                          =>
        problems += problem(DiagCode.B005, span, s"values of type ${symbols.render(t)} are not supported yet");
        CType.Unit)

  /** Report `what` as a problem of the code being lowered (`B005`). */
  private[backend] def report(what: String): Unit = problems += problem(DiagCode.B005, Span.NoSpan, what)

  private[backend] def unsupportedThen(span: Span, what: String, rest: => Expr): Expr =
    problems += problem(DiagCode.B005, span, s"$what is not supported by the backend slice yet")
    rest

  private[backend] def unsupported(span: Span, what: String, k: K): Expr = unsupportedThen(span, what, k(Atom.UnitC))

  /** A problem in the prelude's code is at its span in the prelude's file; one with no span says where it is. */
  private[backend] def problem(code: DiagCode, span: Span, message: String): Diagnostic =
    val where = if inPrelude.value && span == Span.NoSpan then "in the prelude: " else ""
    Diagnostic(Severity.Error, code, span, where + message)
