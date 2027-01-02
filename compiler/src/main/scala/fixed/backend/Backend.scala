package fixed.backend

import java.nio.file.{Files, Path, StandardCopyOption}

import scala.jdk.CollectionConverters.*
import scala.sys.process.{Process, ProcessLogger}
import scala.util.Using

import fixed.ast.Trees.SatisfiesDecl
import fixed.core.*
import fixed.diagnostics.*
import fixed.source.Span
import fixed.stack.Deep

/** Versioned Core and what M10 inferred about it; `fips` are the `fip fn` instances, `candidates`
  * the clone candidates of each function, on both axes, `typeClones` each clone of the type
  * axis with the function it is a clone of and its key, and `immediates` each data type lowered
  * with its layout if it is an immediate, and why (`Immediates`). `arithmetic` holds the ids of
  * `Overflow` and `DivideByZero` in a package and where a `handle` names one, so that a failed check aborts to it
  * ([[Arith]]) instead of ending the program. `described` names a variable in a diagnostic, as the
  * program wrote it ([[Lower.described]]). `nested` names the code of each nested `fip fn` and gives its position, and
  * `unlowered` says why each extra root of the `fip` check did not lower ([[Lower.roots]]), and `unevaluated` why each
  * constant the program uses is not static data ([[Constants]]). `infer` gives the demands of other code with the same
  * variables, for a check that a copy of a function does no more with a parameter than `demands` says (`CopyNeeds`).
  */
final case class Analysed(
    fns: List[Fn],
    candidates: Map[String, List[Candidate]],
    demands: DemandTable,
    memory: MemoryTable,
    fips: Map[String, fixed.ast.Trees.Fip],
    spans: String => Span,
    typeClones: Map[String, (String, String)] = Map.empty,
    immediates: List[(String, String, String)] = Nil,
    arithmetic: Option[(Long, Long)] = None,
    unfused: Map[String, List[(String, String)]] = Map.empty,
    described: String => Option[String] = _ => None,
    fields: (String, Option[Int]) => Either[String, List[(Int, String)]] = (_, _) => Right(Nil),
    nested: Map[String, (String, Span)] = Map.empty,
    unlowered: Map[String, String] = Map.empty,
    named: String => Option[String] = _ => None,
    unowned: Set[(String, String)] = Set.empty,
    valued: String => Option[String] = _ => None,
    nestedNames: Map[String, String] = Map.empty,
    diagnosticWitnesses: Map[String, (String, CType)] = Map.empty,
    diagnosticNames: Map[String, String] = Map.empty,
    diverging: Set[String] = Set.empty,
    failureKeys: Map[BigInt, String] = Map.empty,
    closures: Dispatch.Closures = Dispatch.Closures(),
    pkg: String = "",
    unevaluated: Map[String, String] = Map.empty,
    needs: Map[String, List[(Int, Int)]] = Map.empty,
    flat: Boolean = false,
    /** The places of the capabilities in `satisfies` clauses: a member that the compiler makes stands there. */
    clauses: Set[Span] = Set.empty,
    /** The code of the associative operations that lanes may regroup, each with the code of its identity. */
    laws: Map[String, String] = Map.empty,
    /** What a package ships for a link to compile with its callers. */
    early: Option[Early] = None,
    /** The functions of imported packages whose code this has copies of, by package. */
    copied: Map[String, Set[String]] = Map.empty,
    infer: List[Fn] => DemandTable = Demands.untyped(_).run()
):
  /** Function `f` as a diagnostic names it: a nested function by its name in the source. */
  def shown(fn: String): String =
    val f = Regions.origin(fn)
    nestedNames.collectFirst {
      case (c, name) if f.startsWith(c) && !f.lift(c.length).exists(_.isDigit) =>
        name + f.drop(c.length).replace("@direct", "")
    }.getOrElse(f)

/** A build mode (`spec/compilation_model.md` Rule CM5.7), by the clone budget `B` it gives each
  * function (Rule CM5.3). Every mode builds baseline versions (Rule CM3.1) and the mandatory
  * versions: `fip` bodies, which have no shared entry, and the clones a `fip` body needs. The
  * default mode adds clones chosen by score within the reference budget; `--no-specialise` has
  * budget 0, so it adds none, nor a copy of [[Kept]]; `--budget <n>` sets the budget for measurement;
  * `--no-ownership-clones` keeps the clones of the type axis and chooses none of the ownership
  * axis nor a copy of [[Kept]], so that the two can be compared; `--no-frames` keeps every cell on the heap ([[Frames]]);
  * `--no-fusion` builds the structure between an `unfold` and its `fold` ([[Fusion]]), against the
  * rule, to measure what fusion removes; with `scalar` off (`--no-scalar`, for measurement, and tests of the passes it would bypass)
  * every cell that is only read is still built ([[ScalarReplace]]); `--no-parallel` builds a program that never forks
  * ([[Lanes]]), with the same results; with `flat` off (`--no-flat-values`, for measurement), a
  * record or a variant is a cell and not the words of its fields ([[FlatValues]]); with `recursiveInline` off
  * (`--no-recursive-inline`, for differential testing and measurement), bounded self-inlining and dominating
  * pure-call sharing are skipped ([[RecursiveInline]]), and continuation frames are not merged ([[YieldRests]]); with
  * `localClauses` off (`--no-local-clauses`), no handler runs its clauses without a saved continuation
  * ([[LocalClauses]]); with `loans` off (`--no-loans`, `--dev`) no frame cell borrows ([[Loans]]), and with `frameReuse`
  * off (`--no-frame-reuse`) none goes to a function that rebuilds it in place ([[Frames]]), all three for measurement and
  * differential testing; with `fuseImports` (`--fuse-imports`) lists fuse with the code of imported packages, which a
  * package then has copies of ([[ImportFusion]]). With `internal` off (the
  * `--stats` build) every function keeps external linkage ([[EmitLLVM.linkage]]), so that `perf`
  * and `objdump` see each one.
  */
final case class Mode(
    budget: Int,
    steps: Option[Int] = Some(Steps.defaultSize),
    ownership: Boolean = true,
    frames: Boolean = true,
    fusion: Boolean = true,
    internal: Boolean = true,
    scalar: Boolean = true,
    parallel: Boolean = true,
    selections: Map[List[SymbolId], SymbolId] = Map.empty,
    flat: Boolean = true,
    recursiveInline: Boolean = true,
    loans: Boolean = true,
    frameReuse: Boolean = true,
    localClauses: Boolean = true,
    fuseImports: Boolean = false
):

  /** This mode for a build for `target`: a GPU runs one lane (`spec/memory_management.md` Rule MM16.4). */
  def on(target: Option[String]): Mode =
    if target.exists(_.startsWith("amdgcn")) then copy(parallel = false) else this

object Mode:
  val Default: Mode = Mode(Versions.budget)
  val NoSpecialise: Mode = Mode(0)

/** The backend slice's entry points (`docs/plans/phase-4.0-backend-slice.md`): a checked unit to
  * LLVM IR, and LLVM IR plus the C runtime to an executable through `clang` — native, or
  * cross-compiled, WebAssembly included.
  */
object Backend:

  /** LLVM IR for `unit`, which must have passed the typer without errors. */
  def compile(unit: Checked, mode: Mode = Mode.Default): Either[List[Diagnostic], String] =
    build(unit, mode).map(_._2)

  /** The warnings of the build of `unit` and its LLVM IR, or its problems, warnings included. The `fip` contract
    * is judged on the analysis of the default mode, whatever `mode` builds: it is the source's. A `fip fn` that
    * `main` does not reach is judged too, lowered as an extra root of that analysis only, so that it adds nothing
    * to the program built; one the check has no code for is `W114` ([[FipCheck.unchecked]]).
    */
  def build(unit: Checked, mode: Mode = Mode.Default): Either[List[Diagnostic], (List[Diagnostic], String)] =
    linkages(unit, mode).map((warnings, ir) => warnings -> ir(mode.internal))

  /** [[build]] with the LLVM IR for either linkage of the program's functions ([[Mode.internal]], not read here): the
    * tests build both from one analysis. `verdict`: the mode whose analysis the `fip` check judges, another one in
    * tests of what it says of cells.
    */
  private[backend] def linkages(
      unit: Checked,
      mode: Mode,
      verdict: Mode = Mode.Default
  ): Either[List[Diagnostic], (List[Diagnostic], Boolean => String)] =
    Deep.run {
      val declared = FipCheck.declared(unit)
      def of(m: Mode, roots: List[String], owning: Boolean = true) =
        analyse(
          unit,
          m.budget,
          m.ownership,
          m.fusion,
          m.scalar,
          m.steps,
          roots = roots,
          checking = declared.nonEmpty,
          selections = m.selections,
          owning = owning,
          flat = m.flat,
          recursiveInline = m.recursiveInline,
          localClauses = m.localClauses
        )
      of(mode, Nil).flatMap { a =>
        val roots = declared.collect { case FipCheck.Declared(f, _, false, None) if !a.fips.contains(f) => f }
        val other =
          mode.copy(
            frames = true,
            internal = true,
            parallel = true,
            selections = Map.empty,
            loans = true,
            frameReuse = true
          ) != verdict
        val asks = a.fips.nonEmpty || a.fns.exists(f => Forks.lane(f.name))
        val judged =
          if roots.nonEmpty || (asks && other) then
            judge(of(verdict.copy(selections = mode.selections), _), roots).map(Some(_))
          else Right(None)
        judged.flatMap { j =>
          val warnings = FipCheck.unchecked(declared, j.getOrElse(a)) ++ Constants.warnings(unit, a)

          /** `--no-scalar` keeps cells that the analysis judged does not have, and one may still hold what a call gives
            * a `fip fn`: the code of each then tests counts, as any other function's.
            */
          val safe = if !mode.scalar && a.unowned.nonEmpty then of(mode, Nil, owning = false) else Right(a)
          safe.flatMap(emitted(
            _,
            mode.frames,
            j,
            mode.parallel,
            loans = mode.loans,
            frameReuse = mode.frameReuse
          )).map(warnings -> _).left.map(_ ++
            warnings)
        }
      }
    }

  /** The analysis `of` the extra roots `roots` gives. A root that fails outside its own lowering (in fusion, or in
    * scalar replacement) fails it whole: each root that fails alone is then left out, as unlowered with its first
    * problem, and the rest analysed again.
    */
  private def judge(of: List[String] => Either[List[Diagnostic], Analysed], roots: List[String]) =
    of(roots).left.flatMap { ds =>
      val failing = roots.flatMap(r => of(List(r)).left.toOption.map(ds => r -> ds.head.message)).toMap
      if failing.isEmpty then Left(ds)
      else of(roots.filterNot(failing.contains)).map(j => j.copy(unlowered = j.unlowered ++ failing))
    }

  /** LLVM IR for analysed Core: the `fip` check, erasure and borrowing, frame placement unless
    * `frames` is off, abort tests, reference counting, no hole marker in a function proved unable
    * to abort ([[Aborts.total]]); the functions but the entry `internal` unless `internal` is off.
    * The `fip` check reads `judged`, the default mode's analysis, where it is not `a`.
    */
  def emit(
      a: Analysed,
      frames: Boolean = true,
      internal: Boolean = true,
      judged: Option[Analysed] = None,
      exports: Map[String, String] = Map.empty,
      parallel: Boolean = true,
      frameReuse: Boolean = true
  ): Either[List[Diagnostic], String] =
    val (floored, entries) = Exports.floor(a, exports)
    emitted(floored, frames, judged, parallel, entries, frameReuse = frameReuse).map(_(internal))

  /** [[emit]] for either value of its `internal`. */
  private def emitted(
      a: Analysed,
      frames: Boolean,
      judged: Option[Analysed],
      parallel: Boolean,
      exports: Map[String, String] = Map.empty,
      loans: Boolean = true,
      frameReuse: Boolean
  ): Either[List[Diagnostic], Boolean => String] =
    Deep.run {
      val j = judged.getOrElse(a)
      FipCheck(j) match
        case Nil =>
          val built = Lending(a, frames, exports.keySet, loans, frameReuse)
          val total = Aborts.total(built.placed.fns, a.arithmetic.isDefined, a.pkg.nonEmpty)
          val lanes = if parallel then Lanes(built) else Map.empty
          val forks = if parallel then Forks(Reductions(built, total))
          else Forks.Built(built.placed, built.counted, total)

          /** The code the check reads: the code built, or the default mode's analysis's (`judged`) with frames placed
            * whatever the build says: the contract is the source's. A `fip fn` owns its parameters in both ([[Consume]]).
            */
          lazy val read = if judged.isEmpty && frames then built else Lending(j, frames = true, exports.keySet)
          val refused = if j.fns.exists(f => Forks.lane(f.name)) then Forks.refusals(read) else Nil
          (if j.fips.isEmpty then refused
           else
             (FipHeap(read.a, read.placed) ++ FipCheck.counts(read.a, read.counted)).distinct ++
               FipCalls(read) ++ refused
          ) match
            case Nil =>
              val entries = exports.map((f, symbol) => forks.second.getOrElse(f, f) -> symbol)

              /** A final binary has only the code that runs, and an inliner that counts calls sees no others. A witness
                * names the printer of its type. A library keeps all it has.
                */
              lazy val linked =
                if a.fns.exists(_.name == "main") then
                  forks.from(entries.keySet ++ a.diagnosticWitnesses.values.map(_._1) + "main")
                else forks
              Right(internal =>
                val run = if internal then linked else forks
                Deep.run(EmitLLVM(
                  run.placed,
                  internal,
                  a.arithmetic,
                  forks.total,
                  a.diagnosticWitnesses,
                  a.diagnosticNames,
                  entries,
                  a.failureKeys,
                  lanes,
                  run.offers,
                  a.pkg,
                  a.flat
                ).program(run.counted))
              )
            case problems => Left(problems)
        case problems => Left(problems)
    }

  /** Whether code that `main` reaches installs a handler. A `handle` no such code runs handles nothing: the
    * prelude's `arithmeticOrNone`, lowered for a table of `Numeric` that the clones of the type axis leave unused,
    * must not put the program's arithmetic under [[Aborts]].
    *
    * ponytail: a reached handler of any effect counts; ask which effects it names if a program that handles
    * another effect should keep its arithmetic outside [[Aborts]].
    */
  private def handles(fns: List[Fn]): Boolean =
    val byName = fns.map(f => f.name -> f).toMap
    val reached = if byName.contains("main") then Core.reach(Set("main"), byName).toList.flatMap(byName.get) else fns
    reached.exists(f =>
      Core.lets(f.body).exists {
        case (_, _: Rhs.Catch) => true
        case _                 => false
      }
    )

  /** `p` with its code reference-counted. No function that code outside it calls (`exported`), and none of a `fip fn`'s
    * versions, lends its result, nor one that builds it in its caller's area.
    */
  private[backend] def counted(p: Lending.Prepared, exported: Set[String]): Lending.Prepared =
    val fns =
      Aborts(CurrentHandlers.restored(p.placed.fns, p.a.pkg.nonEmpty), p.a.arithmetic.isDefined, p.a.pkg.nonEmpty)
    val unseen = Results.unseen(fns) ++ exported
    val owning = (f: String) =>
      unseen(f) || p.placed.takes(f) || Consume.fip(p.a, p.placed.origin(f)) || Consume.fip(p.a, p.version(f))
    val lends = Results(fns, p.lent, owning).withDefaultValue(Set.empty)
    p.copy(
      counted = Digits(fns.map { f =>
        def of(m: Map[String, Set[String]]) = m.getOrElse(f.name, Set.empty)
        Rc(f, p.lent, of(p.placed.frame), lends = lends, borrowing = of(p.placed.borrowing))
      }),
      lends = lends
    )

  /** Versioned Core with its demands and memory facts (3.4.M2–M4): baseline versions, clones of the
    * type axis ([[Specialise]]), copies of loops for the closures they call ([[Steps]]), then shared
    * versions and clones of the ownership axis
    * ([[Versions]]), within one clone budget `budget` per function (`spec/compilation_model.md`
    * Rule CM5.3). A clone of the type axis that no call reaches once the ownership axis is chosen is
    * reported as `unused`; one reached through its copies for known closures ([[Steps]]) is used.
    * `roots` are lowered besides `main`; with `checking`, for a program with a `fip fn`, nested `fip fn`s are `fip` to
    * versioning and nested parameters are typed ([[Lower]]), in the analysis built as in the one judged. Without
    * `owning`, versioning treats a `fip fn` as any other function.
    */
  def analyse(
      unit: Checked,
      budget: Int = Versions.budget,
      ownership: Boolean = true,
      fusion: Boolean = true,
      scalar: Boolean = true,
      steps: Option[Int] = Some(Steps.defaultSize),
      selections: Map[List[SymbolId], SymbolId] = Map.empty,
      roots: List[String] = Nil,
      checking: Boolean = false,
      owning: Boolean = true,
      flat: Boolean = true,
      recursiveInline: Boolean = true,
      localClauses: Boolean = true,
      imports: List[ImportFusion.Import] = Nil
  ): Either[List[Diagnostic], Analysed] = Deep.run {
    Specialise(unit, budget, fusion, scalar, roots, checking, selections, flat).flatMap { s =>
      val passes = Passes(budget, ownership, steps, owning, recursiveInline, localClauses)
      val early = unit.packageName.filter(_ => fusion).flatMap(Early.of(s.fns, s.lower, _))
      val joined =
        for
          pkg <- unit.packageName if fusion && flat
          made <- ImportFusion(s.fns, s.lower, pkg, imports)
        yield made
      val fns = joined.fold(s.fns)(_.fns)
      val fused = if fusion then CodataFusion(fns, s.lower) else fns
      analysed(unit, s, fused, roots, passes).map(
        _.copy(early = early, copied = joined.fold(Map.empty[String, Set[String]])(_.copied))
      )
    }
  }

  /** A program that a link compiled as one: its LLVM IR, and its packages, that of `main` first; and the modules
    * `beside` it, by package, of the functions that it calls as their packages compiled them.
    */
  final private[fixed] case class Linked(ir: String, packages: List[String], beside: List[(String, String)] = Nil):
    private def all = ir :: beside.map(_._2)

    /** A module for each package, or one for the program where there are others `beside` it.
      *
      * ponytail: an edit then compiles the whole program again; divide it as well if such links are slow.
      */
    def units: Option[List[(String, String)]] =
      if beside.isEmpty then Some(LinkUnits(ir, packages))
      else
        ClosureLink.units(all).toOption.map((own, calls) =>
          ("fx-program" :: beside.map(_._1)).zip(own) :+ ("fx-calls" -> calls)
        )

    /** The modules for a link that makes one of all. */
    def modules: Either[String, List[String]] = if beside.isEmpty then Right(List(ir)) else ClosureLink(all)

  /** The program of packages `parts` compiled as one from the Core they ship ([[Early]]), or why it is not. `unit` is a
    * program without code, or a package of the name given. What a part has no such Core of is called in `compiled`, the
    * LLVM IR of each package; the rest is then compiled as a package is, which does not see all that runs.
    */
  def fused(
      parts: List[Early],
      unit: Option[String] => Checked,
      internal: Boolean,
      compiled: Map[String, String] = Map.empty
  ): Either[String, Linked] = Deep.run {
    for
      made <- Early.linked(parts, (shapes, first) => Lower(unit(None), flat = true, known = shapes, firstId = first))
      beside <- LinkUnits.beside(made.compiled, compiled)
      s = Specialise.Result(made.lower, made.fns, Map.empty, Map.empty)
      said = (ds: List[Diagnostic]) => ds.map(_.message).mkString("; ")
      whole = unit(Option.when(made.compiled.nonEmpty)("<link>"))
      a <- analysed(whole, s, CodataFusion(made.fns, made.lower), Nil, Passes(captures = false)).left.map(said)
      ir <- emit(a, frames = true, internal = internal).left.map(said)
    yield Linked(ir, Early.ordered(parts).map(_.pkg), beside)
  }

  /** The settings of the passes after fusion, as [[analyse]] takes them. `captures`: whether what a package calls may
    * capture its continuation.
    */
  final private case class Passes(
      budget: Int = Versions.budget,
      ownership: Boolean = true,
      steps: Option[Int] = Some(Steps.defaultSize),
      owning: Boolean = true,
      recursiveInline: Boolean = true,
      localClauses: Boolean = true,
      captures: Boolean = true
  )

  /** [[analyse]] after lowering and fusion, which made `fused` of the functions of `s`. */
  private def analysed(
      unit: Checked,
      s: Specialise.Result,
      fused: List[Fn],
      roots: List[String],
      passes: Passes
  ): Either[List[Diagnostic], Analysed] =
    import passes.*
    val lower = s.lower
    val flat = lower.flat
    val looked = HandlerBorders.looked(fused)
    for words <- if flat then FlatValues(looked, lower) else Right(looked)
    yield
      val spans = (v: String) => lower.spans.getOrElse(v, Span.NoSpan)
      val versionRoots =
        (roots.filterNot(lower.unlowered.contains) ++ lower.diagnosticRoots ++ lower.nestedFips.keys).distinct
      val (evaluated, unevaluated) = Constants(words, Constants.declared(unit).keySet, unit.constantSteps)
      val lifted = Lifted(evaluated, versionRoots.toSet)
      val copied = Steps(lifted, lower.fips.contains, steps, Some(lower)).map(Retests(_))
      val closures = Dispatch.closures(copied, versionRoots)
      val called =
        if unit.packageName.nonEmpty then copied
        else Dispatch(copied, closures, lower.diagnosticNames.get)
      val fip = (f: String) => lower.fips.contains(f) || lower.nestedFips.contains(Steps.origin(f))
      val spread = Forwarders(fip, if flat then FlatValues.spread(called) else called)
      val inFip = Core.reach(spread.map(_.name).filter(fip).toSet, spread.map(f => f.name -> f).toMap)
      val split = FirstStep(spread, inFip)
      val apart = split.flatMap(f => if inFip(f.name) then List(f) else Forks.apart(f))
      val trackedType = fixed.qtt.Ownership.ownershipTracked(unit.symbols, lower.represent(_))
      val tracked = (v: String) => lower.types.get(v).exists(trackedType)
      val copyMeta = (from: Atom.Var, to: Atom.Var) =>
        lower.types.get(from.name).foreach(lower.types(to.name) = _)
        lower.spans.get(from.name).foreach(lower.spans(to.name) = _)
        if lower.yieldTables(from.name) then lower.yieldTables += to.name
      val running = (fns: List[Fn]) => Core.running(fns, versionRoots)
      val inlined =
        if !recursiveInline then apart
        else
          Spines(
            apart,
            tracked,
            copyMeta,
            f => lower.foldLoops(Steps.origin(f)),
            f => inFip(f) || Forks.lane(f)
          ).run(running)
      val yielding = if unit.packageName.isEmpty && recursiveInline then
        Yields.yieldingFunctions(inlined, lower.yieldSites.toMap, lower.yieldTables.toSet)
      else Set.empty[String]
      val (rebuilt, grown) =
        if unit.packageName.nonEmpty || !recursiveInline then (inlined, Set.empty[String])
        else
          val size = (v: Atom.Var, tag: Int) => lower.types.get(v.name).flatMap(lower.cellSize(_, tag))
          Rebuilds(inlined, f => inFip(f) || Forks.lane(f) || yielding(f), size, tracked, copyMeta)
            .run(running)
      val rested = YieldRests.Mover(rebuilt, yielding, f => inFip(f) || Forks.lane(f), tracked, copyMeta).run()
      val id = (name: String) => unit.symbols.prelude(name).toInt.toLong
      val direct =
        if yielding.isEmpty || !localClauses then rested
        else
          val (sites, checks) = (lower.yieldSites.toMap, Set("Overflow", "DivideByZero").map(e => BigInt(id(e))))
          LocalClauses(
            rested,
            Yields.yieldingFunctions(rested, sites, lower.yieldTables.toSet),
            sites,
            f => inFip(f) || Forks.lane(f),
            tracked,
            checks,
            copyMeta
          ).run(running)
      val expanded = if recursiveInline then RecursiveInline(direct, inFip, tracked, copyMeta, running) else direct
      val cleaned = if unit.packageName.nonEmpty then expanded else CurrentHandlers.stripUnusedEvidence(expanded)
      val fns =
        Yields(
          cleaned,
          captures && unit.packageName.nonEmpty,
          lower.yieldSites.toMap,
          lower.yieldClosures.toSet,
          lower.yieldTables.toSet,
          lower.flat,
          running(cleaned)
        )

      /** A part's type by name, without effect rows: one cell passes for `V of (u64 -> u64)` and for the same with a
        * wider row, and its parts have one name. A type parameter with a data type's name, as `T` of the prelude's
        * code beside a program's `data T`, is `'T`: its values do not have the other's cells.
        */
      val datas = unit.symbols.denotations.filter(_.kind == SymKind.Data).map(_.name).toSet
      def key(t: Type): Type = t match
        case Type.TypeRef(p, _) if unit.symbols(p).kind == SymKind.TypeParam && datas(unit.symbols(p).name) =>
          Type.PrimType(s"'${unit.symbols.render(t)}")
        case a: Type.ArrowType => a.copy(fx = EffectRow.empty).mapChildren(key)
        case other             => other.mapChildren(key)
      val render = (t: Type) => unit.symbols.render(key(t))
      val (demands, table, byKey) = Demands.analyse(lower, fns, render)
      val typeClones = lower.typeClones.toMap
      val known = (k: String) => byKey.get(k).exists(lower.known)
      val owns = (f: String) => owning && lower.fips.contains(f)
      lazy val before = s.fns.map(f => f.name -> Core.lets(f.body).size).toMap
      val sizes = (f: String) => before.getOrElse(f, 0)
      val versions =
        Versions(demands, table, fns, owns, budget, typeClones, s.spent, known, ownership, versionRoots, sizes, grown)
      val versioned = versions.run()
      val placed = running(apart) -- running(direct)
      val present = (placed ++ versioned.map(_.name)).map(Steps.origin)
      val cloneNamed = typeClones.toList.groupMap(_._2)(_._1)
      val typeAxis = s.candidates.map((f, cs) =>
        f -> cs.map(c =>
          if c.reason.isEmpty && !cloneNamed.get((f, c.key)).exists(_.exists(present)) then c.copy(reason = "unused")
          else c
        )
      )
      val candidates = Core.merge(typeAxis, versions.candidates)(_ ++ _).view.mapValues(_.sortBy(_.key)).toMap
      val all = Kept(versioned, fip, table, lanesOnly = !ownership || budget <= 0)
      val memory = Memory(all, table, spans, closures.built).run()

      /** A package does not see who calls it, or what a function that it calls is given: another one may handle it. */
      val aborts = unit.packageName.nonEmpty || lower.arithHandled.nonEmpty && handles(all)
      val arithmetic = Option.when(aborts)((id("Overflow"), id("DivideByZero")))
      Analysed(
        all,
        candidates,
        table,
        memory,
        lower.fips.toMap ++ lower.nestedFips.view.mapValues(_._1),
        spans,
        typeClones,
        lower.immediates,
        arithmetic,
        lower.unfused.toMap,
        lower.described(all),
        lower.countedFields,
        lower.nestedFips.view.mapValues((_, name, at) => (name, at)).toMap,
        lower.unlowered.toMap,
        lower.bound.toMap.get,
        versions.unowned,
        lower.valued,
        lower.nestedNames.toMap,
        lower.diagnosticWitnesses,
        lower.diagnosticNames,
        lower.diverging.toSet,
        lower.failureKeys.toMap,
        closures,
        unit.packageName.getOrElse(""),
        unevaluated,
        lower.exportedNeeds,
        flat,
        unit.items.collect { case s: SatisfiesDecl => s.capRef.span }.toSet,
        lower.laws,
        infer = Demands.analyse(lower, _, render)._2
      )

  /** Hand-built Core with no source types (tests): its versions, demands and memory facts. */
  def analyseCore(fns: List[Fn], fips: Map[String, fixed.ast.Trees.Fip] = Map.empty): Analysed = Deep.run {
    val demands = Demands.untyped(fns)
    val table = demands.run()
    val versions = Versions(demands, table, fns, fips.contains, Versions.budget)
    val all = versions.run()
    val closures = Dispatch.closures(all, fips.keys)
    val memory = Memory(all, table, _ => Span.NoSpan, closures.built).run()
    Analysed(all, versions.candidates, table, memory, fips, _ => Span.NoSpan, closures = closures)
  }

  /** Link `ir` with the runtime into the executable `out`, by files in a directory of the build's own ([[building]]),
    * or beside `out` with `saveTemps`. The runtime
    * is compiled to LLVM bitcode and linked into the program's module before it is optimised
    * (`-mlink-builtin-bitcode`), so that `clang -O2` inlines its fast paths (`dup`, `drop`, reuse,
    * allocation) into the program; only `clang` is needed. Only the runtime functions the program needs are
    * linked, as internal ones: optimising the whole runtime took longer than most programs do. With
    * `checks`, the runtime verifies every unconditional reuse and poisons every frame cell its
    * scope releases and every heap cell it frees (test builds). With `stats`, it keeps the counters `FIXED_RT_STATS` prints
    * (test builds, `fixed ship --stats`); without, it reports only time and memory.
    *
    * `target` cross-compiles: the triple goes to both `clang` runs, and a WebAssembly target uses
    * the wasi-sdk clang and sysroot unless `compiler` and `sysroot` say otherwise. The IR carries
    * no triple, so the same text serves every target. `amdgcn` builds a GPU code object and a host
    * launcher instead ([[Gpu.ship]]), without counters or checks. `cpu` names the processor the program may assume
    * ([[cpuFlags]]). `others` are further modules of the program, those of other packages, linked into the same one.
    *
    * The runtime is compiled once for each compiler and flags ([[KeptRuntime]]). `dev` compiles the program with `-O0`
    * and links the same runtime: sooner built, and several times slower.
    */
  def ship(
      ir: String,
      out: Path,
      checks: Boolean = false,
      stats: Boolean = false,
      target: Option[String] = None,
      sysroot: Option[Path] = None,
      compiler: Option[String] = None,
      gpuArch: Option[String] = None,
      hipcc: Option[String] = None,
      cpu: Option[String] = None,
      others: List[String] = Nil,
      dev: Boolean = false,
      saveTemps: Boolean = false
  ): Either[Diagnostic, Path] =
    if target.exists(_.startsWith("amdgcn")) && cpu.isDefined then
      Left(Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, "a GPU target takes --gpu-arch, not --cpu"))
    else if target.exists(_.startsWith("amdgcn")) && dev then
      Left(Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, "a GPU target takes no --dev"))
    else if target.exists(_.startsWith("amdgcn")) && others.nonEmpty then
      Left(Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, "a GPU target takes one package"))
    else if target.exists(_.startsWith("amdgcn")) then
      Gpu.ship(ir, out, Gpu.Tools(gpuArch, compiler, hipcc), checks || stats, saveTemps)
    else
      sysrootFor(target, sysroot).left
        .map(why => Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why))
        .flatMap(root =>
          building(out, saveTemps) { dir =>
            val ll = dir.resolve(s"${out.getFileName}.ll")
            val rt = writeRuntime(dir, "fixed_rt.c")
            val _ = Files.writeString(ll, ir + entry(target))
            val bc = dir.resolve(s"${out.getFileName}.rt.bc")
            val log = new StringBuilder
            val cc = compilerFor(target, compiler)
            val platform = target.toList.map(t => s"--target=$t") ++ root.toList.map(r => s"--sysroot=$r") ++
              cpuFlags(target, cpu)
            val runtime = Seq(cc, "-O2", "-std=c11", "-c", "-emit-llvm") ++ platform ++
              (if checks then Seq("-DFX_CHECK_EXCL", "-DFX_CHECK_FRAME", "-DFX_CHECK_FREE") else Nil) ++
              (if stats then Seq("-DFX_STATS") else Nil)
            val modules = others.zipWithIndex.map((module, i) =>
              val at = dir.resolve(s"${out.getFileName}.$i.ll")
              Files.writeString(at, module) -> dir.resolve(s"${out.getFileName}.$i.bc").toString
            )
            val read = modules.map((module, bitcode) =>
              Seq(cc, "-c", "-emit-llvm", "-Wno-override-module") ++ platform ++ Seq("-o", bitcode, module.toString)
            )
            val program = Seq(cc, if dev then "-O0" else "-O2", "-Wno-override-module") ++ platform ++
              Seq("-o", out.toString, ll.toString) ++
              modules.flatMap((_, bitcode) => Seq("-Xclang", "-mlink-bitcode-file", "-Xclang", bitcode)) ++
              Seq("-Xclang", "-mlink-builtin-bitcode", "-Xclang", bc.toString, "-lm")
            val run = runner(log)
            val code =
              try
                val compiled = KeptRuntime.write(runtime, rt, bc, run)
                (read :+ program).foldLeft(compiled)((status, command) => if status == 0 then run(command) else status)
              catch case _: java.io.IOException => -1
            if code == 0 then Right(out)
            else
              val why = if code == -1 then s"`$cc` not found on PATH" else s"`$cc` failed:\n$log"
              Left(Diagnostic(Severity.Error, DiagCode.B004, Span.NoSpan, why))
          }
        )

  /** The `clang` flags that let a build use every instruction of `cpu`: `-march` names an x86 processor, `-mcpu` any
    * other. A product and a sum are never fused into one rounding, so a program prints the same on every processor.
    */
  private[fixed] def cpuFlags(target: Option[String], cpu: Option[String]): List[String] =
    val x86 = List("amd64", "x86", "i386", "i686").exists(target.getOrElse(sys.props("os.arch")).startsWith)
    cpu.toList.flatMap(c => List(s"${if x86 then "-march" else "-mcpu"}=$c", "-ffp-contract=off"))

  /** IR that names the runtime's `main`, which nothing in the program does, so that `ship` links it. On WebAssembly
    * the C library calls a `main` without parameters by the alias `__main_void`, and the host has a function to call
    * where its stack ran out.
    */
  private def entry(target: Option[String]): String =
    val (declared, kept) =
      if target.exists(_.startsWith("wasm")) then
        (
          "declare i32 @__main_void()\ndeclare i32 @fixed_stack_overflow()",
          List("__main_void", "fixed_stack_overflow")
        )
      else ("declare i32 @main()", List("main"))
    val used = kept.map(n => s"ptr @$n").mkString(", ")
    s"\n$declared\n@llvm.used = appending global [${kept.size} x ptr] [$used], section \"llvm.metadata\"\n"

  /** Run `build` with the directory for the files it makes on the way to `out`, whose own directory is created: with
    * `keep` that one, else a new one under `TMPDIR`, as `clang` has it, which is gone afterwards.
    */
  private[fixed] def building[A](out: Path, keep: Boolean)(build: Path => A): A =
    val beside = Files.createDirectories(Option(out.toAbsolutePath.getParent).getOrElse(Path.of(".")))
    if keep then build(beside)
    else
      val under = Path.of(sys.env.getOrElse("TMPDIR", sys.props("java.io.tmpdir")))
      val dir = Files.createTempDirectory(under, "fixed-ship-")
      try build(dir)
      finally
        val made = Using.resource(Files.list(dir))(_.iterator.asScala.toList)
        (made :+ dir).foreach(p => { val _ = Files.deleteIfExists(p) })

  /** A command runner that appends its output and error stream to `log`. */
  private[fixed] def runner(log: StringBuilder): Seq[String] => Int =
    (cmd: Seq[String]) => Process(cmd).!(ProcessLogger(l => { val _ = log.append(l).append('\n') }))

  /** The `clang` a build for `target` uses: `explicit`, else the wasi-sdk clang when the target is
    * WebAssembly and `WASI_SDK_PATH` is set, else `clang` on `PATH`. A host clang usually lacks the
    * wasm32 builtins, so a wasm build normally needs wasi-sdk's.
    */
  def compilerFor(target: Option[String], explicit: Option[String]): String =
    explicit.getOrElse {
      if target.exists(_.startsWith("wasm")) then
        sys.env.get("WASI_SDK_PATH").map(p => Path.of(p, "bin", "clang").toString).getOrElse("clang")
      else "clang"
    }

  /** The sysroot a build for `target` needs: `explicit`, else `WASI_SDK_PATH/share/wasi-sysroot` or
    * `WASI_SYSROOT` for a WebAssembly target, else none.
    */
  def sysrootFor(target: Option[String], explicit: Option[Path]): Either[String, Option[Path]] =
    explicit match
      case Some(dir)                                   => Right(Some(dir))
      case None if target.exists(_.startsWith("wasm")) =>
        sys.env
          .get("WASI_SDK_PATH")
          .map(p => Path.of(p, "share", "wasi-sysroot"))
          .orElse(sys.env.get("WASI_SYSROOT").map(Path.of(_)))
          .toRight("a wasm target needs a WASI sysroot: pass --sysroot=<dir>, or set WASI_SDK_PATH or WASI_SYSROOT")
          .map(Some(_))
      case None => Right(None)

  /** The files both runtimes include, written beside either. */
  private val shared = List("fixed_rt_shared.h", "fixed_rt_continuation.h")

  /** Write the runtime source `name` and the file it includes into `dir`, so that the directory
    * rebuilds it by hand; the path of the source. A build that reads them while another writes them
    * into the same directory must never see a torn file: one whose bytes are already right is left
    * alone, and another is written beside it and moved into place in one step.
    */
  private[fixed] def writeRuntime(dir: Path, name: String): Path =
    (name :: shared).foreach { n =>
      val (target, bytes) = (dir.resolve(n), resource(n))
      if !(Files.isRegularFile(target) && java.util.Arrays.equals(Files.readAllBytes(target), bytes)) then
        val fresh = dir.resolve(s"$n.${ProcessHandle.current().pid()}.${Thread.currentThread().threadId()}.part")
        try
          val _ = Files.write(fresh, bytes)
          val _ = Files.move(fresh, target, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
        finally
          val _ = Files.deleteIfExists(fresh)
    }
    dir.resolve(name)

  /** The text of the runtime source `name` and of the file it includes, as [[Gpu.exports]] reads it. */
  private[backend] def runtimeText(name: String): String = (name :: shared).map(n =>
    String(resource(n), "UTF-8")
  ).mkString("\n")

  /** The bytes of `runtime/<name>`, a runtime source shipped with the compiler. */
  private[backend] def resource(name: String): Array[Byte] =
    val in = getClass.getResourceAsStream(s"/runtime/$name")
    try in.readAllBytes()
    finally in.close()
