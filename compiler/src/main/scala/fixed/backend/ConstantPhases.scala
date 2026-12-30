package fixed.backend

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.Phase
import fixed.prover.Result
import fixed.typer.{ConstantUses, NameUses, TyperPhase}
import fixed.util.{DiagCode, Diagnostic, Severity}

/** The constants of an integer type or `bool` that are no literals as they are written, run before the types are checked
  * (`spec/type_system.md` Rule 5.13, item 6): the value is a literal at each use, so a proof and the argument of a
  * refinement see it. Each round runs those that need no other one that is still open, each time from the declarations
  * that they reach alone. Nothing is reported here but a value that a refinement needs and that the code does not give:
  * the whole program is checked next.
  */
object StagedConstants extends Phase:

  /** What the typer says of a program that runs: a proof is missing. The code then tests what the proof would show. */
  private val proofs = Set(DiagCode.E080, DiagCode.E103, DiagCode.E107, DiagCode.E111, DiagCode.T027)

  /** Why a constant has no value: its code has an error, which is reported in place of the constant's, or it does not
    * give one.
    */
  private type Why = Diagnostic | String

  def run(unit: CompilationUnit): CompilationUnit =
    if ConstantUses.pending(unit.items, Map.empty).isEmpty then unit else staged(unit)

  private def staged(unit: CompilationUnit): CompilationUnit =
    val (computed, refused) = rounds(unit, Map.empty, Map.empty)
    val arguments = unit.items.flatMap(Trees.subtrees).collect { case r: Trees.RefinementCall => r.args }.flatten
      .flatMap(Trees.subtrees)
    val needed = arguments.collect { case Trees.Ident(n, at) if refused.contains(n) => (n, at) }
    unit.copy(computed = computed).report(needed.distinctBy(_._1).map((n, at) =>
      refused(n) match
        case error: Diagnostic => error
        case why: String       =>
          val message = s"`$n` is the argument of a refinement, and its value cannot be computed: $why"
          Diagnostic(Severity.Error, DiagCode.E114, at, message)
    ).distinct)

  @annotation.tailrec
  private def rounds(
      unit: CompilationUnit,
      known: Map[String, Tree],
      refused: Map[String, Why]
  ): (Map[String, Tree], Map[String, Why]) =
    val open = ConstantUses.pending(unit.items, known)
    val waiting = open.map(_.name).toSet
    val reach = Reach(unit.items, waiting)
    val ready = open.filter(d => reach(d).forall(n => !waiting(n)))
    val found = if ready.isEmpty then Map.empty else values(unit.copy(computed = known), ready, reach)
    val more = found.collect { case (d, Right(n)) => d.name -> ConstantUses.literal(d, n) }
    val why = refused ++
      open.map(d => d.name -> found.get(d).flatMap(_.left.toOption).getOrElse("the code that gives it needs it"))
    if more.isEmpty then (known, why.filterNot((n, _) => known.contains(n)))
    else rounds(unit, known ++ more, why)

  /** The number that each of `constants` is, or why it is none; where one of them stops the others, each by itself. */
  private def values(
      unit: CompilationUnit,
      constants: List[Trees.FnDecl],
      reach: Reach
  ): Map[Trees.FnDecl, Either[Why, BigInt]] =
    val slice = reach.declarations(constants)
    val typed = TyperPhase.run(unit.copy(
      tree = Some(Trees.CompilationUnit(slice, fixed.util.Span.NoSpan)),
      prover = (_, _) => Result.Open("not asked", 0)
    ))
    typed.diagnostics.find(d => d.isError && !proofs(d.code)) match
      case Some(d) if constants.sizeIs == 1 => Map(constants.head -> Left(d))
      case Some(_)                          => constants.flatMap(c => values(unit, List(c), reach)).toMap
      case None                             =>
        val found = Constants.evaluated(typed, constants.map(_.name).toSet)
        constants.map(c =>
          c -> found(c.name).flatMap {
            case List(Rhs.Move(Atom.IntC(n, _))) => Right(n)
            case List(Rhs.Move(Atom.BoolC(b)))   => Right(BigInt(if b then 1 else 0))
            case _                               => Left("it is no number")
          }
        ).toMap

  /** The declarations that others name. A satisfaction has no name: one of a type that is reached is reached, but not
    * where it needs a constant that is still open.
    */
  final private class Reach(items: List[Tree], waiting: Set[String]):
    private val byName = items.flatMap(d => name(d).map(_ -> d)).groupMap(_._1)(_._2)
    private val offered = items.collect { case s: Trees.SatisfiesDecl => s -> closure(names(s)) }
      .filter(_._2.forall(n => !waiting(n)))

    /** The names that constant `d` reaches, its own only where it depends on itself. */
    def apply(d: Trees.FnDecl): Set[String] = closure(names(d))

    /** The declarations that `constants` need, in their order. */
    def declarations(constants: List[Trees.FnDecl]): List[Tree] =
      @annotation.tailrec
      def from(reached: Set[String]): Set[String] =
        val next = reached ++ offered.filter((s, _) => of(s, reached)).flatMap(_._2)
        if next == reached then reached else from(next)
      val reached = from(constants.flatMap(d => apply(d) + d.name).toSet)
      items.filter {
        case s: Trees.SatisfiesDecl => offered.exists(_._1 eq s) && of(s, reached)
        case _: Trees.UseDecl       => true
        case d                      => name(d).exists(reached)
      }

    private def of(s: Trees.SatisfiesDecl, reached: Set[String]) =
      reached(s.typeName) || !byName.contains(s.typeName)

    @annotation.tailrec
    private def closure(reached: Set[String]): Set[String] =
      val next = reached ++ reached.flatMap(byName.getOrElse(_, Nil)).flatMap(names)
      if next == reached then reached else closure(next)

    private def name(d: Tree): Option[String] = Option(d).collect {
      case f: Trees.FnDecl     => f.name
      case c: Trees.CapDecl    => c.name
      case d: Trees.DataDecl   => d.name
      case e: Trees.EffectDecl => e.name
      case t: Trees.TypeAlias  => t.name
    }

    /** `between(…)` is the refinement of `cap Between(…)` too. */
    private def names(t: Tree): Set[String] = NameUses.free(t) ++ Trees.subtrees(t).collect {
      case c: Trees.StaticCall           => List(c.qualifier)
      case s: Trees.StructLit            => List(s.typeName)
      case p: Trees.DataVariantPat       => p.qualifier.toList
      case p: Trees.StructDestructurePat => List(p.typeName)
      case r: Trees.NamedRef             => List(r.name)
      case r: Trees.RefinementCall       => List(r.name, r.name.capitalize)
      case r: Trees.TypeRef              => List(r.name)
      case s: Trees.SatisfiesDecl        => List(s.typeName)
      case o: Trees.OperationClause      => List(o.effect)
      case i: Trees.AdaptItem            => i.merge.map(_._1).toList
      case e: Trees.Equivalence          => List(e.cap)
    }.flatten

/** The constants that perform an effect which only their evaluation can show not to happen (`spec/type_system.md`
  * Rule 5.13, item 2): one that has no value is an error, used or not.
  */
object EffectfulConstants extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    val names = unit.typing.fold(Set.empty)(_.effectful) -- unit.computed.keySet
    if names.isEmpty then unit
    else
      val at = Constants.declared(unit)
      unit.report(Constants.evaluated(unit, names).toList.collect { case (n, Left(why)) =>
        Diagnostic(Severity.Error, DiagCode.E114, at(n), s"`$n` has no value: $why")
      }.sortBy(_.span.start))
