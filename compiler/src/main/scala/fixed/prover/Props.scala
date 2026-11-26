package fixed.prover

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.Phase
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The status of a prop (`spec/properties.md` Rule P7.7): `Proved`; `Assumed`, written with `assume` and not proved;
  * `Open`, undecided; or `Failed`, refuted without `assume` (`E102`). Open and failed are not statuses in the spec's
  * sense, but the verdict line counts them (Rule P7.7.b).
  */
enum PropStatus:
  case Proved, Assumed, Open, Failed

  /** The word the verdict line and `props.lock` use. */
  def word: String = toString.toLowerCase

object PropStatus:
  /** The status a prover result gives a prop, written with `assume` or not. */
  def of(result: Result, assumed: Boolean): PropStatus = result match
    case _: Result.Proved  => Proved
    case _ if assumed      => Assumed
    case _: Result.Refuted => Failed
    case _: Result.Open    => Open

/** What the static prover made of one prop: its qualified name, where it is declared, the result, the key of its line
  * in `props.lock`, whether the result was read from there instead of proved, whether it is written with `assume`, its
  * status, and the premises its obligation carries (Rule P7.2). A prop outside the fragment is `Open` with the reason
  * and no step; a `Refuted` one is `E102`, or `W109` when it is assumed.
  */
final case class PropVerdict(
    name: String,
    span: Span,
    result: Result,
    key: String,
    recorded: Boolean,
    assumed: Boolean,
    status: PropStatus,
    premises: List[String] = Nil
)

/** The static prover's place in the package compile (`spec/properties.md` Rule P7.1, step 1): right after the typer,
  * every prop of the unit whose body lies in the fragment ([[PropBody]]) goes to the prover with its premises
  * ([[Premises]]), unless `props.lock` records a result for its key, the prover's version and the budget (Rule
  * P7.1.b). A prop's status is then the weakest of its result and its premises' statuses (Rule P7.7). Cross-package
  * premises do not exist yet.
  */
object Props extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    val lock = PropsLock.recorded(unit)
    val homes = Premises.homes(unit)
    val props = homes.flatMap(h => h.props.map(p => Pending(s"${h.name}.${p.name}", p, obligation(unit, h, p, homes))))
    val decided = rounds(unit, props, props.map(pp => first(unit, lock.get(pp.name), pp)))
    val statuses = weaken(props, decided)
    val checked = props.zip(decided).map { (pp, d) =>
      val verdict =
        PropVerdict(pp.name, pp.decl.span, d.result, d.key, d.recorded, pp.decl.assumed, statuses(pp.name), d.used)
      (verdict, pp.ob.map(l => (l.plain, l.ranges)))
    }
    unit.copy(props = checked.map(_._1)).report(checked.flatMap(diagnostics(unit.requireProved)))

  /** A prop on its way to the prover: its qualified name, its declaration, and its obligation. */
  final private case class Pending(name: String, decl: Trees.PropDecl, ob: Either[String, Lowered])

  /** A prop's obligation without premises, its definedness goals alone, and its candidate premises (Rule P7.2). */
  final private case class Lowered(plain: Obligation, ranges: Formula, premises: List[Premises.Premise]):
    /** The obligation with the candidates `names`. */
    def withPremises(names: Set[String]): Obligation =
      val taken = premises.filter(q => names.contains(q.name))
      val data = (plain.data ++ taken.flatMap(_.data)).distinctBy(_.name).sortBy(_.name)
      plain.copy(hypotheses = taken.map(_.formula), data = data)

    /** The key of the prop in `props.lock`: its obligation with every candidate. */
    def key: String = PropsLock.key(withPremises(premises.map(_.name).toSet))

  /** What was decided of a prop: its key, whether it was read from `props.lock`, the result, the premises the proof
    * rests on, and the premises the last attempt was offered.
    */
  final private case class Decided(
      key: String,
      recorded: Boolean,
      result: Result,
      used: List[String],
      tried: Set[String] = Set.empty
  )

  /** The first attempt: the lock's result where it does not depend on other props' statuses (a prop with no candidate
    * premise, or a proof without premises), else the prover's on the obligation without premises.
    */
  private def first(unit: CompilationUnit, known: Option[(String, Result)], pp: Pending): Decided =
    pp.ob match
      case Left(why) => Decided("-", false, Result.Open(why, 0), Nil)
      case Right(l)  =>
        val key = l.key
        val reusable = known.collect {
          case (`key`, r: Result.Proved)                     => r
          case (`key`, r: Result.Open) if l.premises.isEmpty => r
        }
        reusable.fold(Decided(key, false, unit.prover(l.plain, unit.proverSteps), Nil))(Decided(key, true, _, Nil))

  /** Rounds of attempts with premises: an open prop is tried again, in the rest of its budget, with the candidates that
    * are `proved` or `assumed` so far, whenever that set has grown. A proof rests only on premises whose status came
    * from an earlier round, so no prop rests on itself, and a prop that is its own proof rests on nothing.
    */
  @annotation.tailrec
  private def rounds(unit: CompilationUnit, props: List[Pending], ds: List[Decided]): List[Decided] =
    val statuses = weaken(props, ds)
    val usable = statuses.collect { case (n, PropStatus.Proved | PropStatus.Assumed) => n }.toSet
    val next = props.zip(ds).map((pp, d) => retry(unit, pp, d, usable))
    if next == ds then ds else rounds(unit, props, next)

  private def retry(unit: CompilationUnit, pp: Pending, d: Decided, usable: Set[String]): Decided =
    (pp.ob, d.result) match
      case (Right(l), Result.Open(_, spent)) =>
        val offered = l.premises.map(_.name).toSet intersect usable
        if offered.isEmpty || offered == d.tried then d
        else
          unit.prover(l.withPremises(offered), unit.proverSteps - spent) match
            case Result.Proved(n) => d.copy(
                recorded = false,
                result = Result.Proved(spent + n),
                used = l.premises.map(_.name).filter(offered),
                tried = offered
              )
            case Result.Open(why, n) => d.copy(recorded = false, result = Result.Open(why, spent + n), tried = offered)
            case refuted             => d.copy(recorded = false, result = refuted, tried = offered)
      case _ => d

  private def weaken(props: List[Pending], ds: List[Decided]): Map[String, PropStatus] =
    Premises.weaken(props.zip(ds).map((pp, d) => (pp.name, pp.decl.assumed, d.result, d.used)))

  /** The obligation of `p`, declared in `own`, and its candidate premises; `Left` with the reason outside the
    * fragment.
    */
  private def obligation(
      unit: CompilationUnit,
      own: Premises.Home,
      p: Trees.PropDecl,
      homes: List[Premises.Home]
  ): Either[String, Lowered] =
    val ambient = Ambient(own.self, own.self)
    for
      body <- PropBody.lowered(unit, p.body, ambient)
      shapes <- PropData.shapes(unit, p.body, ambient)
    yield Lowered(
      Obligation(body.vars, Nil, body.value, shapes.values.toList.sortBy(_.name)),
      body.ranges,
      Premises.of(unit, own, p, homes)
    )

  /** The props declared in a prop's home among `items`, with names qualified by their owner (`spec/properties.md`
    * Rule P4.3.a): a `cap` body, a `data` body, a `satisfies` block, and the statements of a top-level refinement-cap
    * body (`fn -> cap`). The typer reports every other prop as `E100`.
    */
  def declared(items: List[Tree]): List[(String, Trees.PropDecl)] =
    homes(items).flatMap((_, owner, props) => props.map(p => s"$owner.${p.name}" -> p))

  /** The declarations among `items` that are a prop's home, each with the name that qualifies its props and its props. */
  def homes(items: List[Tree]): List[(Tree, String, List[Trees.PropDecl])] =
    items.flatMap {
      case d: Trees.DataDecl      => Some((d, d.name, declaredIn(d.props)))
      case c: Trees.CapDecl       => Some((c, c.name, declaredIn(c.body)))
      case s: Trees.SatisfiesDecl => Some((s, s"${s.typeName}.${capName(s.capRef)}", declaredIn(s.mappings)))
      case f @ Trees.FnDecl(_, _, _, Some(_: Trees.CapType), _, _, _) => Some((f, f.name, ofFn(f)))
      case _                                                          => None
    }.filter(_._3.nonEmpty)

  /** The props `f`'s body declares: a cap-generating function's (`spec/properties.md` Rule P3.4). */
  def ofFn(f: Trees.FnDecl): List[Trees.PropDecl] =
    declaredIn(f.body.toList.flatMap { case Trees.Block(ss, _) => ss; case b => List(b) })

  /** The prop declarations among `items`. */
  def declaredIn(items: List[Tree]): List[Trees.PropDecl] = items.collect { case p: Trees.PropDecl => p }

  private def capName(t: Tree): String = t match
    case r: Trees.NamedRef => r.name
    case _                 => "?"

  /** The comparison operators of Fixed and the prover's. */
  val comparison: Map[Trees.BinOperator, CmpOp] =
    import Trees.BinOperator as B
    Map(B.Eq -> CmpOp.Eq, B.Neq -> CmpOp.Neq, B.Lt -> CmpOp.Lt, B.Le -> CmpOp.Le, B.Gt -> CmpOp.Gt, B.Ge -> CmpOp.Ge)

  /** An integer literal, negated or not: its value. */
  object IntLiteral:
    def unapply(e: Tree): Option[BigInt] = e match
      case Trees.IntLit(v, _)                                            => Some(v)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(v, _), _) => Some(-v)
      case _                                                             => None

  /** A literal as a constant, or a name as what `named` makes of it; `None` for any other tree. */
  def leaf(e: Tree)(named: String => Either[String, Term]): Option[Either[String, Term]] = e match
    case IntLiteral(v)     => Some(Right(Term.Const(v)))
    case Trees.Ident(n, _) => Some(named(n))
    case _                 => None

  /** A prop's diagnostics (Rules P7.1, P7.6): its counterexample, `W108` for an `assume` the prover made unnecessary,
    * and `E106` under `--require-proved` for a prop that is assumed or open.
    */
  private def diagnostics(requireProved: Boolean)(
      v: PropVerdict,
      ob: Either[String, (Obligation, Formula)]
  ): List[Diagnostic] =
    val unnecessary = Option.when(v.assumed && v.status == PropStatus.Proved) {
      Diagnostic(Severity.Warning, DiagCode.W108, v.span, s"prop ${v.name} is proved; `assume` is unnecessary")
    }
    val unproved = Option.when(requireProved && (v.status == PropStatus.Assumed || v.status == PropStatus.Open)) {
      Diagnostic(Severity.Error, DiagCode.E106, v.span, s"prop ${v.name} is not proved (status: ${v.status.word})")
    }
    counterexample(v, ob).toList ++ unnecessary ++ unproved

  /** A refuted prop's counterexample (Rule P8.4), and whether it divides by zero: `E102`, or `W109` when the prop is
    * assumed, which stays `assumed` (Rule P7.1, step 4).
    */
  private def counterexample(v: PropVerdict, ob: Either[String, (Obligation, Formula)]): Option[Diagnostic] =
    (v.result, ob) match
      case (Result.Refuted(values, _), Right((o, ranges))) =>
        val shown = o.vars.map((n, t) => s"$n = ${if t == VarType.Bool then values(n) == 1 else values(n)}")
        val why = if Obligation.eval(ranges, values) then "" else " (a division by zero)"
        val inputs = s"${shown.mkString(", ")}$why"
        Some(
          if v.status == PropStatus.Assumed then
            Diagnostic(Severity.Warning, DiagCode.W109, v.span, s"assumed prop ${v.name} has a counterexample: $inputs")
          else Diagnostic(Severity.Error, DiagCode.E102, v.span, s"prop failed: ${v.name}; counterexample: $inputs")
        )
      case _ => None
