package fixed.prover

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.{Phase, Type, render}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The status of a prop (`spec/properties.md` Rule P7.7): `Proved`; `Assumed`, written with `assume` and neither
  * proved nor refuted; `Open`, undecided; or `Failed`, refuted, with `assume` or without (`E102`). Open and failed are
  * not statuses in the spec's sense, but the verdict line counts them (Rule P7.7.b).
  */
enum PropStatus:
  case Proved, Assumed, Open, Failed

  /** The word the verdict line and `props.lock` use. */
  def word: String = toString.toLowerCase

  /** Whether a facts-lane decision may rest on a prop of this status (Rule P7.8.a): `proved` or `assumed`. */
  def counts: Boolean = this == Proved || this == Assumed

object PropStatus:
  /** The status a prover result gives a prop, written with `assume` or not. */
  def of(result: Result, assumed: Boolean): PropStatus = result match
    case _: Result.Proved  => Proved
    case _: Result.Refuted => Failed
    case _ if assumed      => Assumed
    case _: Result.Open    => Open

/** What the static prover made of one prop: its qualified name, where it is declared, the result, the key of its line
  * in `props.lock`, whether the result was read from there instead of proved, whether it is written with `assume`, its
  * status, and the premises its proof rests on (Rule P7.2). A prop outside the fragment is `Open` with the reason
  * and no step; a `Refuted` one is `E102`, written with `assume` or not, with its `counterexample`.
  */
final case class PropVerdict(
    name: String,
    span: Span,
    result: Result,
    key: String,
    recorded: Boolean,
    assumed: Boolean,
    status: PropStatus,
    premises: List[String] = Nil,
    counterexample: Option[String] = None
)

/** The static prover's place in the package compile (`spec/properties.md` Rule P7.1, step 1): right after the typer,
  * every prop of the unit whose body lies in the fragment ([[PropBody]]) goes to the prover with its premises
  * ([[Premises]]), unless `props.lock` has a line under its key ([[lockKeys]]), the prover's version and the budget
  * for every prop of the unit and none is `failed` ([[complete]], Rule P7.1.b). A prop the falsifier broke on this very
  * code is refuted by its `counterexample` record, unproved and never a premise ([[PropsLock.refuted]]). A prop's status is then the weakest of its result and the statuses of the premises its proof
  * kept (Rule P7.7). Cross-package
  * premises do not exist yet.
  */
object Props extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    val lock = PropsLock.recorded(unit)
    val homes = Premises.homes(unit) ++ Premises.tagged(unit) ++ Premises.discharges(unit) ++ Premises.trusted(unit)
    val props = pending(unit, homes, Laws.declared(unit))
    val keys = lockKeys(props)
    val broken = PropsLock.refuted(unit).filter((n, _) => props.exists(_.name == n))
    val known = if broken.isEmpty then complete(lock, keys) else Map.empty
    val decided = rounds(
      unit,
      props,
      props.map { pp =>
        if broken.contains(pp.name) then Decided(keys.getOrElse(pp.name, "-"), true, Result.Refuted(Map.empty, 0), Nil)
        else first(unit, known.get(pp.name), keys, pp)
      }
    )
    val statuses = weaken(props, decided)
    val verdicts = props.zip(decided).map { (pp, d) =>
      val result = PropsLock.normalised(d.result)
      val shown = broken.get(pp.name).map(_.inputs).orElse(pp.ob.toOption.flatMap(l => counterexample(result, l.plain)))
      val assumed = pp.decl.assumed
      PropVerdict(pp.name, pp.decl.span, result, d.key, d.recorded, assumed, statuses(pp.name), d.used, shown)
    }
    val substituted = unit.typing.fold(Nil)(fixed.typer.Substitution.unproved(
      _,
      unit.items,
      at => verdicts.exists(v => v.span == at && v.status.counts && unaided(verdicts)(v.name)),
      unaided(verdicts)
    ))
    val open = props.zip(verdicts).collect { case (pp, v) if pp.law && v.status == PropStatus.Open => undecided(v) }
    val denied = verdicts.flatMap(v => unheld(unit, v).flatMap(_.broken).headOption.map(v.name -> _)).toMap
    val settled = verdicts.map(v =>
      denied.get(v.name).fold(v)(c =>
        v.copy(result = Result.Refuted(Map.empty, v.result.steps), status = PropStatus.Failed, counterexample = Some(c))
      )
    )
    val own = verdicts.filterNot(v => denied.contains(v.name))
    unit.copy(props = settled).report(own.flatMap(diagnostics(unit.requireProved, broken)) ++ open ++
      props.zip(verdicts).collect { case (pp, v) if pp.left && v.status == PropStatus.Open => leftOpen(v) } ++
      merged(unit, verdicts) ++ verdicts.flatMap(v => unshown(unit, v) ++ unneeded(unit, v)) ++ substituted ++
      Premises.needless(unit) ++
      Premises.primitive(unit) ++
      fixed.typer.Replacements.diagnostics(unit))

  /** The props at the top level that a goal of the unit may rest on (Rule P7.2.c): those `proved` and `assumed`, as
    * [[run]] finds them, since the premises of one are only those before it. The typer asks for them before it types a
    * body.
    */
  def laws(unit: CompilationUnit): List[Law] =
    val declared = Laws.declared(unit)
    val proved = counted(unit, declared.map(_._1).toSet)
    declared.map(_._2).filter(l => proved(l.name))

  /** The names of the props at the top level that are `proved` or `assumed`, where `of` are some of them, and each has a
    * proof that rests on no definition of a function ([[PropCalls.definitions]]): that the function returns may be what
    * a goal with the prop shows.
    */
  def counted(unit: CompilationUnit, of: Set[Trees.PropDecl]): Set[String] =
    if of.isEmpty then Set.empty
    else
      val homes = Premises.homes(unit).filter(h => h.name.isEmpty && h.props.exists(of))
      val props = pending(unit, homes, Laws.declared(unit), bodies = false)
      val statuses = weaken(props, rounds(unit, props, props.map(first(unit, None, lockKeys(props), _))))
      statuses.filter(_._2.counts).keySet

  /** The props of `homes` with their obligations, which take instances of `laws`. */
  private def pending(
      unit: CompilationUnit,
      homes: List[Premises.Home],
      laws: List[(Trees.PropDecl, Law)],
      bodies: Boolean = true
  ): List[Pending] =
    homes.flatMap { h =>
      val data = h.declares.exists(PropData.isData(unit, _))
      h.props.map { p =>
        val invariant = data && fixed.typer.Invariants.ofValue(p, h.name)
        val before = if h.name.isEmpty then laws.takeWhile(_._1.span.start < p.span.start) else laws
        val ob = h.runtime.fold(obligation(unit, h, p, homes, bodies).map(_.matching(before.map(_._2))))(Left(_))
        Pending(
          named(h.name, p),
          p,
          ob,
          h.law && h.requireDischarge,
          invariant,
          h.shown(p.name),
          h.tag && !h.requireDischarge
        )
      }
    }

  /** `E112` at a law of a declared `eq` or order that the prover neither proves nor refutes and no `assume` names
    * (`spec/stdlib.md` Rule S4.8.a): trust is written by the program, never recorded for it.
    */
  private def undecided(v: PropVerdict): Diagnostic =
    val (cap, law) = (v.name.split('.').init.last, v.name.split('.').last)
    val alike = fixed.typer.TyperPhase.preludeLaws.count(d => declaredIn(d.body).exists(_.name == law)) > 1
    val why = v.result match
      case Result.Open(reason, _) => s": $reason"
      case _                      => ""
    Diagnostic(
      Severity.Error,
      DiagCode.E112,
      v.span,
      s"the prover does not show that `${v.name}` holds$why",
      Some(
        (if cap == "Integral" then "the operators of a data type are outside the prover's fragment: "
         else if cap == "Monoid" then
           "bring the bodies of `zero` and `combine` into the prover's fragment, or "
         else if cap == "DenseIndexed" then
           "write `get` with `Optional.some` at each position below the size, or as a `get` of a field, or "
         else if Set("Updating", "Grid")(cap) then
           "write the bodies over an `Updating` or `Grid` field, or with the sizes the prover reads, or "
         else
           "bring the body of `eq`, `lt`, `le` or `compare` into the prover's fragment (integer fields, `if`, " +
             "`match`, `Order`'s variants), or "
        ) + s"write `assume prop ${if alike then s"$cap." else ""}$law` in the satisfaction"
      )
    )

  /** Whether the proof of the prop `name` rests, through the premises of its premises, on no premise `Substitutive`:
    * the substitution of a reader proved from it is no evidence of it (`spec/stdlib.md` Rule S4.7.b).
    */
  private def unaided(verdicts: List[PropVerdict])(name: String): Boolean =
    val byName = verdicts.map(v => v.name -> v.premises).toMap
    @annotation.tailrec
    def clean(todo: List[String], seen: Set[String]): Boolean = todo match
      case Nil                                     => true
      case p :: _ if p.startsWith("Substitutive[") => false
      case p :: rest if seen(p)                    => clean(rest, seen)
      case p :: rest                               => clean(byName.getOrElse(p, Nil) ++ rest, seen + p)
    clean(byName.getOrElse(name, Nil), Set(name))

  /** At each satisfaction, for each prop of its capability that the prover does not show there: `E102` with the
    * counterexample where it refutes it, else `W116` (`spec/properties.md` Rule P3.1.a).
    */
  private def unshown(unit: CompilationUnit, v: PropVerdict): List[Diagnostic] =
    unheld(unit, v).map { s =>
      val self = unit.symbols.render(s.of)
      val message = s"prop ${v.name} is open for $self: the prover does not show it of the bodies that $self gives"
      val law = v.name.split('.').last
      val hint = s"a call on a value known only by a bound does not use ${v.name}; test it, and write " +
        s"`assume prop $law` in the satisfaction to trust it for $self, or `assume prop` in the capability for every type"
      s.broken.fold(Diagnostic(Severity.Warning, DiagCode.W116, s.at, message, Some(hint)))(c =>
        Diagnostic(Severity.Error, DiagCode.E102, s.at, s"prop failed: ${v.name} for $self; counterexample: $c")
      )
    }

  /** The satisfactions for which the typer does not show `v`, a prop of a capability that is open by itself. */
  private def unheld(unit: CompilationUnit, v: PropVerdict): List[fixed.typer.MemberLaw.Shown] =
    if v.status != PropStatus.Open then Nil else satisfied(unit, v).filterNot(_.holds)

  /** `W108` at each `assume prop` of a satisfaction that names `v`, which the prover shows for its type. */
  private def unneeded(unit: CompilationUnit, v: PropVerdict): List[Diagnostic] =
    satisfied(unit, v).filter(s => s.assumed && s.status == PropStatus.Proved).map { s =>
      val message = s"prop ${v.name} is proved for ${unit.symbols.render(s.of)}; `assume` is unnecessary"
      Diagnostic(Severity.Warning, DiagCode.W108, s.at, message)
    }

  /** What the typer found of `v` for each satisfaction that must uphold it, where `v` is a prop of a capability. */
  private def satisfied(unit: CompilationUnit, v: PropVerdict): List[fixed.typer.MemberLaw.Shown] =
    unit.typing.toList.flatMap(_.known.laws).filter(_.prop == v.span).flatMap(_.shown)

  /** `W116` at a satisfaction that leaves open a law it need not discharge, of a capability of the prelude (Rule P3.1.b). */
  private def leftOpen(v: PropVerdict): Diagnostic =
    val message = s"prop ${v.name} is open: the prover does not show it of the bodies of this satisfaction"
    val hint = s"test it, and write `assume prop ${v.name.split('.').last}` in the satisfaction to trust it"
    Diagnostic(Severity.Warning, DiagCode.W116, v.span, message, Some(hint))

  /** The merges and bodies whose equivalence a prop states that is neither `proved` nor `assumed`
    * (`spec/type_system.md` Rules 6.2.c, 6.2.g): read after the prover, so that no merge rests on a status not known.
    */
  private def merged(unit: CompilationUnit, verdicts: List[PropVerdict]): List[Diagnostic] =
    def verdict(at: Span) = verdicts.find(_.span == at)
    unit.typing.fold(Nil)(fixed.typer.Merges.unproved(
      _,
      at => verdict(at).exists(_.status.counts),
      at => verdict(at).map(v => s"prop ${v.name} is ${v.status.word}")
    ))

  /** A prop on its way to the prover: its qualified name, its declaration, its obligation, whether it is a law a
    * satisfaction discharges ([[Premises.discharges]]), whether it is the invariant
    * of a data type, whether the typer showed it, and whether it is a law that a satisfaction may leave open
    * (`left`, [[Premises.tagged]]).
    */
  final private case class Pending(
      name: String,
      decl: Trees.PropDecl,
      ob: Either[String, Lowered],
      law: Boolean,
      invariant: Boolean,
      shown: Boolean,
      left: Boolean
  ):
    /** The result of the prop's first attempt: a law of a size that the typer showed of the satisfaction's bodies is
      * `proved` (`fixed.typer.OwnSizes`), and so is a prop of a capability that it showed of every satisfaction's
      * (`fixed.typer.MemberLaws`); a data invariant that is not written with `assume` and that the prover
      * neither proves nor refutes alone is `proved` at its sites, every one of which the typer proved, or the package
      * would not compile (Rule P3.2; `fixed.typer.Invariants`).
      */
    def atSites(r: Result): Result = r match
      case Result.Open(_, n) if shown || invariant && !decl.assumed => Result.Proved(n)
      case other                                                    => other

  /** A prop's obligation without premises and its candidate premises (Rule P7.2). `unread`: those that only a proof by
    * induction may use, since they name a call that returns a data value. `beside`: the props whose statements a
    * proof by induction may use beside those ([[Induction]]), none where no body is read.
    */
  final private case class Lowered(
      plain: Obligation,
      premises: List[Premises.Premise],
      unread: List[Premises.Premise],
      beside: Option[() => List[Premises.Premise]]
  ):
    /** The prop alone, with the shapes that its premises name. */
    private lazy val shaped: Obligation = plain.copy(data = shapes(premises ++ unread))

    private def shapes(of: List[Premises.Premise])
        : List[DataSort] = (plain.data ++ of.flatMap(_.data)).distinctBy(_.name).sortBy(_.name)

    /** The calls of the prop as the definitions of the bodies read them. */
    private lazy val unfolding: Unfolding =
      val defining = plain.hypotheses ++ plain.definitions ++ premises.filter(_.defines.nonEmpty).map(_.formula)
      Unfolding(Witness.definitions(defining.distinct), shaped)

    /** Whether the prop is one that induction may show. */
    lazy val recurs: Boolean = beside.nonEmpty && unfolding.reaches(plain.goal)

    lazy val lemmas: List[Premises.Premise] =
      if recurs then
        ((premises ++ unread).filter(_.defines.isEmpty) ++ beside.toList.flatMap(_())).distinctBy(q =>
          q.name -> q.formula
        )
      else Nil

    /** The names of everything that a proof may rest on. */
    def candidates: List[String] = (premises ++ lemmas).map(_.name).distinct

    /** The definitions that a proof by induction rests on. */
    def defining: List[String] =
      val used = unfolding.uses(plain.goal)
      (premises ++ unread).filter(_.defines.exists(used)).map(_.name)

    /** The proofs by induction to try, with those of [[lemmas]] that `names` holds. */
    def inductions(names: Set[String]): LazyList[Induction.Attempt] =
      Induction.attempts(
        shaped,
        unfolding,
        lemmas.filter(q => names(q.name)).flatMap(q => Laws.stated(q.name, q.formula))
      )

    /** The obligation with the candidates `names`. */
    def withPremises(names: Set[String]): Obligation =
      val taken = premises.filter(q => names.contains(q.name))
      val definitions = plain.definitions ++ taken.filter(_.defines.nonEmpty).map(_.formula)
      val hypotheses = plain.hypotheses ++ taken.filter(_.matched.isEmpty).map(_.formula)
      val ob = plain.copy(hypotheses = hypotheses, data = shapes(taken), definitions = definitions)
      val (defining, laws) = taken.partition(_.defines.nonEmpty)
      val unfolded = (1 to depth).foldLeft(ob)((o, _) => instanced(defining, o))
      instanced(laws, unfolded)

    private def instanced(premises: List[Premises.Premise], ob: Obligation): Obligation =
      Laws.applied(premises.flatMap(_.matched), ob).fold(ob) { (o, _) =>
        val found = o.hypotheses.distinct.diff(ob.hypotheses)
        ob.copy(hypotheses = ob.hypotheses ++ found, instances = ob.instances ++ found)
      }

    /** ponytail: how often the bodies of the calls that bodies bring in are looked for, two calls deep each time. */
    private def depth: Int = 2

    /** With those of `props` and of the laws of the integers' members that have an instance here as candidates. */
    def matching(props: List[Law]): Lowered =
      val held = Laws.ofIntegers(plain)
      val laws = props ++ held
      val named = Laws.applied(laws, plain).fold(Nil)(_._2)
      def stated(l: Law, law: Boolean) =
        Premises.Premise(l.name, Formula.All(l.binders, l.body), Nil, law, matched = Some(l))
      val defined = plain.copy(hypotheses = (premises ++ unread).filter(_.defines.nonEmpty).map(_.formula).collect {
        case Formula.All(_, body) => body
      })
      copy(
        premises = premises ++ laws.filter(l => named.contains(l.name)).map(l => stated(l, held.contains(l))),
        unread = unread ++ Laws.ofIntegers(defined).filterNot(l => named.contains(l.name)).map(stated(_, true))
      )

    /** The hash of its obligation with every candidate. */
    def key: String = PropsLock.key(withPremises(premises.map(_.name).toSet))

  /** What was decided of a prop: its key, whether it was read from `props.lock`, the result, the premises the proof
    * rests on, and the usable premises of the last round it was tried in.
    */
  final private case class Decided(
      key: String,
      recorded: Boolean,
      result: Result,
      used: List[String],
      tried: List[String] = Nil
  )

  /** The key of each prop in the fragment in `props.lock` (Rule P7.1.b): the hash of its name and of what every prop
    * of the unit is (its name, whether it is written with `assume`, and its obligation with every candidate premise, or
    * the reason it is outside the fragment). The budget and the prover's version are compared beside it. A prop's
    * result depends on its premises' statuses and on the rounds in which they were reached, which depend on the props
    * those rest on in turn, so the key covers every prop of the unit *(author's choice)*.
    */
  private def lockKeys(props: List[Pending]): Map[String, String] =
    val all = props.map(pp => s"${pp.name} ${pp.decl.assumed} ${pp.ob.fold(identity, _.key)}").mkString("\n")
    props.collect { case Pending(n, _, Right(_), _, _, _, _) => n -> PropsLock.hash(s"$n\n$all") }.toMap

  /** The lock's lines where every prop in the fragment has one under its key and none is `failed`, else none: a result
    * read from the lock is final, so a prop proved again beside it, a failed one included, would see its premises
    * earlier than a compile without the lock.
    */
  private def complete(lock: Map[String, PropsLock.Entry], keys: Map[String, String]): Map[String, PropsLock.Entry] =
    if keys.forall((n, k) => lock.get(n).exists(_.key == k)) then lock else Map.empty

  /** The first attempt: the lock's result and premises where its key matches ([[complete]]), else the prover's on the
    * obligation without premises. A result read from the lock is final: no round retries it.
    */
  private def first(unit: CompilationUnit, known: Option[PropsLock.Entry], keys: Map[String, String], pp: Pending) =
    pp.ob match
      case Left(why) => Decided("-", false, pp.atSites(Result.Open(why, 0)), Nil)
      case Right(l)  =>
        val key = keys(pp.name)
        known.fold {
          val (result, used) = orInduct(unit, l, Set.empty)(prove(unit, l.plain, unit.proverSteps))
          Decided(key, false, pp.atSites(result), used)
        }(k => Decided(key, true, k.result, k.used))

  /** `ob` decided by the unit's prover; one with products of variables that it leaves open is tried again, in the rest of
    * the budget, with the lemmas for them ([[Products]]), as a range goal is. A counterexample of the lemmas' obligation
    * counts only where it is one of `ob`.
    */
  private def prove(unit: CompilationUnit, ob: Obligation, budget: Long): Result =
    unit.prover(ob, budget) match
      case Result.Open(_, spent) if Products.in(ob) && spent < budget =>
        Prover.after(spent)(unit.prover(Products.linear(ob), budget - spent) match
          case r: Result.Refuted if !ob.refutedBy(r.values) => Result.Open(Prover.unchecked, r.steps)
          case other                                        => other)
      case decided => decided

  /** The proof of `l` by induction with the lemmas `names`, within `budget`: the first attempt whose cases are all proved,
    * with what it rests on; else the steps spent. Each attempt has an equal share of what is left.
    */
  private def induct(unit: CompilationUnit, l: Lowered, names: Set[String], budget: Long): (Result, List[String]) =
    @annotation.tailrec
    def from(todo: List[Induction.Attempt], spent: Long): (Result, List[String]) = todo match
      case Nil       => Result.Open("", spent) -> Nil
      case a :: rest =>
        val share = (budget - spent) / todo.size
        val tried = a.cases.foldLeft[Result](Result.Proved(0)) {
          case (Result.Proved(n), c) => Prover.after(n)(prove(unit, c, share - n))
          case (failed, _)           => failed
        }
        tried match
          case Result.Proved(n) => Result.Proved(spent + n) -> (l.defining ++ a.lemmas).distinct
          case other            => from(rest, spent + other.steps)
    if l.recurs then from(l.inductions(names).toList, 0) else Result.Open("", 0) -> Nil

  /** `r`, or a proof by induction in half of the budget that it left ([[induct]]). */
  private def orInduct(unit: CompilationUnit, l: Lowered, names: Set[String])(r: Result): (Result, List[String]) =
    r match
      case Result.Open(why, spent) =>
        induct(unit, l, names, (unit.proverSteps - spent) / 2) match
          case (p: Result.Proved, used) => Prover.after(spent)(p) -> used
          case (other, _)               => Result.Open(why, spent + other.steps) -> Nil
      case _ => r -> Nil

  /** Rounds of attempts with premises: an open prop not read from `props.lock` is tried again, in the rest of its
    * budget, with the candidates that are `proved` or `assumed` so far, whenever that set has grown (the `proved` ones
    * first, then all, then minimised: [[search]]). A proof rests only on premises whose status came from an earlier
    * round and that do not rest on it ([[restsOn]]); the props of a round are retried one after another, in their
    * order, so each sees what the earlier ones now rest on, and no prop rests on itself, and a prop that is its own proof rests
    * on nothing.
    */
  @annotation.tailrec
  private def rounds(unit: CompilationUnit, props: List[Pending], ds: List[Decided]): List[Decided] =
    val statuses = weaken(props, ds)
    val next = props.zipWithIndex.foldLeft(ds.toVector) { case (acc, (pp, i)) =>
      val used = props.map(_.name).zip(acc.map(_.used)).toMap
      val offerable = (q: String) => statuses.get(q).filter(s => s.counts && !restsOn(used)(q, pp.name))
      acc.updated(i, retry(unit, pp, acc(i), offerable))
    }.toList
    if next == ds then ds else rounds(unit, props, next)

  /** Whether `q`'s proof rests on `n`, through the premises of its premises, by the premises each proof `used`. */
  private def restsOn(used: Map[String, List[String]])(q: String, n: String): Boolean =
    @annotation.tailrec
    def reach(todo: List[String], seen: Set[String]): Boolean = todo match
      case `n` :: _             => true
      case m :: rest if seen(m) => reach(rest, seen)
      case m :: rest            => reach(used.getOrElse(m, Nil) ++ rest, seen + m)
      case Nil                  => false
    reach(used.getOrElse(q, Nil), Set.empty)

  /** `pp` tried again with the candidates `offerable` gives a status for. */
  private def retry(unit: CompilationUnit, pp: Pending, d: Decided, offerable: String => Option[PropStatus]): Decided =
    (pp.ob, d.result) match
      case (Right(l), Result.Open(_, _)) if !d.recorded =>
        val statuses = l.candidates.flatMap(n => offerable(n).map(n -> _))
        val offered = statuses.map(_._1)
        if offered.isEmpty || offered == d.tried then d
        else
          val proved = statuses.collect { case (n, PropStatus.Proved) => n }
          val sets = List(proved, offered).filter(_.nonEmpty).distinct
          val lemmas = sets.map(_.toSet.intersect(l.lemmas.map(_.name).toSet)).filter(_.nonEmpty).distinct
          val inductive = lemmas.foldLeft(d.result -> List.empty[String]) { case ((r, used), names) =>
            r match
              case _: Result.Open => orInduct(unit, l, names)(r)
              case _              => r -> used
          }
          val (result, used) = inductive match
            case (Result.Open(_, n), _) =>
              val premises = sets.map(_.intersect(l.premises.map(_.name))).filter(_.nonEmpty).distinct
              if premises.isEmpty then inductive else search(unit, l, premises, n)
            case shown => shown
          d.copy(result = result, used = used, tried = offered)
      case _ => d

  /** A proof from premises within the rest of one prop's budget (Rule P7.2): from each of `sets` in turn (the `proved`
    * premises alone, then every usable one) until one proves the prop, which is then minimised: its premises are dropped
    * one at a time, in the candidates' order, each kept where the prop is not proved without it. Where the budget runs
    * out, the smallest set proved so far is kept *(author's choice)*: each set kept has proved the prop. The result
    * counts the steps from the prop's first attempt, with the premises the proof rests on.
    */
  private def search(unit: CompilationUnit, l: Lowered, sets: List[List[String]], spent: Long): (Result, List[String]) =
    def attempt(premises: List[String], spent: Long): Result =
      prove(unit, l.withPremises(premises.toSet), unit.proverSteps - spent)
    def minimised(start: List[String], spent: Long): (Result, List[String]) =
      val (kept, total) = start.foldLeft((start, spent)) { case ((k, s), q) =>
        if k.size <= 1 || s >= unit.proverSteps then (k, s)
        else
          val without = k.filterNot(_ == q)
          attempt(without, s) match
            case Result.Proved(n) => (without, s + n)
            case other            => (k, s + other.steps)
      }
      (Result.Proved(total), kept)
    attempt(sets.head, spent) match
      case Result.Proved(n)                                                        => minimised(sets.head, spent + n)
      case Result.Open(_, n) if sets.tail.nonEmpty && spent + n < unit.proverSteps =>
        search(unit, l, sets.tail, spent + n)
      case other => (Prover.after(spent)(other), Nil)

  /** The statuses of `props`, and of the laws of bounds among their premises, `proved` for every type (Rule P7.2). */
  private def weaken(props: List[Pending], ds: List[Decided]): Map[String, PropStatus] =
    val laws = props.flatMap(_.ob.toOption.toList.flatMap(l => l.premises ++ l.unread)).filter(_.law).map(_.name ->
      PropStatus.Proved)
    Premises.weaken(props.zip(ds).map((pp, d) => (pp.name, pp.decl.assumed, d.result, d.used)), laws.toMap)

  /** What the prover makes of `p`, typed in `unit` with `self` as its `Self`, by the bodies its calls run: its status, and
    * the counterexample where it refutes it.
    */
  private[fixed] def shows(unit: CompilationUnit, p: Trees.PropDecl, self: Type): (PropStatus, Option[String]) =
    val own = Premises.Home(p.name, List(p), Some(self), Nil, None)
    obligation(unit, own, p, Nil).map(_.matching(Nil)).fold(
      _ => (PropStatus.Open, None),
      { l =>
        val found = prove(unit, l.withPremises(l.premises.filter(_.law).map(_.name).toSet), unit.proverSteps)
        val result = orInduct(unit, l, Set.empty)(found)._1
        (PropStatus.of(result, assumed = false), counterexample(result, l.plain))
      }
    )

  /** The obligation of `p`, declared in `own`, and its candidate premises, the `bodies` of its calls among them; `Left` with the reason outside the
    * fragment. Its data values are `free` ([[Obligation]]) where no data type it or a candidate names has an invariant
    * (an invariant's own obligation names its type).
    */
  private def obligation(
      unit: CompilationUnit,
      own: Premises.Home,
      p: Trees.PropDecl,
      homes: List[Premises.Home],
      bodies: Boolean = true
  ): Either[String, Lowered] =
    val ambient = Ambient(own.typedSelf, own.self)
    val tree = body(unit, p)
    val found = PropFunctions.Found()
    val equivalence = unit.typing.exists(_.equivalences.exists(_.prop.contains(p.span)))
    val defs =
      if equivalence then PropBody.definitions(unit, tree, ambient)(bodyOf(unit, own))
      else if own.law then own.self.toList.flatMap(Premises.ofLaw(unit, _)).map(q => (q.formula, q.data))
      else Nil
    for
      lowered <- PropBody.lowered(unit, tree, ambient, equivalence, found = found)
      shapes <- PropData.shapes(unit, tree, ambient)
      data = (shapes.values.toList ++ defs.flatMap(_._2)).distinctBy(_.name).sortBy(_.name)
      calls = bodies && Prover.formulaTerms(lowered.value).exists(Laws.isCall)
      all = Premises.of(unit, own, p, homes) ++
        (if calls then PropCalls.definitions(unit, tree, ambient, found) else Nil)
      (unread, premises) = all.partition(q => Premises.returnsData(q.formula))
      (recursive, hypotheses) = defs.map(_._1).partition(Premises.returnsData)
      evaluated = hypotheses ++ recursive ++ unread.map(_.formula)
    yield Lowered(
      Obligation(
        lowered.vars,
        hypotheses,
        lowered.value,
        data,
        !(data ++ all.flatMap(_.data)).exists(_.guarded),
        evaluated.filter(Witness.defined(_).nonEmpty)
      ),
      premises,
      unread,
      Option.when(bodies)(() => Premises.beside(unit, homes, own, p, found))
    )

  /** A prop's body: the written-out form of the short form of an equivalence (`spec/type_system.md` Rule 6.2.h). */
  def body(unit: CompilationUnit, p: Trees.PropDecl): Tree =
    unit.typing.flatMap(_.types.expanded(p.body)).getOrElse(p.body)

  /** The body a side of an equivalence in the satisfaction `own` names, by its call (`fixed.typer.Merges.bodyOf`). */
  private def bodyOf(unit: CompilationUnit, own: Premises.Home)(call: Trees.StaticCall): Option[Trees.InstanceMethod] =
    unit.typing.zip(own.self).flatMap((s, self) => fixed.typer.Merges.bodyOf(s, unit.items, self, call))

  /** The props declared in a prop's home among `items`, with names qualified by their owner (`spec/properties.md`
    * Rule P4.3.a): the top level, a `cap` body, a `data` body, a `satisfies` block, and the statements of a top-level refinement-cap
    * body (`fn -> cap`). The typer reports every other prop as `E100`.
    */
  def declared(items: List[Tree]): List[(String, Trees.PropDecl)] =
    homes(items).flatMap((_, owner, props) => props.map(p => named(owner, p) -> p))

  /** The name of `p` declared in `owner`, empty at the top level. */
  private[prover] def named(owner: String, p: Trees.PropDecl): String =
    if owner.isEmpty then p.name else s"$owner.${p.name}"

  /** The declarations among `items` that are a prop's home, each with the name that qualifies its props and its props. */
  def homes(items: List[Tree]): List[(Tree, String, List[Trees.PropDecl])] =
    val satisfied = items.collect { case s: Trees.SatisfiesDecl => s"${s.typeName}.${capName(s.capRef)}" }
    items.flatMap {
      case d: Trees.DataDecl      => Some((d, d.name, declaredIn(d.props)))
      case c: Trees.CapDecl       => Some((c, c.name, declaredIn(c.body)))
      case s: Trees.SatisfiesDecl =>
        val home = s"${s.typeName}.${capName(s.capRef)}"
        val named = if satisfied.count(_ == home) > 1 then s"${s.typeName}.${written(s.capRef)}" else home
        Some((s, named, declaredIn(s.mappings)))
      case f @ Trees.FnDecl(_, _, _, Some(_: Trees.CapType), _, _, _) => Some((f, f.name, ofFn(f)))
      case p: Trees.PropDecl                                          => Some((p, "", List(p)))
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

  /** A capability with its arguments as written, without spaces (`Holder[u8]`, `Holder[(String,Box[u8])]`): where a
    * type satisfies one capability at two instantiations, its props are named apart by them (Rule P10.2).
    */
  private[prover] def written(t: Tree): String =
    def of(a: Option[Tree]) = a.fold("")(o => s"[${written(o)}]")
    t match
      case r: Trees.NamedRef              => r.name + of(r.ofArg)
      case Trees.TypeRef(n, a, _)         => n + of(a)
      case Trees.PrimitiveType(n, _)      => n
      case Trees.TupleArrowLhs(ts, _)     => ts.map(written).mkString("(", ",", ")")
      case Trees.ArrowType(l, r, _, _, _) => s"${written(l)}->${written(r)}"
      case _: Trees.UnitType              => "()"
      case _                              => "_"

  /** `if c: x else: y` of conditions, as every reader of a prop body writes it. */
  def choice(c: Formula, x: Formula, y: Formula): Formula =
    Formula.Or(Formula.And(c, x), Formula.And(Formula.Not(c), y))

  /** The comparison operators of Fixed and the prover's. */
  val comparison: Map[Trees.BinOperator, CmpOp] =
    import Trees.BinOperator as B
    Map(B.Eq -> CmpOp.Eq, B.Neq -> CmpOp.Neq, B.Lt -> CmpOp.Lt, B.Le -> CmpOp.Le, B.Gt -> CmpOp.Gt, B.Ge -> CmpOp.Ge)

  /** The arithmetic operators of Fixed and the prover's. */
  val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] =
    import Trees.BinOperator as B
    Map(
      B.Add -> Term.Add.apply,
      B.Sub -> Term.Sub.apply,
      B.Mul -> Term.Mul.apply,
      B.Div -> Term.Div.apply,
      B.Mod -> Term.Mod.apply
    )

  /** `a && b`, `a || b` and `a implies b`: the operands, and the formula the connective makes of theirs. */
  object Connective:
    def unapply(e: Tree): Option[(Tree, Tree, (Formula, Formula) => Formula)] = e match
      case Trees.BinOp(Trees.BinOperator.And, a, b, _) => Some((a, b, Formula.And(_, _)))
      case Trees.BinOp(Trees.BinOperator.Or, a, b, _)  => Some((a, b, Formula.Or(_, _)))
      case Trees.Implies(a, b, _)                      => Some((a, b, Formula.Implies(_, _)))
      case _                                           => None

  /** An integer literal, negated or not: its value. */
  object IntLiteral:
    def unapply(e: Tree): Option[BigInt] = Trees.bare(e) match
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
  private def diagnostics(
      requireProved: Boolean,
      broken: Map[String, PropsLock.Broken]
  )(v: PropVerdict): List[Diagnostic] =
    val unnecessary = Option.when(v.assumed && v.status == PropStatus.Proved) {
      Diagnostic(Severity.Warning, DiagCode.W108, v.span, s"prop ${v.name} is proved; `assume` is unnecessary")
    }
    val unproved = Option.when(requireProved && (v.status == PropStatus.Assumed || v.status == PropStatus.Open)) {
      Diagnostic(Severity.Error, DiagCode.E106, v.span, s"prop ${v.name} is not proved (status: ${v.status.word})")
    }
    val failed = v.counterexample.map(c =>
      Diagnostic(
        Severity.Error,
        DiagCode.E102,
        v.span,
        s"prop failed: ${v.name}; counterexample: $c",
        broken.get(v.name).map(_.hint)
      )
    )
    failed.toList ++ unnecessary ++ unproved

  /** A refuted prop's counterexample, its binders' values (Rule P8.4): `E102`, for an `assume prop` too (Rule P7.1,
    * step 4).
    */
  private def counterexample(result: Result, ob: Obligation): Option[String] = result match
    case Result.Refuted(values, _, data) =>
      def shown(n: String, t: Sort) = data.getOrElse(n, if t == VarType.Bool then values(n) == 1 else values(n))
      Some(ob.vars.map((n, t) => s"$n = ${shown(n, t)}").mkString(", "))
    case _ => None
