package fixed.prover

import dev.constructive.eo.generics.plate
import dev.constructive.eo.optics.Plated

/** A variable's sort: one of the finite primitive types of Fixed, or an opaque type (such as `Self`) whose values the
  * prover treats as uninterpreted.
  */
sealed trait Sort:
  /** The Fixed spelling: `u8`, `bool`, `Self`. */
  def spelling: String

  /** The number of values, when the sort has finitely many. */
  def size: Option[BigInt]

/** The integer variables of a goal, by name. */
type IntVars = List[(String, VarType)]

/** A sort whose values the prover reads as integers. */
sealed trait IntSort extends Sort:
  /** Whether a literal `v` of this type is in the fragment. */
  def contains(v: BigInt): Boolean

/** The type of a variable: a bounded integer type of Fixed with its range, or `bool`, which ranges over 0 (false) and 1
  * (true).
  */
enum VarType(val lo: BigInt, val hi: BigInt) extends IntSort:
  case I8 extends VarType(-(BigInt(1) << 7), (BigInt(1) << 7) - 1)
  case I16 extends VarType(-(BigInt(1) << 15), (BigInt(1) << 15) - 1)
  case I32 extends VarType(-(BigInt(1) << 31), (BigInt(1) << 31) - 1)
  case I64 extends VarType(-(BigInt(1) << 63), (BigInt(1) << 63) - 1)
  case U8 extends VarType(0, (BigInt(1) << 8) - 1)
  case U16 extends VarType(0, (BigInt(1) << 16) - 1)
  case U32 extends VarType(0, (BigInt(1) << 32) - 1)
  case U64 extends VarType(0, (BigInt(1) << 64) - 1)
  case Bool extends VarType(0, 1)

  /** The Fixed spelling: `i8`, `u64`, `bool`. */
  def spelling: String = toString.toLowerCase

  def size: Option[BigInt] = Some(hi - lo + 1)

  def contains(v: BigInt): Boolean = lo <= v && v <= hi

  /** Whether every value of `t` is one of this type. */
  def holds(t: VarType): Boolean = contains(t.lo) && contains(t.hi)

object VarType:
  /** The type spelled `name` in Fixed, if it is one of these. */
  def named(name: String): Option[VarType] = values.find(_.spelling == name)

  /** The integer type spelled `name`, if it is one. */
  def integer(name: String): Option[VarType] = named(name).filter(_ != Bool)

  /** The integer type that member `name` of `ToInteger` gives: `u8` for `toU8`. */
  def target(name: String): Option[VarType] = integer(name.stripPrefix("to").toLowerCase)

object Sort:
  /** A value of a type the prover does not interpret (`Self`): it may be compared and passed to uninterpreted calls. */
  final case class Opaque(typeName: String) extends Sort:
    def spelling: String = typeName

    def size: Option[BigInt] = None

  /** A value of a type known only by a bound that reaches `Integral`: an integer without limits, since the integers are a
    * model of its laws (`spec/properties.md` Rule P4.2.a). The laws give a meaning to the literals 0 and 1 only.
    */
  final case class Unbounded(typeName: String) extends IntSort:
    def spelling: String = typeName

    def size: Option[BigInt] = None

    def contains(v: BigInt): Boolean = v == 0 || v == 1

  /** A value of a data type; its variants and fields are the [[Obligation.data]] entry of that spelling. */
  final case class Data(typeName: String) extends Sort:
    def spelling: String = typeName

    def size: Option[BigInt] = None

/** An integer term over mathematical integers: no wrap-around. */
enum Term:
  case Var(name: String)
  case Const(value: BigInt)
  case Add(l: Term, r: Term)
  case Sub(l: Term, r: Term)

  /** In the fragment only when one side has no variable. */
  case Mul(l: Term, r: Term)

  /** Truncated-toward-zero division, as LLVM `sdiv` and Scala `BigInt./`; undefined when `r` is zero. */
  case Div(l: Term, r: Term)

  /** Truncated-toward-zero remainder, as LLVM `srem` and Scala `BigInt.%`; undefined when `r` is zero. */
  case Mod(l: Term, r: Term)

  /** `if cond then thenBranch else elseBranch` over integers. */
  case Ite(cond: Formula, thenBranch: Term, elseBranch: Term)

  /** An uninterpreted function application (`size(s)`, `hash(a)`), with its declared integer result type, whose range
    * its value has, or the data type it returns ([[Obligation.returnsData]]), if it has one of these.
    */
  case App(fn: String, args: List[Term], result: Option[Sort] = None)

  /** A data value built by the constructor `variant` of the data type `data`. */
  case Ctor(data: String, variant: String, args: List[Term])

  /** The field `field` of the constructor `variant` of `data`, read from `arg` (an ADT selector). */
  case Field(data: String, variant: String, field: String, arg: Term)

enum CmpOp:
  case Eq, Neq, Lt, Le, Gt, Ge

  /** Whether the comparison holds of two values whose `compare` gives `sign`. */
  def holds(sign: Int): Boolean = this match
    case Eq  => sign == 0
    case Neq => sign != 0
    case Lt  => sign < 0
    case Le  => sign <= 0
    case Gt  => sign > 0
    case Ge  => sign >= 0

enum Formula:
  case Lit(value: Boolean)

  /** A variable of type `bool`. */
  case BoolVar(name: String)
  case Cmp(op: CmpOp, l: Term, r: Term)
  case Not(f: Formula)
  case And(l: Formula, r: Formula)
  case Or(l: Formula, r: Formula)
  case Implies(l: Formula, r: Formula)
  case Iff(l: Formula, r: Formula)

  /** A premise: `body` holds for every value of `binders` in its sort's range; its body names no other variable. */
  case All(binders: List[(String, Sort)], body: Formula)

  /** Whether `arg` was built by the constructor `variant` of `data` (an ADT tester). */
  case Test(data: String, variant: String, arg: Term)

object Formula:
  /** `if c: x else: y` of conditions, as every reader of a prop body writes it. */
  def choice(c: Formula, x: Formula, y: Formula): Formula =
    Formula.Or(Formula.And(c, x), Formula.And(Formula.Not(c), y))

/** A data type's shape: its variants and their fields, with the sorts the fields of a value have. `guarded`: the type
  * has an invariant (Rule P3.2), so a value of it is not any value of its shape.
  */
final case class DataSort(name: String, variants: List[DataVariant], guarded: Boolean = false)

/** One variant of a data type: its constructor and its fields in declaration order. */
final case class DataVariant(name: String, fields: List[(String, Sort)])

/** A proof obligation: for every value of `vars` in its sort's range, the `hypotheses` imply the `goal`. `data` gives
  * the shape of every data sort the obligation mentions, by spelling; a premise (`Formula.All`) is a hypothesis.
  * `free`: every value of its data sorts is one a program can build (no invariant restricts one), so a counterexample
  * of data values may be confirmed (`Witness`); `definitions`: the hypotheses that define a function by the program's
  * own body (`T.Le`), which that confirmation evaluates; a law of the same shape (`nonStrict`) is none. `instances`: the hypotheses that
  * are instances of premises, which it leaves out as it does the premises.
  */
final case class Obligation(
    vars: List[(String, Sort)],
    hypotheses: List[Formula],
    goal: Formula,
    data: List[DataSort] = Nil,
    free: Boolean = false,
    definitions: List[Formula] = Nil,
    instances: List[Formula] = Nil
):

  /** The variant `v` of the data sort `d`, by its shape. */
  def variant(d: String, v: String): Option[DataVariant] = data.find(_.name == d).flatMap(_.variants.find(_.name == v))

  /** Whether `values` is a counterexample: every variable in its range, the hypotheses true and the goal false. A variable
    * missing from `values`, or a variable the obligation does not declare, makes this false. An undefined operation
    * (division by zero) or an uninterpreted call makes it false too.
    */
  def refutedBy(values: Map[String, BigInt]): Boolean =
    vars.forall {
      case (n, t: VarType)   => values.get(n).exists(t.contains)
      case (_, Sort.Data(_)) => false
      case (n, _)            => values.contains(n)
    } &&
      Obligation.mentioned(this).subsetOf(vars.map(_._1).toSet) &&
      Obligation.holds(hypotheses, values) &&
      Obligation.evalFormula(goal, values).contains(false)

object Obligation:
  /** Whether the size `n` is a constant or one of `premises` speaks of it. */
  def spoken(n: Term, premises: List[Formula]): Boolean =
    val vs = names(n)
    vs.isEmpty || premises.exists(h => vs.exists(names(h)))

  /** That each of `values` is there: what is read as a field of a variant stands in a value of that variant. A statement
    * about every value of a type says nothing where there is none, and a type may have no value at all, as one whose
    * invariant nothing upholds: the head of a list of these is there only where the list is not empty, so never.
    */
  def present(values: List[Term]): List[Formula] =
    def there(t: Term): List[Formula] = t match
      case Term.Field(d, v, _, of) => Formula.Test(d, v, of) :: there(of)
      case Term.Ctor(_, _, args)   => args.flatMap(there)
      case _                       => Nil
    values.flatMap(there).distinct

  /** Whether the goal of `ob` is among its hypotheses, by its form, each part of a conjunction for itself: a value
    * built under a test of its invariant's own predicate asks for no more, however large the predicate.
    */
  def assumed(ob: Obligation): Boolean =
    def parts(f: Formula): List[Formula] = f match
      case Formula.And(l, r) => parts(l) ++ parts(r)
      case Formula.Lit(true) => Nil
      case other             => List(other)
    parts(folded(ob.goal)).forall(ob.hypotheses.flatMap(h => parts(folded(h))).toSet)

  /** `f` without the literals in it, but where it is one. */
  private[fixed] def folded(f: Formula): Formula = f match
    case Formula.Not(g) =>
      folded(g) match
        case Formula.Lit(b) => Formula.Lit(!b)
        case other          => Formula.Not(other)
    case Formula.And(l, r)     => joined(l, r, unit = true)(Formula.And(_, _))
    case Formula.Or(l, r)      => joined(l, r, unit = false)(Formula.Or(_, _))
    case Formula.Implies(l, r) => joined(Formula.Not(l), r, unit = false)((_, g) => Formula.Implies(folded(l), g))
    case Formula.Iff(l, r)     =>
      List(folded(l), folded(r)).partition(f => f == Formula.Lit(true) || f == Formula.Lit(false)) match
        case (List(b, c), _)    => Formula.Lit(b == c)
        case (List(b), List(g)) => if b == Formula.Lit(true) then g else folded(Formula.Not(g))
        case (_, sides) => if sides.distinct.sizeIs == 1 then Formula.Lit(true) else Formula.Iff(sides(0), sides(1))
    case other => other

  /** `l` and `r` under an operation that a literal `unit` leaves as they are and the other literal decides. */
  private def joined(l: Formula, r: Formula, unit: Boolean)(op: (Formula, Formula) => Formula): Formula =
    val sides = List(folded(l), folded(r)).filter(_ != Formula.Lit(unit))
    if sides.contains(Formula.Lit(!unit)) then Formula.Lit(!unit)
    else sides.reduceOption(op).getOrElse(Formula.Lit(unit))

  /** Whether `t` is a call that returns a data value, which has no translation for the solver: only [[Induction]] reads
    * one.
    */
  def returnsData(t: Term): Boolean = t match
    case Term.App(_, _, Some(_: Sort.Data)) => true
    case _                                  => false

  /** The value of `t`, when every variable of `t` has a value and every operation is defined; a call and a data
    * value have none.
    */
  def evalTerm(t: Term, values: Map[String, BigInt]): Option[BigInt] =
    integers.term(t, env(values), 0).collect { case Witness.Value.Num(v, _) => v }

  /** The value of `f`, when every variable has a value and every operation is defined; `&&`, `||` and `implies`
    * evaluate their right operand only when it decides. A premise and a variant test have none.
    */
  def evalFormula(f: Formula, values: Map[String, BigInt]): Option[Boolean] = integers.formula(f, env(values), 0)

  /** The evaluation without definitions or data shapes: a call and a data value are undefined. */
  private val integers = Witness.Eval(Map.empty, None)

  private def env(values: Map[String, BigInt]): String => Option[Witness.Value] =
    values.get(_).map(Witness.Value.Num(_))

  /** The value of `f`, with an undefined operation or a missing variable read as false. */
  def eval(f: Formula, values: Map[String, BigInt]): Boolean = evalFormula(f, values).getOrElse(false)

  /** Whether every hypothesis holds; an undefined one reads as false. */
  private[fixed] def holds(hypotheses: List[Formula], values: Map[String, BigInt]): Boolean =
    hypotheses.forall(h => evalFormula(h, values).contains(true))

  /** `t` with every variable `n` renamed `r(n)`; an uninterpreted function keeps its name. */
  def renamed(t: Term, r: String => String): Term = Products.mapped(t) {
    case Term.Var(n)       => Term.Var(r(n))
    case Term.Ite(c, a, b) => Term.Ite(renamed(c, r), renamed(a, r), renamed(b, r))
  }

  def renamed(f: Formula, r: String => String): Formula = f match
    case Formula.All(bs, body) =>
      Formula.All(bs, renamed(body, n => if bs.exists(_._1 == n) then n else r(n)))
    case _ => Products.replaced(f, renamed(_, r), n => Formula.BoolVar(r(n)))

  /** `ob` with its variables named by their order, `#v0` first, and the new name of each: obligations that differ in
    * their variables' names alone are then one.
    */
  def numbered(ob: Obligation): (Obligation, Map[String, String]) =
    val names = ob.vars.map(_._1).distinct.zipWithIndex.map((n, i) => n -> s"#v$i").toMap
    def in(f: Formula) = renamed(f, n => names.getOrElse(n, n))
    val named = ob.copy(
      vars = ob.vars.map((n, t) => names(n) -> t),
      hypotheses = ob.hypotheses.map(in),
      goal = in(ob.goal),
      definitions = ob.definitions.map(in),
      instances = ob.instances.map(in)
    )
    (named, names)

  /** `t` as text, each variable `n` as `name(n)`. */
  def show(t: Term, name: String => String): String = t match
    case Term.Var(n)            => name(n)
    case Term.Const(v)          => v.toString
    case Term.Ite(c, a, b)      => s"(if ${show(c, name)}: ${show(a, name)} else: ${show(b, name)})"
    case Term.App(fn, args, _)  => s"$fn(${args.map(show(_, name)).mkString(", ")})"
    case Term.Ctor(_, v, as)    => s"$v(${as.map(show(_, name)).mkString(", ")})"
    case Term.Field(_, _, f, a) => s"${show(a, name)}.$f"
    case Term.Add(l, r)         => s"(${show(l, name)} + ${show(r, name)})"
    case Term.Sub(l, r)         => s"(${show(l, name)} - ${show(r, name)})"
    case Term.Mul(l, r)         => s"${show(l, name)} * ${show(r, name)}"
    case Term.Div(l, r)         => s"(${show(l, name)} / ${show(r, name)})"
    case Term.Mod(l, r)         => s"(${show(l, name)} % ${show(r, name)})"

  private val cmp =
    Map(CmpOp.Eq -> "==", CmpOp.Neq -> "!=", CmpOp.Lt -> "<", CmpOp.Le -> "<=", CmpOp.Gt -> ">", CmpOp.Ge -> ">=")

  /** `f` as Fixed-like text, each variable `n` as `name(n)`. */
  def show(f: Formula, name: String => String = identity): String =
    f match
      case Formula.Lit(b)        => b.toString
      case Formula.BoolVar(n)    => name(n)
      case Formula.Cmp(op, l, r) => s"${show(l, name)} ${cmp(op)} ${show(r, name)}"
      case Formula.Not(g)        => s"!(${show(g, name)})"
      case Formula.And(l, r)     => s"${show(l, name)} && ${show(r, name)}"
      case Formula.Or(l, r)      => s"(${show(l, name)} || ${show(r, name)})"
      case Formula.Implies(l, r) => s"(${show(l, name)} implies ${show(r, name)})"
      case Formula.Iff(l, r)     => s"(${show(l, name)} == ${show(r, name)})"
      case Formula.All(bs, body) =>
        s"(forall ${bs.map((n, s) => s"$n: ${s.spelling}").mkString(", ")} -> ${show(body, name)})"
      case Formula.Test(_, v, a) => s"$v?(${show(a, name)})"

  /** `ob` as text: its hypotheses, then its goal. */
  def show(ob: Obligation): String =
    if ob.hypotheses.isEmpty then show(ob.goal) else ob.hypotheses.map(show(_)).mkString("; ") + " => " + show(ob.goal)

  /** The value of `t` when it has no variable and every operation is defined. */
  def constant(t: Term): Option[BigInt] = evalTerm(t, Map.empty)

  /** Whether a constant written in `x` is one that `p` holds of. */
  def constant(x: Term | Formula, p: BigInt => Boolean): Boolean = x match
    case Term.Const(v) => p(v)
    case other         => Plated.children(other).exists(constant(_, p))

  /** The arithmetic `t` performs on its two operands. */
  private[fixed] def operation(t: Term): (BigInt, BigInt) => Option[BigInt] = t match
    case Term.Add(_, _) => (a, b) => Some(a + b)
    case Term.Sub(_, _) => (a, b) => Some(a - b)
    case Term.Mul(_, _) => (a, b) => Some(a * b)
    case Term.Div(_, _) => (a, b) => if b == 0 then None else Some(a / b)
    case Term.Mod(_, _) => (a, b) => if b == 0 then None else Some(a % b)
    case _              => (_, _) => None

  /** The number of comparisons in `f`, its size. */
  def comparisons(f: Formula): Int = f match
    case Formula.Not(g) => comparisons(g)
    case other          => operands(other).fold(1)((l, r) => comparisons(l) + comparisons(r))

  /** The parts of a term or a formula, each a term or a formula, in field order. */
  private[fixed] given parts: Plated[Term | Formula] = plate[Term | Formula]

  /** Every variable name `x` mentions freely. */
  def names(x: Term | Formula): Set[String] = names(x, Set.empty)

  private def names(x: Term | Formula, found: Set[String]): Set[String] = x match
    case Term.Var(n)           => found + n
    case Formula.BoolVar(n)    => found + n
    case Formula.All(bs, body) => found ++ (names(body) -- bs.map(_._1))
    case other                 => Plated.children(other).foldLeft(found)((ns, part) => names(part, ns))

  /** The two operands of a binary term, when `t` is one. */
  def operands(t: Term): Option[(Term, Term)] = t match
    case Term.Add(l, r) => Some((l, r))
    case Term.Sub(l, r) => Some((l, r))
    case Term.Mul(l, r) => Some((l, r))
    case Term.Div(l, r) => Some((l, r))
    case Term.Mod(l, r) => Some((l, r))
    case _              => None

  /** The two operands of a binary formula, when `f` is one. */
  def operands(f: Formula): Option[(Formula, Formula)] = f match
    case Formula.And(l, r)     => Some((l, r))
    case Formula.Or(l, r)      => Some((l, r))
    case Formula.Implies(l, r) => Some((l, r))
    case Formula.Iff(l, r)     => Some((l, r))
    case _                     => None

  /** The obligation of `goal` over the premises that share a variable with it, transitively; none if `goal` has no
    * variable.
    */
  def linked(vars: List[(String, Sort)], all: Vector[Formula], goal: Formula): Option[Obligation] =
    val named = all.map(names)
    val mentions = named.indices.flatMap(i => named(i).map(_ -> i)).groupMap(_._1)(_._2)

    /** The premises in the order they are reached, those reached together in their own order. */
    @scala.annotation.tailrec
    def close(seen: Set[String], kept: Vector[Int], had: Set[Int], last: Set[String]): (Set[String], Vector[Int]) =
      val linked = last.flatMap(mentions.getOrElse(_, Nil)).filterNot(had).toVector.sorted
      val found = linked.flatMap(named).toSet -- seen
      if linked.isEmpty then (seen, kept) else close(seen ++ found, kept ++ linked, had ++ linked, found)
    val goalNames = names(goal)
    Option.when(goalNames.nonEmpty) {
      val (used, premises) = close(goalNames, Vector.empty, Set.empty, goalNames)
      Obligation(vars.filter((n, _) => used(n)), premises.map(all).toList, goal)
    }

  /** Every variable name `ob` mentions in its hypotheses and goal. */
  def mentioned(ob: Obligation): Set[String] = (ob.goal :: ob.hypotheses).flatMap(names).toSet

  /** Whether `ob` stays in linear integer arithmetic: no division, modulo, conditional term, uninterpreted call, data
    * value, premise, or opaque variable.
    */
  def theoryFree(ob: Obligation): Boolean =
    ob.vars.forall {
      case (_, _: IntSort) => true
      case _               => false
    } && (ob.goal :: ob.hypotheses).forall(linear)

  private def linear(x: Term | Formula): Boolean = x match
    case _: (Term.Div | Term.Mod | Term.Ite) => false
    case other                               => !opaque(other) && Plated.children(other).forall(linear)

  /** Whether `x` itself is a call, a data value, a premise or a variant test. */
  private def opaque(x: Term | Formula): Boolean = x match
    case _: (Term.App | Term.Ctor | Term.Field | Formula.All | Formula.Test) => true
    case _                                                                   => false

  /** Whether `ob` mentions an uninterpreted function, a data value, a premise or an opaque variable, which a
    * countermodel cannot evaluate.
    */
  def hasUninterpreted(ob: Obligation): Boolean =
    ob.vars.exists {
      case (_, _: IntSort) => false
      case _               => true
    } || (ob.goal :: ob.hypotheses).exists(applied)

  private def applied(x: Term | Formula): Boolean = opaque(x) || Plated.children(x).exists(applied)

/** What the prover found, with the number of steps it used. */
enum Result:
  case Proved(steps: Long)

  /** Values for every variable under which the hypotheses hold and the goal does not; checked by evaluation. The
    * integer and `bool` values are in `values`, the data values in `data`, as Fixed writes them (`Witness`).
    */
  case Refuted(values: Map[String, BigInt], steps: Long, data: Map[String, String] = Map.empty)

  /** Undecided: the budget ran out, or the obligation is outside the fragment. */
  case Open(reason: String, steps: Long)

  def steps: Long

  def proved: Boolean = this match
    case _: Proved => true
    case _         => false
