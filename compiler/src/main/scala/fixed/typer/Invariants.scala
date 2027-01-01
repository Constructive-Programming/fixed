package fixed.typer

import fixed.ast.Trees.PropDecl
import fixed.ast.{IntLiteral, PropDecls, Tree, Trees}
import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, SymbolicTerm, Type}
import fixed.diagnostics.DiagCode
import fixed.prover.*
import fixed.source.Span

/** The invariants of a data type (`spec/properties.md` Rules P3.2, P3.2.a): each prop of a `data` body that speaks of a
  * value of the type ([[ofValue]]) is checked where a value is built ([[site]], [[mapping]]).
  *
  * A prop is read as a formula of one value of a known variant ([[formula]]): its body with `self`, or the first
  * binder of `forall` whose type is `Self` or the data type, read as that value. The fragment: integer literals, `+`,
  * `-`, `*`, `/`, `%`, comparisons, `&&`, `||`, `!`, `implies`, `if`, a field read of the value, the `size()` of a field that is
  * the built-in array, and a `match` on the
  * value or on a field whose patterns are variants with binder, wildcard or literal fields, binders, wildcards or
  * literals, with guards *(author's choice)*. A variant the prop does not speak of makes the cases of others false.
  */
object Invariants:

  /** A value the reading knows: an integer term, a `bool` formula, a data value of a variant, an array by its size,
    * or nothing.
    */
  enum Value:
    case Num(t: Term)
    case Bool(f: Formula)

    /** `of`: the values of its type's `of` clause, by name. */
    case Data(variant: String, fields: List[(String, Value)], of: List[(String, Value)] = Nil)
    case Sized(size: Term, name: Option[String] = None)

    /** A value of any other type that has a name: a binding, or a field of one. */
    case Named(name: String)
    case Unknown

  /** Declarations, each list with the scope its code is read in. */
  type Declared = List[(List[Tree], Map[String, SymbolId])]

  /** The props of each declaration that has any. */
  type PropsOf = Map[SymbolId, List[PropDecl]]

  /** The declarations a program builds on, each with the scope its code is read in: the prelude's, those of each package
    * it imports (`packages`) and its own `items`.
    */
  def declared(symbols: SymbolTable, packages: Map[String, List[Tree]], items: List[Tree]): Declared =
    ((Stdlib.prelude -> symbols.prelude) :: packages.toList.map((p, ts) => ts -> ofPackage(symbols, p))) :+
      (items -> symbols.scope)

  private def ofPackage(symbols: SymbolTable, name: String): Map[String, SymbolId] =
    symbols.prelude ++ symbols.modules.getOrElse(name, Map.empty)

  /** The props of each data type that has any. */
  def of(symbols: SymbolTable, declared: Declared): PropsOf =
    declared.flatMap((ts, scope) =>
      ts.collect {
        case d: Trees.DataDecl if d.props.nonEmpty =>
          scope.get(d.name).filter(symbols(_).kind == SymKind.Data).map(_ -> d.props)
      }.flatten
    ).toMap

  /** The props of each cap-generating function (`fn between(lo, hi) -> cap of N = prop …`) or
    * parameterized capability sugar (`cap Between(lo, hi) of N: prop …`, `spec/type_system.md` §6.3).
    */
  def generators(symbols: SymbolTable, declared: Declared): PropsOf =
    declared.flatMap((ts, scope) =>
      ts.flatMap {
        case f: Trees.FnDecl if Written.generates(f) =>
          scope.get(f.name).filter(symbols(_).kind == SymKind.Fn).map(_ -> PropDecls.ofFn(f))
        case c: Trees.CapDecl if c.valueParams.nonEmpty =>
          scope.get(c.name).filter(symbols(_).kind == SymKind.Cap).map(_ -> PropDecls.declaredIn(c.body))
        case _ => None
      }
    ).toMap

  /** A predicate: a top-level `fn` that gives a `bool` and performs nothing, so that two calls with equal arguments give
    * one answer. `scope` is the one its body is read in.
    */
  final case class Predicate(params: List[String], body: Option[Tree], scope: Map[String, SymbolId])

  /** The predicates a program may call or meet in a prop. That of a package has no body here. */
  def predicates(symbols: SymbolTable, declared: Declared): Map[SymbolId, Predicate] =
    declared.flatMap((ts, scope) =>
      for
        case f: Trees.FnDecl <- ts
        id <- scope.get(f.name).toList
        case Type.ArrowType(_, Type.PrimType("bool"), fx) <- List(symbols(id).info) if symbols.silent(fx)
      yield id -> Predicate(f.params.map(_.name), f.body, scope)
    ).toMap

  /** What a call of the `fn` that `scope` names `f` says of `args`, where it is a predicate: its body, where that is in
    * the fragment, else a variable of its own for each list of arguments. So an `if` on the call proves an invariant that
    * is the same call (`spec/properties.md` Rule P3.2.c). `within`: the predicates whose bodies are being read.
    */
  def applied(
      s: TyperState,
      scope: Map[String, SymbolId],
      f: String,
      args: List[Value],
      within: Set[SymbolId] = Set.empty
  )
      : Option[Formula] =
    for
      id <- scope.get(f)
      p <- s.predicates.get(id) if p.params.size == args.size
      says <- p.body.filterNot(_ => within(id) || within.size >= maxNested).flatMap(
        Reading(applied(s, p.scope, _, _, within + id), s.runs).formula(_, p.params.zip(args).toMap).toOption
      ).orElse(called(s.symbols, id, args))
    yield says

  /** The variable of a call of the predicate `id`. A conversion keeps an integer's term, so one passed where the parameter's
    * type is not written as an integer type leaves open which instance of a generic `fn` answers: outside.
    */
  private def called(symbols: SymbolTable, id: SymbolId, args: List[Value]): Option[Formula] =
    val owner = symbols.ownerPackage(id).orElse(Option.when(symbols(id).owner == SymbolId.Prelude)("prelude"))
    val names = args.zip(Members.paramTypes(symbols(id).info)).map {
      case (Value.Num(t), Type.PrimType(_)) => Some(Obligation.show(t, identity))
      case (Value.Bool(f), _)               => Some(Obligation.show(f))
      case (Value.Named(n), _)              => Some(n)
      case (Value.Sized(_, n), _)           => n
      case _                                => None
    }
    Option.when(names.forall(_.isDefined))(Formula.BoolVar(names.flatten.mkString(
      s"$predicate${owner.fold("")(_ + "::")}${symbols(id).name}(",
      ", ",
      ")"
    )))

  private val predicate = "call~"

  /** How deep [[applied]] reads a predicate's body within another's: predicates that call each other twice would
    * double the formula at each level.
    */
  private val maxNested = 4

  /** The variables of `f` that stand for calls of predicates ([[applied]]), with their type. */
  def calls(f: Formula): List[(String, VarType)] =
    Obligation.names(f).filter(_.startsWith(predicate)).toList.sorted.map(_ -> VarType.Bool)

  /** Call `t` on `owner`: where it builds a variant of a data type with props (`T.V(args)`, `T.V`), each prop of the
    * value is proved at the call from what the caller knows (`Ranges.siteKnows`), or the call is `E111`. For an
    * `assume prop` the call is `E111` only where the prover refutes the prop, so that the premises have a model, and
    * then proves its negation: no value of the site satisfies it. A call in a prop body is a site too: the prover
    * would take the invariant of the value it names as a premise.
    */
  def site(s: TyperState, owner: SymbolId, t: Trees.StaticCall)(using Context): TyperState =
    Option.when(s.symbols(owner).kind == SymKind.Data)(owner).fold(s) { data =>
      val unknown = t.args.toList.flatten.map(TypeParamRefinements.unknownLiteral(s, _))
      val args = s.types.methodSignature(t).map {
        case Type.ArrowType(_, r, _) => r
        case r                       => r
      }.collect {
        case Type.TypeRef(`data`, as)  => as
        case Type.Layer(`data`, as, _) => as
      }.getOrElse(Nil)
      each(s, Built(data, t.method, t.span)) { (si, p, v, _) =>
        def attempt(goal: Formula => Formula) =
          val fresh = Fresh()
          val of = fresh.known(arguments(si, data, args))
          Ranges.siteKnows(si, t) { vals =>
            val known = vals.zip(unknown).map((x, no) => if no then Value.Unknown else x)
            val fields = fieldValues(si.symbols, v.id, known, fresh)
            claimed(si, p, v, fields, of, fresh).map(f => (fresh.claim(goal(f)), fields))
          }
        val known = attempt(identity) match
          case Right((_: Result.Refuted, _, _)) if p.assumed => attempt(Formula.Not(_))
          case _ if p.assumed                                => Left("not excluded")
          case other                                         => other
        (known.map((r, ob, _) => (r, ob.hypotheses)), known.toOption.fold(Nil)(_._3))
      }
    }

  /** `Variant as ctor` in a `satisfies` block of `typeName`: a call of the capability's constructor, wherever it is
    * written and through a type parameter's table too, builds the variant from any arguments, so each prop must hold
    * of every value of its fields, or the mapping is `E111` *(author's choice: the site is the mapping)*.
    */
  def mapping(s: TyperState, typeName: String, m: Trees.ConstructorMapping): TyperState =
    s.symbols.dataNamed(typeName).fold(s) { data =>
      each(s, Built(data, m.variant, m.span)) { (si, p, v, fresh) =>
        val fields = fieldValues(si.symbols, v.id, Nil, fresh)
        val of = si.symbols.valueParamsOf(data).map { q =>
          si.symbols(q).name -> primitive(si.symbols(q).info).fold(Value.Unknown)(fresh.of)
        }
        val known = claimed(si, p, v, fields, of, fresh).map { f =>
          val ob = fresh.claim(if p.assumed then Formula.Not(f) else f)
          (if ob.vars.isEmpty then Ranges.closed(ob.goal) else si.goals.decide(ob, m.span, "E111")(), Nil)
        }
        (known, fields)
      }
    }

  /** `T satisfies C`, `C` a prelude capability with constructor requirements: the compiler's own code (a generated
    * `find`, `parse`, a conversion) builds values of `T` through them, at no site of the program. A requirement mapped
    * to a variant is checked at the mapping ([[mapping]]) for every value of its fields; one mapped otherwise
    * (`impossible as ctor`) leaves the values the compiler builds unchecked, so each invariant of `T` not written with
    * `assume` makes the satisfaction `E111` (Rule P3.2.a).
    */
  def satisfaction(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId): TyperState =
    val unchecked = d.mappings.collect {
      case m: Trees.ImpossibleMapping => m.capCtor
      case m: Trees.SelfMapping       => m.capCtor
    }
    val data = s.symbols.dataNamed(d.typeName).filter(_ => s.symbols(cap).owner == SymbolId.Prelude)
    val props = data.flatMap(s.invariants.get).getOrElse(Nil).filter(p => !p.assumed && ofValue(p, d.typeName))
    props.filter(_ => unchecked.nonEmpty).foldLeft(s) { (si, p) =>
      val message = s"prop ${d.typeName}.${p.name} is not shown of the values the compiler builds through " +
        s"${s.symbols(cap).name}'s ${unchecked.map(c => s"`$c`").mkString(", ")}"
      val hint = "map each constructor to a variant, which is then checked for every value of its fields, or " +
        s"write `assume prop ${p.name}`"
      Ranges.unproved(si, d.span, message, Some(hint), code = DiagCode.E111)
    }

  /** A value built at `span`: of the data type `data`, by its variant named `variant`. */
  final private case class Built(data: SymbolId, variant: String, span: Span)

  /** Each invariant of the type of the value `b` builds, checked there: `known` gives what the prover found of it, with
    * the premises it used, and the fields of the value.
    */
  private def each(s: TyperState, b: Built)(
      known: (TyperState, PropDecl, Denotation, Fresh) => (Either[String, (Result, List[Formula])], Fields)
  ): TyperState =
    val name = s.symbols(b.data).name
    s.symbols.variantsOf(b.data).find(_.name == b.variant).zip(s.invariants.get(b.data)).fold(s) { (v, props) =>
      props.filter(ofValue(_, name)).foldLeft(s) { (si, p) =>
        val (k, fields) = known(si, p, v, Fresh())
        val library = si.symbols(b.data).owner == SymbolId.Prelude
        reported(si, Checked(b.span, s"$name.${p.name}", p, fields, library), k)
      }
    }

  private type Fields = List[(String, Value)]

  /** Prop `p` of the value of variant `v` with `fields`, at the values `of` of its type's `of` clause. */
  private def claimed(s: TyperState, p: PropDecl, v: Denotation, fields: Fields, of: Fields, fresh: Fresh) =
    formula(s, p, v.owner, Value.Data(v.name, fields, of), Some(fresh))

  /** The values of the `of` clause of `data` at `args`, by name, with the variables they need: a number the type has
    * (`Low of (1, 9)`), or the variable of the parameter that stands there.
    */
  private def arguments(s: TyperState, data: SymbolId, args: List[Type])
      : (List[(String, VarType)], List[(String, Value)]) =
    val at = s.symbols.argumentsOf(data, args)
    val found = s.symbols.valueParamsOf(data).zip(args).map { (p, a) =>
      val known = primitive(s.unifier.zonk(s.symbols(p).info.substituted(at))).map(_ -> s.unifier.resolve(a))
      s.symbols(p).name -> known.collect {
        case (vt, Type.ValueArg(SymbolicTerm.BoundVar(q))) =>
          val name = Ranges.spelled(s, q)
          (List(name -> vt), valueOf(name, vt))
        case (_, Type.ValueArg(t)) => (Nil, Refinements.value(t, _ => Value.Unknown))
      }.getOrElse((Nil, Value.Unknown))
    }
    (found.flatMap(_._2._1), found.map((n, v) => n -> v._2))

  private def primitive(t: Type): Option[VarType] = t match
    case Type.PrimType(n) => VarType.named(n)
    case _                => None

  /** Fresh variables of a claim, named apart from the caller's: one for each further binder and each missing field. */
  final private class Fresh:
    private val vars = scala.collection.mutable.ListBuffer.empty[(String, VarType)]

    def of(vt: VarType): Value =
      val n = s"inv~${vars.size + 1}"
      vars += n -> vt
      valueOf(n, vt)

    /** `found`'s values, over its variables. */
    def known[A](found: (List[(String, VarType)], A)): A =
      vars ++= found._1
      found._2

    /** The obligation that `f` holds for every value of these variables. */
    def claim(f: Formula): Obligation = Obligation(vars.toList ++ calls(f), Nil, f)

  /** A site or mapping being checked: where, the prop's qualified name, the prop, the fields of the value, and whether
    * the data type is the prelude's or a package's, whose props a program cannot assume.
    */
  final private case class Checked(span: Span, name: String, prop: PropDecl, fields: Fields, library: Boolean)

  /** The fields of variant `v` given `args`: an argument where the field's declared type is an integer, `bool` or a
    * type parameter (a layer's recursive field holds a seed, not the field's value), a fresh value for a missing
    * integer or `bool` field, else unknown.
    */
  private def fieldValues(symbols: SymbolTable, v: SymbolId, args: List[Value], fresh: Fresh): Fields =
    symbols.fieldsOf(v).toList.zipWithIndex.map { (f, i) =>
      val prim = primitive(f.info)
      val param = f.info match
        case Type.TypeRef(id, Nil) => symbols(id).kind == SymKind.TypeParam
        case _                     => false
      val value = args.lift(i) match
        case Some(a) if prim.isDefined || param   => a
        case Some(a: (Value.Sized | Value.Named)) => a
        case None                                 => prim.fold(Value.Unknown)(fresh.of)
        case _                                    => Value.Unknown
      f.name -> value
    }

  /** The diagnostic of the prop `c` checks, from what the prover `known` of it, with the premises used. */
  private def reported(s: TyperState, c: Checked, known: Either[String, (Result, List[Formula])]): TyperState =
    if c.prop.assumed then
      known match
        case Right((Result.Proved(_), used)) => excluded(s, c, used)
        case _                               => s
    else
      known match
        case Right((Result.Proved(_), _))            => s
        case Right((Result.Refuted(vs, _, _), used)) =>
          val message = vs.keys.toList.sorted.find(_.startsWith(predicate)).fold(
            s"prop ${c.name} does not hold for this value: ${counterexample(vs, c.fields)}"
          ) { v =>
            val fn = v.takeWhile(_ != '(').stripPrefix(predicate).split("::").last
            notShown(c, s"nothing known here says what `$fn` gives for its fields")
          }
          failed(s, c, message, used)
        case Left(reason)                          => failed(s, c, notShown(c, reason), Nil)
        case Right((Result.Open(reason, _), used)) => failed(s, c, notShown(c, Ranges.openReason(s, reason)), used)

  /** An `assume prop` at a site where the prover shows that no value of the site satisfies it, from `used`: `E111`. */
  private def excluded(s: TyperState, c: Checked, used: List[Formula]): TyperState =
    val message = s"prop ${c.name} does not hold for this value: no value built here can satisfy it"
    Ranges.unproved(s, c.span, message, Option(Refinements.knownHere(used)).filter(_.nonEmpty), code = DiagCode.E111)

  private def notShown(c: Checked, why: String): String =
    s"the prover does not show that `${c.name}` holds for this value: $why"

  /** `E111` with `message` for an invariant refuted or not shown at a site, with a hint and the premises `used`. */
  private def failed(s: TyperState, c: Checked, message: String, used: List[Formula]): TyperState =
    val hint =
      if c.library then
        "build the value with what its library provides (the prelude's `parse`, `Grid.tabulate`, the conversions), or " +
          "state the invariant in an enclosing `if`"
      else
        s"${Refinements.knownHere(used)}state the condition in an enclosing `if` or `match` guard, refine the " +
          s"parameter the value comes from, or write `assume prop ${c.prop.name}` on the data type"
    Ranges.unproved(s, c.span, message, Some(hint), code = DiagCode.E111)

  /** The fields of the value in the prover's countermodel `values`, where they have one. */
  def counterexample(values: Map[String, BigInt], fields: Fields): String =
    val shown = fields.flatMap {
      case (f, Value.Num(t))  => Obligation.evalTerm(t, values).map(v => s"$f = $v")
      case (f, Value.Bool(b)) => Obligation.evalFormula(b, values).map(v => s"$f = $v")
      case _                  => None
    }
    if shown.isEmpty then "refuted" else shown.mkString("counterexample: ", ", ", "")

  /** Whether prop `p` of the data type `dataName` speaks of a value of it: its body names `self`, or a `forall` binds
    * one of type `Self` or `dataName`. Any other prop of a `data` body is an ordinary prop, proved or refuted alone,
    * and no site checks it *(author's choice)*.
    */
  def ofValue(p: PropDecl, dataName: String): Boolean = p.body match
    case Trees.ForallExpr(binders, _, _, _) => binders.exists(b => isSelf(b.typeAnn, dataName))
    case body                               => Trees.subtrees(body).exists {
        case Trees.Ident("self", _) => true
        case _                      => false
      }

  /** The invariants of the data value whose variable is `prefix`, of type `t`, as facts of a range goal (`spec/effects.md`
    * Rule E3.6.d, item 2): read where the goal names a field of it, `prefix` with `suffix` (`d.k` of a type of one
    * variant, `d/V.k` in a case of variant `V`, as `Guards` names them), over the variables of its fields of integer
    * types and `bool`; with those variables and their types. Each fact is the formula a site proved of the value; an
    * invariant outside the reading, or with a further binder, gives none *(author's choice)*.
    */
  def facts(
      s: TyperState,
      t: Type,
      prefix: String,
      suffix: String,
      accepted: Span => Boolean = _ => true
  ): (List[(String, VarType)], List[Formula]) =
    s.unifier.zonk(t) match
      case Type.TypeRef(data, _) if s.invariants.contains(data) =>
        value(s, t, prefix, suffix).fold((Nil, Nil)) { (vars, v) =>
          val name = s.symbols(data).name
          val props = s.invariants(data).filter(p => ofValue(p, name) && accepted(p.span))
          val says = props.flatMap(formula(s, _, data, v, None).toOption)
          (vars ++ says.flatMap(calls), says)
        }
      case _ => (Nil, Nil)

  /** The data value whose variable is `prefix`, of type `t`, of its one variant or the one `suffix` names ([[facts]]): a
    * variable for each field of an integer type or `bool` and for the size of each that is the built-in array, any other
    * field unknown, but one of a data type of one variant whose `==` is derived, `inner` levels deep; with those
    * variables and their types.
    */
  def value(
      s: TyperState,
      t: Type,
      prefix: String,
      suffix: String = ".",
      inner: Int = 0
  ): Option[(List[(String, VarType)], Value.Data)] =
    s.unifier.zonk(t) match
      case Type.TypeRef(data, args) =>
        val variants = s.symbols.variantsOf(data).toList
        val within = if variants.size == 1 then "" else suffix.takeWhile(_ != '.')
        variants.find(v => variants.size == 1 || within == s"/${v.name}").map { v =>
          val sigma = s.symbols.argumentsOf(data, args)
          val (named, of) = arguments(s, data, args)
          val typed = s.symbols.fieldsOf(v.id).toList.map { f =>
            val (of, name) = (s.unifier.zonk(f.info.substituted(sigma)), s"$prefix$within.${f.name}")
            def nested = Option.when(inner > 0 && DataEquality.variants(s, of).nonEmpty)(value(
              s,
              of,
              name,
              inner = inner - 1
            )).flatten
            f.name ->
              variable(s, of, name).map((n, vt, x) => (List(n -> vt), x)).orElse(nested).orElse(sides(s, of, name))
          }
          (
            named ++ typed.flatMap(_._2.toList.flatMap(_._1)),
            Value.Data(v.name, typed.map((f, x) => f -> x.fold(Value.Unknown)(_._2)), of)
          )
        }
      case _ => None

  /** The value named `name` of type `t`, an integer type, `bool` or the built-in array: its variable, that one's type
    * and the value.
    */
  def variable(s: TyperState, t: Type, name: String): Option[(String, VarType, Value)] = s.unifier.resolve(t) match
    case Type.PrimType(p)          => for vt <- VarType.named(p) yield (name, vt, valueOf(name, vt))
    case a if Ranges.isArray(s, a) =>
      val size = s"$name.${Ranges.sizeOf}"
      Some((size, VarType.U64, Value.Sized(Term.Var(size), Some(name))))
    case _ => None

  /** The fields of the variant that the constructor call `c` of the data type `data` builds: name, type and argument. */
  def fields(s: TyperState, data: Option[SymbolId], c: Trees.StaticCall): List[(String, Type, Tree)] =
    data.toList.flatMap(s.symbols.variantsOf).filter(_.name == c.method).flatMap(v => s.symbols.fieldsOf(v.id))
      .zip(c.args.toList.flatten).map((f, a) => (f.name, f.info, a))

  /** What a field reads of a value of type `t`, where that is a bound: its size or its sides, or nothing. A field of
    * data has those of its own type, and the array has more ([[variable]]).
    */
  def measures(s: TyperState, t: Type): List[String] =
    if Ranges.dataType(s, t).nonEmpty then Nil else Ranges.measuresOf(s, t)

  /** The value named `name` of the bound `t`, by [[measures]], as the goals of a read name them; it is of no variant. */
  private def sides(s: TyperState, t: Type, name: String): Option[(List[(String, VarType)], Value)] =
    Option(measures(s, t)).filter(_.nonEmpty).map { ms =>
      val vt = Ranges.sizeType(s, t).filter(_ => ms == List(Ranges.sizeOf)).getOrElse(VarType.U64)
      (
        ms.map(m => s"$name.$m" -> vt),
        Value.Data("", ms.map(m => m.stripSuffix("()") -> Value.Num(Term.Var(s"$name.$m"))))
      )
    }

  /** The variable `n` of type `vt` as a value. */
  private def valueOf(n: String, vt: VarType): Value =
    if vt == VarType.Bool then Value.Bool(Formula.BoolVar(n)) else Value.Num(Term.Var(n))

  /** Prop `p` of the data type `data`, read of the value `v`: with `fresh`, a further binder of an integer type or
    * `bool` is a fresh value (a site's goal holds for every one); without, such a binder is outside. `Left` with why it
    * is outside the fragment.
    */
  private def formula(
      s: TyperState,
      p: PropDecl,
      data: SymbolId,
      v: Value.Data,
      fresh: Option[Fresh]
  ): Either[String, Formula] =
    val dataName = s.symbols(data).name.stripPrefix("prelude.")
    val scope = s.symbols.ownerPackage(data).map(ofPackage(s.symbols, _))
      .getOrElse(s.symbols.scopeFor(s.symbols(data).owner == SymbolId.Prelude))
    val reading = Reading(applied(s, scope, _, _), s.runs)
    p.body match
      case Trees.ForallExpr(binders, suchThat, body, _) =>
        val (self, others) = binders.span(b => !isSelf(b.typeAnn, dataName)) match
          case (before, b :: after) => (Some(b.name), before ++ after)
          case (all, Nil)           => (None, all)
        for
          env <- Prover.all(others.map(b => binder(b, fresh).map(b.name -> _)))
          scope = v.of.toMap ++ env ++ self.map(_ -> v)
          f <- reading.formula(body, scope)
          cond <- suchThat.fold(Right(None))(c => reading.formula(c, scope).map(Some(_)))
        yield cond.fold(f)(Formula.Implies(_, f))
      case body => reading.formula(body, v.of.toMap + ("self" -> v))

  /** Prop body `t` as a formula of the values `env` names. */
  def read(symbols: SymbolTable, t: Tree, env: Map[String, Value]): Either[String, Formula] =
    Reading((_, _) => None, (_, _, name) => symbols.onlyPrelude(name)).formula(t, env)

  private def isSelf(t: Tree, dataName: String): Boolean = t match
    case _: Trees.SelfType         => true
    case Trees.TypeRef(n, None, _) => n == dataName
    case _                         => false

  private def binder(b: Trees.FnParam, fresh: Option[Fresh]): Either[String, Value] =
    val vt = b.typeAnn match
      case Trees.PrimitiveType(n, _) => VarType.named(n)
      case _                         => None
    vt.zip(fresh).map((t, f) => f.of(t)).toRight(s"the binder `${b.name}` is outside the fragment")

  /** `t`'s connectives (`!`, `&&`, `||`, `implies`) and `bool` literals as a formula's, every other form as `leaf`
    * reads it.
    */
  private def logical(t: Tree)(leaf: Tree => Either[String, Formula]): Either[String, Formula] = Trees.bare(t) match
    case Trees.BoolLit(b, _)                          => Right(Formula.Lit(b))
    case Trees.UnaryOp(Trees.UnaryOperator.Not, a, _) => logical(a)(leaf).map(Formula.Not(_))
    case Conditions.Connective(a, b, f)               => logical(a)(leaf).flatMap(x => logical(b)(leaf).map(f(x, _)))
    case other                                        => leaf(other)

  /** The reading of a prop body. A `match` none of whose cases is taken, which totality excludes (`E091`), is false;
    * a fact is the very formula a site proved, so it is never stronger than what was proved. `predicate` reads a call of
    * a `fn` by its name and arguments ([[applied]]), `runs` whether a member call is that of a prelude capability by a
    * name ([[TyperState.runs]]): a program's own `size` or `toI8` says nothing here.
    */
  final private class Reading(
      predicate: (String, List[Value]) => Option[Formula],
      runs: (Tree, String, String) => Boolean
  ):
    private type Env = Map[String, Value]

    def formula(t: Tree, env: Env): Either[String, Formula] = logical(t)(other(_, env))

    /** `t`, not a connective nor a `bool` literal, as a formula. */
    private def other(t: Tree, env: Env): Either[String, Formula] = t match
      case Trees.Block(List(e), _)  => formula(e, env)
      case Trees.IfExpr(c, a, b, _) =>
        formula(c, env).flatMap(x => both(formula(a, env), formula(b, env))((y, z) => Formula.choice(x, y, z)))
      case Trees.MatchExpr(sc, cases, _) => value(sc, env).flatMap(matched(_, cases, env))
      case Trees.BinOp(op, a, b, _) if Conditions.comparison.contains(op) =>
        both(value(a, env), value(b, env))((_, _)).flatMap {
          case (Value.Num(x), Value.Num(y)) => Right(Formula.Cmp(Conditions.comparison(op), x, y))
          case (Value.Bool(x), Value.Bool(y)) if Set(Trees.BinOperator.Eq, Trees.BinOperator.Neq)(op) =>
            val same = Formula.Iff(x, y)
            Right(if op == Trees.BinOperator.Eq then same else Formula.Not(same))
          case _ => Left(outside(t))
        }
      case _: Trees.Ident | _: Trees.MethodCall | _: Trees.StaticCall | _: Trees.Apply =>
        value(t, env).flatMap {
          case Value.Bool(f) => Right(f)
          case _             => Left(outside(t))
        }
      case other => Left(outside(other))

    private def term(t: Tree, env: Env): Either[String, Term] = value(t, env).flatMap {
      case Value.Num(x) => Right(x)
      case _            => Left(outside(t))
    }

    def value(t: Tree, env: Env): Either[String, Value] =
      Trees.bare(t) match
        case IntLiteral(v)                                                => Right(Value.Num(Term.Const(v)))
        case Trees.BoolLit(b, _)                                          => Right(Value.Bool(Formula.Lit(b)))
        case Trees.Ident(n, _)                                            => known(env.get(n), t)
        case Trees.StaticCall("Self", f, args @ (None | Some(Nil)), span) =>
          value(Trees.MethodCall(Trees.Ident("Self", span), Trees.Selection(f, args), span), env)
        case m @ Trees.MethodCall(recv, f, None | Some(Nil), _) =>
          value(recv, env).flatMap {
            case Value.Data(_, fields, of)                               => known((of ++ fields).toMap.get(f), t)
            case Value.Sized(n, _) if f == "size" && runs(m, "Sized", f) => Right(Value.Num(n))

            /** A conversion of `ToInteger` keeps the value. */
            case Value.Num(n) if VarType.target(f).isDefined && runs(m, "ToInteger", f) => Right(Value.Num(n))
            case _                                                                      => Left(outside(t))
          }
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) =>
          term(a, env).map(x => Value.Num(Term.Sub(Term.Const(0), x)))
        case Trees.BinOp(op, a, b, _) if Conditions.arithmetic.contains(op) =>
          both(term(a, env), term(b, env))(Conditions.arithmetic(op)).map(Value.Num(_))
        case a @ Trees.Apply(Trees.Ident(f, _), args, _) if !env.contains(f) =>
          val vals = args.map(value(_, env).getOrElse(Value.Unknown))
          predicate(f, vals).map(Value.Bool(_)).toRight(outside(a))
        case m: Trees.MemberCall => Left(outside(m))
        case _                   => formula(t, env).map(Value.Bool(_))

    private def known(v: Option[Value], t: Tree): Either[String, Value] = v match
      case Some(Value.Unknown) | None => Left(outside(t))
      case Some(x)                    => Right(x)

    /** The cases of a `match` on `sc` as a chain: the first whose pattern and guard hold gives the value. */
    private def matched(sc: Value, cases: List[Trees.MatchCase], env: Env): Either[String, Formula] =
      cases.foldRight[Either[String, Formula]](Right(Formula.Lit(false))) { (c, rest) =>
        rest.flatMap { r =>
          pattern(sc, c.pattern).flatMap {
            case None                  => Right(r)
            case Some((cond, binders)) =>
              val inner = env ++ binders
              for
                g <- c.guard.fold(Right(Formula.Lit(true)))(formula(_, inner))
                b <- formula(c.body, inner)
              yield Formula.choice(Formula.And(cond, g), b, r)
          }
        }
      }

    /** When `p` matches `v`, and the values it binds; `None` where it never does. */
    private def pattern(v: Value, p: Tree): Either[String, Option[(Formula, Env)]] = (p, v) match
      case (_: Trees.WildcardPat, _)                          => Right(Some(Formula.Lit(true) -> Map.empty))
      case (Trees.BinderPat(n, _), _)                         => Right(Some(Formula.Lit(true) -> Map(n -> v)))
      case (Trees.LiteralPat(IntLiteral(k), _), Value.Num(x)) =>
        Right(Some(Formula.Cmp(CmpOp.Eq, x, Term.Const(k)) -> Map.empty))
      case (Trees.LiteralPat(Trees.BoolLit(b, _), _), Value.Bool(f)) =>
        Right(Some((if b then f else Formula.Not(f)) -> Map.empty))
      case (Trees.DataVariantPat(_, name, fs, _), Value.Data(variant, fields, _)) =>
        val subs = fs.getOrElse(Nil)
        if name != variant then Right(None)
        else if subs.size != fields.size then Left(outside(p))
        else
          Prover.all(subs.zip(fields).map((sub, f) => pattern(f._2, sub))).map { ms =>
            Option.when(ms.forall(_.isDefined))(ms.flatten.foldLeft[(Formula, Env)](Formula.Lit(true) -> Map.empty) {
              case ((c, e), (c2, e2)) => (Formula.And(c, c2), e ++ e2)
            })
          }
      case _ => Left(outside(p))

    private def both[A, B, C](a: Either[String, A], b: => Either[String, B])(f: (A, B) => C): Either[String, C] =
      a.flatMap(x => b.map(f(x, _)))

    private def outside(t: Tree): String = t match
      case Trees.Ident(n, _)   => s"`$n` is outside the fragment"
      case m: Trees.MemberCall => s"`.${m.method}` is outside the fragment"
      case _: Trees.Apply      => "a call is outside the fragment"
      case _                   => s"${t.getClass.getSimpleName} is outside the fragment"
