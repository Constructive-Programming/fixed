package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.prover.{CmpOp, Formula, Obligation, Products, Props, Prover, Result, Term, VarType}
import fixed.typer.RangeGoal.{maxBranches, maxBranchings, reading, zeroC}
import fixed.typer.Ranges.*
import fixed.util.Span

/** One range goal under construction: its variables (a binding by its symbol, any other integer
  * expression as a fresh variable of its type) and premises. `accepted` keeps only the props a
  * facts-lane decision may rely on (`spec/properties.md` Rule P7.8); the typer's own range goals
  * accept every prop it recorded. `arrays`: every array is the built-in one ([[read]]), so sizes are known.
  * `branches`: an `if` or a `match` has its branches' values ([[branched]]), as in the result of a `fn` and in a read;
  * an arithmetic goal knows such an operand by its type's range. `receiver`: that of the
  * member call whose refinement is the goal, each of whose `at` that ran before had its position in range ([[ran]]).
  * `inducing`: the goal is a step of the induction over a `fold` ([[Folds.kept]]), so one inside it is shown with it.
  */
final private[typer] class RangeGoal(
    s: TyperState,
    val ctx: Context,
    assumed: Option[(Int, VarType)],
    site: Span,
    accepted: Span => Boolean = _ => true,
    arrays: Boolean = false,
    branches: Boolean = false,
    receiver: Option[Tree] = None,
    inducing: Option[Folds.Shown] = None
):
  val vars = scala.collection.mutable.LinkedHashMap.empty[String, VarType]
  val hyps = scala.collection.mutable.ListBuffer.empty[Formula]
  private val opaque = Iterator.from(1)
  private val instances = Iterator.from(1)

  /** The binders of the patterns of the branches read ([[branches]]), as [[Context.paths]] has those around the goal. */
  private val entered = scala.collection.mutable.Map.empty[SymbolId, (SymbolId, String)]

  /** A binding's variable. Inside the premise of an element ([[element]]), the bindings of the
    * code that produced it are that element's own: renamed apart, once per premise. A `let` that names another binding
    * or a field of one, `let u = v`, is that value, so what is known of `v` is known of `u`; an integer's has its
    * equality ([[premise]]).
    */
  private val naming = scala.collection.mutable.Stack[SymbolId => String](spelled(s, _))
  def name(id: SymbolId): String =
    ctx.paths.get(id).orElse(entered.get(id)).fold(alias(id).getOrElse(naming.top(id))) { (d, suffix) =>
      val root = name(d)
      if typed(s.symbols(d).info).isEmpty then premise(d)
      invariants(root, s.symbols(d).info, suffix)
      root + suffix
    }

  /** The initialiser of the `let` that binds `id`, not an integer or a `bool`, and its scope. */
  private def letOf(id: SymbolId): Option[(Tree, Map[String, SymbolId])] =
    s.lets.get(id).filter(_ => typed(s.symbols(id).info).isEmpty)

  private def alias(id: SymbolId): Option[String] =
    letOf(id).flatMap(path(_, _))

  private val invariantsOf = scala.collection.mutable.Set.empty[String]

  /** The invariants of the data value `root` of type `t`, whose field `suffix` names, as premises (Rule E3.6.d, item 2;
    * [[Invariants.facts]]): once for each value and variant.
    */
  private def invariants(root: String, t: Type, suffix: String): Unit =
    if suffix.nonEmpty && invariantsOf.add(root + suffix.takeWhile(_ != '.')) then
      val (vs, fs) = Invariants.facts(s, t, root, suffix, accepted)
      vars ++= vs
      hyps ++= fs

  def inRange(v: Term, vt: VarType): Formula =
    Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(vt.lo)), Formula.Cmp(CmpOp.Le, v, Term.Const(vt.hi)))

  /** The type of the prover a Fixed type has: a primitive one, or the assumed literal variable. */
  private def typed(t: Type): Option[VarType] = s.unifier.resolve(t) match
    case Type.PrimType(p)                               => VarType.named(p)
    case Type.TypeVar(id) if assumed.exists(_._1 == id) => assumed.map(_._2)
    case _                                              => None

  private def intType(t: Tree): Option[VarType] = s.types.get(t).flatMap(typed).filter(_ != VarType.Bool)

  /** Binding `id`'s variable, if it is an integer. */
  private def variable(id: SymbolId): Option[Term] =
    typed(s.symbols(id).info).filter(_ != VarType.Bool).map { vt =>
      vars(name(id)) = vt
      premise(id)
      Term.Var(name(id))
    }

  /** The sizes and sides whose equality with what binds them is a premise ([[size]]). */
  private val measuredOnce = scala.collection.mutable.Set.empty[String]

  private val premised = scala.collection.mutable.Set.empty[(SymbolId, String)]

  /** The refinements of parameter `id`, true of its value in its `fn` (Rule E3.6.d, item 3) or in its lambda, and the
    * term of the initialiser of a `let` binding `id`, which it equals wherever it is in scope (Rule E3.6.e.4), as
    * premises; of a data value bound to a call, the refinements of the result.
    */
  private def premise(id: SymbolId): Unit =
    if premised.add(id -> name(id)) then
      (Elements.declared(s, id)(using ctx) ++ returnedTo(id)).foreach(stated(_, bound(id), Some(named(id))))
      s.lets.get(id).flatMap((init, scope) => term(init, scope)).foreach(v =>
        hyps += Formula.Cmp(CmpOp.Eq, Term.Var(name(id)), v)
      )
      UnfoldBounds.assumeSeed(this, id)
      if arrays && (ctx.steady.contains(id) || s.lets.get(id).exists((init, _) => s.steady.contains(init.span))) then
        val (x, scope) = named(id)
        Folds.fieldParts(s, s.symbols(id).info).foreach((m, vt) => size(x, m, scope, vt))

  /** What the call that initialises binding `id`, not an integer, states of its result: an integer's is stated with its
    * term ([[called]]).
    */
  private def returnedTo(id: SymbolId): Option[Met] =
    letOf(id).flatMap {
      case (a @ (_: Trees.Apply | _: Trees.MemberCall), scope) => result(a, scope)
      case _                                                   => None
    }

  private def result(a: Tree, scope: Map[String, SymbolId]): Option[Met] =
    MemberFacts.promised(s, a)(using ctx.copy(local = scope))

  /** What `m` claims of the value `self`: its refinements, their arguments those of the call, or the parameters. A name
    * with no type is a parameter of the body that satisfies a member ([[MemberFacts.implementing]]). `at`: the code of
    * the value and its scope, for a refinement of a value known by a bound ([[Refinements.sized]]).
    */
  def claim(
      m: Met,
      self: Invariants.Value,
      at: Option[(Tree, Map[String, SymbolId])] = None
  ): Either[String, List[Formula]] =
    def argument(p: SymbolId) =
      val (a, scope) = m.args.find(_._1 == p).fold(named(p))((_, a, scope) => (a, scope))
      (Refinements.measuredAs(s, m, p), a) match
        case (ms @ _ :: _, _)                              => measuring(a, scope, ms, s.symbols(p).info, indexType(m))
        case (_, Trees.Ident(n, _)) if s.typeOf(a).isEmpty => scope.get(n).fold(Invariants.Value.Unknown)(bound)
        case _                                             => operand(a, scope)
    Prover.all(m.refinements.map { r =>
      val measured = Refinements.sized(s, r).zip(at).map { case (t, (a, scope)) =>
        measuring(a, scope, Ranges.measuresOf(s, t), t, indexType(m))
      }
      Refinements.claim(s.symbols, r, measured.getOrElse(self), argument, accepted)
    })

  /** `a` by its size or its sides, `measures`: a size is of the type that `t` says, or of `index`. */
  private def measuring(
      a: Tree,
      scope: Map[String, SymbolId],
      measures: List[String],
      t: Type,
      index: VarType
  ): Invariants.Value =
    def part(m: String, vt: VarType) = size(a, m, scope, vt).getOrElse(fresh(vt))
    measures match
      case List(`sizeOf`) => Invariants.Value.Sized(part(sizeOf, sizeType(s, t).getOrElse(index)))
      case both           => Invariants.Value.Data("", both.map(m => m -> Invariants.Value.Num(part(m, VarType.U64))))

  private def named(id: SymbolId): (Tree, Map[String, SymbolId]) =
    val n = s.symbols(id).name
    Trees.Ident(n, Span.NoSpan) -> Map(n -> id)

  /** The type of the size of the receiver of the member call that met `m`: that of the refined index. */
  private def indexType(m: Met): VarType =
    m.args.find((p, _, _) => s.symbols.refinementsOf(p).nonEmpty).flatMap((_, i, _) => intType(i)).getOrElse(
      VarType.U64
    )

  private def stated(m: Met, self: => Invariants.Value, at: Option[(Tree, Map[String, SymbolId])] = None): Unit =
    m.refinements.foreach(r => claim(m.copy(refinements = List(r)), self, at).foreach(hyps ++= _))

  /** Binding `id` as a value: an integer, a `bool`, an array by its size or a data value by its fields. */
  private def bound(id: SymbolId): Invariants.Value =
    premise(id)
    held(name(id), s.symbols(id).info)

  /** The value named `name` of type `t`, with the invariants of a data value as premises. */
  private def held(name: String, t: Type): Invariants.Value =
    Invariants.variable(s, t, name).map { (n, vt, v) =>
      vars(n) = vt
      v
    }.orElse(Invariants.value(s, t, name).map { (vs, v) =>
      vars ++= vs
      invariants(name, t, ".")
      v
    }).orElse(sizeType(s, t).map { vt =>
      val size = s"$name.$sizeOf"
      vars.getOrElseUpdate(size, vt)
      Invariants.Value.Sized(Term.Var(size))
    }).getOrElse(Invariants.Value.Unknown)

  private def dataValue(t: Tree): Option[Type] = s.typeOf(t).filter(Invariants.value(s, _, "").isDefined)

  /** `t` as a refinement reads it: a data value by its fields, any other as [[value]]. */
  def operand(t: Tree, scope: Map[String, SymbolId]): Invariants.Value =
    val data = dataValue(t)
    (t, data) match
      case (c: Trees.StaticCall, Some(ty)) if DataEquality.builds(s, ty, c.method) =>
        def read(of: Type, a: Tree) = Invariants.measures(s, of) match
          case Nil => operand(a, scope)
          case ms  => measuring(a, scope, ms, of, VarType.U64)
        Invariants.Value.Data(
          c.method,
          Invariants.fields(s, dataOf(s, c, scope), c).map((f, of, a) => f -> read(of, a))
        )
      case (_, Some(ty)) =>
        val name = path(t, scope).getOrElse(s"#${opaque.next()}")
        val v = held(name, ty)
        t match
          case _: Trees.Apply | _: Trees.MemberCall =>
            result(t, scope).foreach(stated(_, v))
            if arrays && s.steady.contains(t.span) then
              for (m, vt) <- Folds.fieldParts(s, ty); z <- size(t, m, scope, vt) do
                hyps += Formula.Cmp(CmpOp.Eq, Term.Var(s"$name.$m"), z)
          case _ => ()
        v
      case _ => value(t, scope)

  /** The value `t` of the data type `ty`, if it is of `variant`: that of a constructor or a value with a name, with the
    * fields of its fields whose `==` is derived.
    */
  private def whole(t: Tree, ty: Type, variant: Denotation, scope: Map[String, SymbolId]): Option[Invariants.Value] =
    def field(a: Tree) = s.typeOf(a).fold(Invariants.Value.Unknown)(of =>
      DataEquality.variants(s, of) match
        case List(only) => whole(a, of, only, scope).getOrElse(Invariants.Value.Unknown)
        case _          => value(a, scope)
    )
    Trees.bare(t) match
      case c: Trees.StaticCall if DataEquality.builds(s, ty, c.method) =>
        val fields = s.symbols.fieldsOf(variant.id).map(_.name).toList.zip(c.args.toList.flatten.map(field))
        Option.when(c.method == variant.name)(Invariants.Value.Data(c.method, fields))
      case _ =>
        path(t, scope).flatMap(Invariants.value(s, ty, _, s"/${variant.name}.", inner = 3)).map { (vs, v) =>
          vars ++= vs
          v
        }

  private def fresh(vt: VarType): Term = Term.Var(freshName(vt))

  private def freshName(vt: VarType): String =
    val name = s"#${opaque.next()}"
    vars(name) = vt
    name

  private def binding(n: String, scope: Map[String, SymbolId]): Option[(String, VarType)] =
    scope.get(n).orElse(ctx.global.get(n)).filter { id =>
      val k = s.symbols(id).kind
      k == SymKind.ValueParam || k == SymKind.Local
    }.flatMap(id =>
      typed(s.symbols(id).info).map { vt =>
        premise(id)
        name(id) -> vt
      }
    )

  /** `t` as an integer term. Where `sure` that `t` was evaluated, its operations' results are in
    * their types' ranges, or the program would have aborted.
    */
  def term(t: Tree, scope: Map[String, SymbolId], sure: Boolean = true): Option[Term] =
    import Trees.BinOperator.*
    def ranged(v: Term) =
      if sure then intType(t).foreach(vt => hyps += inRange(v, vt))
      v
    t match
      case Trees.IntLit(v, _) => Some(Term.Const(v))
      case Trees.Ident(n, _)  =>
        binding(n, scope).filter(_._2 != VarType.Bool).map { (name, vt) =>
          vars(name) = vt
          Term.Var(name)
        }.orElse(intType(t).map(fresh))
      case Trees.BinOp(op @ (Add | Sub | Mul), a, b, _) =>
        term(a, scope, sure).zip(term(b, scope, sure)).map { (x, y) =>
          ranged(if op == Add then Term.Add(x, y) else if op == Sub then Term.Sub(x, y) else Term.Mul(x, y))
        }
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => term(a, scope, sure).map(x => ranged(Term.Sub(zeroC, x)))
      case Trees.Ascribed(a, _, _)                      => term(a, scope, sure)
      case Trees.BinOp(Div, a, Props.IntLiteral(k), _) if k > 0 =>
        intType(t).map { vt =>
          val q = fresh(vt)
          val kq = Term.Mul(Term.Const(k), q)
          term(a, scope, sure).foreach { x =>
            val (low, high) = (Term.Sub(kq, Term.Const(k - 1)), Term.Add(kq, Term.Const(k - 1)))
            val (le, ge) = (Formula.Cmp(CmpOp.Le, _, _), Formula.Cmp(CmpOp.Ge, _, _))
            hyps += Formula.Implies(ge(x, zeroC), Formula.And(le(kq, x), le(x, high)))
            hyps += Formula.Implies(Formula.Cmp(CmpOp.Lt, x, zeroC), Formula.And(ge(kq, x), ge(x, low)))
          }
          q
        }
      case Trees.BinOp(op @ (Div | Mod), a, b, _) if sure && !isLiteral(b) =>
        intType(t).zip(term(a, scope)).zip(term(b, scope)).map { case ((vt, x), y) =>
          val (q, r) = divided(x, y, vt)
          if op == Div then q else r
        }

      /** `x % y` with a literal `y` is nearer zero than `y` (truncating), a nonzero one even where it did not run. */
      case Trees.BinOp(Mod, a, b, _) if sure || nonzeroLiteral(b) =>
        intType(t).map { vt =>
          val r = fresh(vt)
          term(b, scope, sure).foreach { y =>
            val (lt, gt) = (Formula.Cmp(CmpOp.Lt, _, _), Formula.Cmp(CmpOp.Gt, _, _))
            val neg = Term.Sub(zeroC, y)
            hyps += Formula.Implies(gt(y, zeroC), Formula.And(lt(r, y), gt(r, neg)))
            hyps += Formula.Implies(lt(y, zeroC), Formula.And(gt(r, y), lt(r, neg)))
            hyps += Formula.Cmp(CmpOp.Neq, y, zeroC)
          }
          term(a, scope, sure).foreach(x =>
            hyps += Formula.Implies(Formula.Cmp(CmpOp.Ge, x, zeroC), Formula.Cmp(CmpOp.Ge, r, zeroC))
          )
          r
        }
      case _: Trees.IfExpr | _: Trees.MatchExpr | _: Trees.Block if sure && branches => branched(t, scope)
      case m @ Trees.MethodCall(a, op @ ("wrappingAdd" | "wrappingSub" | "wrappingMul"), Some(List(b)), _)
          if sure && branches && member(m, "Numeric", op) =>
        intType(m).map { vt =>
          val v = fresh(vt)
          term(a, scope).zip(term(b, scope)).foreach { (x, y) =>
            val exact = op match
              case "wrappingAdd" => Term.Add(x, y)
              case "wrappingSub" => Term.Sub(x, y)
              case _             => Term.Mul(x, y)
            hyps += Formula.Implies(inRange(exact, vt), Formula.Cmp(CmpOp.Eq, v, exact))
          }
          v
        }
      case m @ Trees.MethodCall(a, op, None | Some(Nil), _) if member(m, "ToInteger", op) =>
        term(a, scope, sure).map(ranged).orElse(intType(m).map(fresh))
      case m: Trees.MethodCall if BitRanges.handles(s, m) =>
        BitRanges.term(s, m, scope, sure, intType, term, fresh, f => { hyps += f })
          .orElse(intType(m).map(rangeOnly(m, scope, _)))
      case m @ Trees.MethodCall(u, op @ ("truncateToI64" | "truncateToU64" | "truncateToU8"), None | Some(Nil), _)
          if sure && arrays && member(m, "Float", op) =>
        intType(m).map(truncated(u, scope, _))
      case m @ Trees.MethodCall(a, _, None | Some(Nil), _)
          if measured(m).isDefined && (sure || path(a, scope).isDefined) =>
        intType(m).flatMap(vt =>
          measured(m).flatMap(size(a, _, scope, vt)).orElse(Some(rangeOnly(m, scope, vt)))
        )
      case Trees.MethodCall(Trees.Ident(p, _), m @ ("max" | "min"), None, _)
          if scope.get(p).orElse(ctx.global.get(p)).isEmpty =>
        bounded(p).map(vt => Term.Const(if m == "max" then vt.hi else vt.lo))
      case _: Trees.Apply | _: Trees.MemberCall if sure => called(t, scope)
      case _                                            => intType(t).map(rangeOnly(t, scope, _))

  /** The bounds that the conditions known at this site state of the float `u` in `scope`, a binding or a field read
    * ([[FloatBound]]). An element's own bindings, which are renamed, have none.
    */
  private def floatBounds(u: Tree, scope: Map[String, SymbolId]): List[FloatBound] =
    path(u, scope).filter(_ => naming.size == 1).toList.flatMap(p =>
      for
        (c, at) <- ctx.facts
        (x, b) <- conjuncts(c).flatMap(FloatBound.in(s, _, at)) if path(x, at).contains(p)
      yield b
    )

  /** Whether the float `u` truncated is in the range of `vt`, by the conditions known here (Rule E3.6.e.7). */
  def truncates(u: Tree, vt: VarType): Boolean =
    val (above, below) = floatBounds(u, ctx.local).filter(_.within(vt)).partition(_.upper)
    above.nonEmpty && below.nonEmpty

  /** The floats whose bounds are being read: an integer that one is compared with may be its own truncation. */
  private val truncating = scala.collection.mutable.Set.empty[String]

  /** The float `u` truncated to a `vt`, one variable wherever it is written. It is at least each integer `u` is known to
    * be at least; where `u` is not negative, it is below each that `u` is below, since it is not above `u`.
    */
  def truncated(u: Tree, scope: Map[String, SymbolId], vt: VarType): Term =
    path(u, scope).filter(_ => FloatBound.isFloat(s, u)).fold(fresh(vt)) { p =>
      val name = s"$p.truncated(${vt.spelling})"
      vars(name) = vt
      if truncating.add(name) then
        val known = floatBounds(u, scope)
        for
          b <- known if !b.upper || known.exists(_.positive)
          e <- b.integer.flatMap(term(_, _))
        do
          hyps += Formula.Cmp(if !b.upper then CmpOp.Ge else if b.strict then CmpOp.Lt else CmpOp.Le, Term.Var(name), e)
        val _ = truncating.remove(name)
      Term.Var(name)
    }

  /** Counts the `if`s and `match`es read, at most [[maxBranchings]]. */
  private val branchings = Iterator.from(1)

  /** `t`, an `if`, a `match` or a block of them that ran: a value that is, for the branch taken, the branch's, where
    * the branch's conditions held (Rule E3.6.e.4). A branch of type `!` was not taken. The bindings in scope at `t` are
    * read first, so that their premises hold in every branch and are stated once.
    */
  private def branched(t: Tree, scope: Map[String, SymbolId]): Option[Term] = intType(t).flatMap(vt =>
    branches(t, vt)(term(_, _))(binding(_, scope)).orElse(Some(rangeOnly(t, scope, vt)))
  )

  /** [[branched]] for what `read` gives of each branch, a value of type `vt`, after `before` read each name in `t`. One
    * that is the same in every branch is the value.
    */
  private def branches(t: Tree, vt: VarType)(
      read: (Tree, Map[String, SymbolId]) => Option[Term]
  )(before: String => Any): Option[Term] =
    val found = s.contextOf(t).map(_.facts.size).flatMap(leaves(s, t, _))
    found.toList.flatten.flatMap((end, _, _) => s.contextOf(end)).foreach(entered ++= _.paths)
    found match
      case Some(List((end, facts, local))) =>
        facts.foreach(known)
        read(end, local)
      case Some(ends) if ends.nonEmpty && ends.size <= maxBranches && branchings.next() <= maxBranchings =>
        Trees.subtrees(t).collect { case Trees.Ident(n, _) => n }.distinct.foreach(before)
        val v = fresh(vt)
        val (values, cases) = ends.map { (end, facts, local) =>
          val value = scala.collection.mutable.ListBuffer.empty[Term]
          val held = within {
            facts.foreach(known)
            value ++= read(end, local)
            value.foreach(x => hyps += Formula.Cmp(CmpOp.Eq, v, x))
          }
          value.toList -> held
        }.unzip
        values.distinct match
          case List(List(one)) => Some(one)
          case _               =>
            hyps += cases.reduce(Formula.Or(_, _))
            Some(v)
      case _ => None

  /** The premises `read` adds, as one formula in place of them: true only where the code read ran. What was stated
    * once for a goal is stated again outside.
    */
  private def within(read: => Unit): Formula =
    val (before, once, checked, divided) = (hyps.size, premised.toSet, invariantsOf.toSet, divisions.keySet.toSet)
    val sizes = measuredOnce.toSet
    read
    val added = hyps.drop(before).toList.distinct
    hyps.takeInPlace(before)
    premised.filterInPlace(once)
    invariantsOf.filterInPlace(checked)
    measuredOnce.filterInPlace(sizes)
    divisions.filterInPlace((d, _) => divided(d))
    added.reduceOption(Formula.And(_, _)).getOrElse(Formula.Lit(true))

  /** The quotient and the remainder of each division read, by its operands: `i / n` and `i % n` are of one division. */
  private val divisions = scala.collection.mutable.Map.empty[(Term, Term), (Term, Term)]

  /** The quotient `q` and the remainder `r` of `x / y` or `x % y` on type `vt` that ran, so `y != 0` and the quotient
    * fits (else it aborted): `x == q * y + r`, `r` nearer zero than `y` and of `x`'s sign (truncating).
    */
  private def divided(x: Term, y: Term, vt: VarType): (Term, Term) =
    divisions.getOrElseUpdate(
      (x, y), {
        val (q, r) = (fresh(vt), fresh(vt))
        hyps += Formula.Cmp(CmpOp.Neq, y, zeroC)
        hyps ++= Products.division(x, y, Products.unsigned(Obligation(vars.toList, Nil, Formula.Lit(true))))(q, r)
        (q, r)
      }
    )

  /** What `m` reads of its receiver, `Sized.size` or a side of a `Grid`, by name. */
  private def measured(m: Trees.MethodCall): Option[String] = Ranges.measured(s, m)

  private def member(m: Trees.MethodCall, cap: String, name: String): Boolean =
    s.memberOf(m).contains(cap -> name)

  /** The calls taken for members of the built-in array or of the prelude's `Raster`, where `arrays`. */
  private val relied = scala.collection.mutable.ListBuffer.empty[Tree]
  private val ownRead = scala.collection.mutable.Set.empty[OwnSizes.Key]

  /** Those of them for which no law of a capability speaks (`spec/stdlib.md` Rule S4.16.c): each `tabulate` whose count
    * is taken to be below 2^63.
    */
  private val lawless = scala.collection.mutable.ListBuffer.empty[Tree]

  def onCalls: List[Tree] = lawless.toList.filterNot(c => receivers.exists(_._1 eq c))

  /** Every call relied on. */
  def reliedOn: List[Tree] = relied.toList

  /** The size, the side ([[measuresOf]]) or the field `m` of `t`: of a binding or a field read on one, one variable
    * wherever it is written, since a value never changes, of type `vt`; where `arrays`, that of what binds it, of
    * `tabulate(n, f)` and `tabulate(w, h, f)` the argument, of `a.set(i, v)` that of `a`, and of a call the one its
    * callee's table states.
    */
  private def size(t: Tree, m: String, scope: Map[String, SymbolId], vt: VarType): Option[Term] = t match
    case c @ Trees.StaticCall(_, "tabulate", Some(args), _) if arrays && s.types.isTabulate(c) =>
      relied += c
      (if args.size == 2 then List(sizeOf) else sides).zip(args).toMap.get(m).flatMap(term(_, scope))
    case c @ Trees.MethodCall(a, _, Some(_), _)
        if arrays && (member(c, "Updating", "set") || member(c, "Grid", "set")) =>
      relied += c
      size(a, m, scope, vt)
    case Trees.Ascribed(a, _, _) if arrays                               => size(a, m, scope, vt)
    case _: Trees.IfExpr | _: Trees.MatchExpr | _: Trees.Block if arrays =>
      def named(n: String) = scope.get(n).filter(id => typed(s.symbols(id).info).isEmpty)
        .foreach(_ => size(Trees.Ident(n, t.span), m, scope, vt))
      branches(t, vt)(size(_, m, _, vt))(named)
    case c: Trees.MethodCall if arrays && Folds.start(s, c).nonEmpty =>
      val calls = s.steady.get(c.span).orElse(inducing.flatMap(Folds.kept(s, c, scope, ctx.steady, _)))
      calls.zip(Folds.start(s, c)).flatMap { case (kept, (init, _)) =>
        relied ++= kept
        size(init, m, scope, vt)
      }
    case _: Trees.Apply | _: Trees.MemberCall
        if arrays && tableAt(t, scope).exists(_._1.sizes.toMap.contains(m)) =>
      tableAt(t, scope).flatMap((tb, args) =>
        tb.sizes.toMap.get(m).map { z =>
          relied += t
          val (r, read) = applied(tb, z.vars, args)
          hyps ++= z.hyps.map(Obligation.renamed(_, r))
          val value = Obligation.renamed(z.value, r)
          read.collectFirst { case (_, v, of) if value == Term.Var(v) => of }.getOrElse(value)
        }
      )
    case c: Trees.StaticCall if arrays && s.typeOf(c).exists(DataEquality.builds(s, _, c.method)) =>
      ownSize(t, m, scope).orElse(Option.when(!ofGrid(s, dataOf(s, c, scope), m))(field(c, m, scope, vt)).flatten)
    case _ =>
      path(t, scope).orElse(stating(t, scope)).map { p =>
        val v = if ofGrid(s, dataOf(s, t, scope), m) then s"$p.$m()" else s"$p.$m"
        vars(v) = vt
        if measuredOnce.add(v) then
          val from = t match
            case Trees.Ident(n, _) if arrays =>
              scope.get(n).flatMap(startOf).flatMap((init, at) => size(init, m, at, vt))
            case _ => None
          (ownSize(t, m, scope).toList ++ from.filter(_ != Term.Var(v)))
            .foreach(z => hyps += Formula.Cmp(CmpOp.Eq, Term.Var(v), z))
        Term.Var(v)
      }

  private val returns = scala.collection.mutable.Map.empty[(Tree, Map[String, SymbolId]), String]

  /** The name of the value of call `t`, where what it states of its result is said of a size or of sides
    * ([[Refinements.sized]]): those are premises once it has the name.
    */
  private def stating(t: Tree, scope: Map[String, SymbolId]): Option[String] = t match
    case _: Trees.Apply | _: Trees.MemberCall =>
      val data = dataValue(t)
      def says(m: Met) = data.nonEmpty || m.refinements.exists(Refinements.sized(s, _).nonEmpty)
      returns.get(t -> scope).orElse(result(t, scope).filter(says).map { m =>
        val name = s"#${opaque.next()}"
        returns(t -> scope) = name
        stated(m, data.fold(Invariants.Value.Unknown)(held(name, _)), Some(t -> scope))
        name
      })
    case _ => None

  /** What `t` has for `m`, a part of a value of data type `d` as its variable's name spells it: a size, a side or a
    * field, which is no side of a grid type with a field of that name.
    */
  private def part(t: Tree, d: Option[SymbolId], m: String, scope: Map[String, SymbolId], vt: VarType): Option[Term] =
    if !ofGrid(s, d, m) then size(t, sides.find(side => m == s"$side()").getOrElse(m), scope, vt)
    else
      t match
        case c: Trees.StaticCall => field(c, m, scope, vt)
        case _                   => path(t, scope).map { p =>
            vars(s"$p.$m") = vt
            Term.Var(s"$p.$m")
          }

  /** The field `m` of what the constructor call `c` builds, or the part of a field that `m` spells. */
  private def field(c: Trees.StaticCall, m: String, scope: Map[String, SymbolId], vt: VarType): Option[Term] =
    Invariants.fields(s, dataOf(s, c, scope), c).collectFirst {
      case (`m`, _, a)                       => term(a, scope)
      case (f, _, a) if m.startsWith(s"$f.") => size(a, m.stripPrefix(s"$f."), scope, vt)
    }.flatten

  /** The sizes the data types give themselves that this goal read ([[OwnSizes.Own.through]]). */
  def sizesRead: Set[OwnSizes.Key] = ownRead.toSet

  /** The size or side `m` of `t`, of a data type whose satisfaction writes it, as its body gives it ([[OwnSizes]]);
    * none where the body reads that size itself, of a part of the value: it is no term over the fields.
    */
  private def ownSize(t: Tree, m: String, scope: Map[String, SymbolId]): Option[Term] =
    dataOf(s, t, scope).filter(_ => arrays).map(_ -> m).flatMap { key =>
      val own = OwnSizes.of(s, key)
      ownRead += key
      ownRead ++= own.fold(Set.empty)(_.through)
      own.filterNot(_.through(key))
    }.map { own =>
      relied ++= own.relied
      val r = adopt(own.size.vars, Map.empty, Nil)
      for
        (v, vt) <- own.size.vars if v.startsWith(OwnSizes.self)
        z <- part(t, dataOf(s, t, scope), v.stripPrefix(OwnSizes.self), scope, vt)
      do hyps += Formula.Cmp(CmpOp.Eq, Term.Var(r(v)), z)
      hyps ++= own.size.hyps.map(Obligation.renamed(_, r))
      Obligation.renamed(own.size.value, r)
    }

  /** The value whose size that of `id` equals, and its scope: a `let`'s initialiser, or what a `fold` starts from where
    * `id` is what its steps pass on.
    */
  private def startOf(id: SymbolId): Option[(Tree, Map[String, SymbolId])] =
    def passed = ctx.steady.get(id).map { st =>
      relied ++= st.relied
      st.init -> st.scope
    }
    s.lets.get(id).orElse(passed)

  /** Whether the value of `body` has the size or side `m` of `x`, a binding in scope there, and the calls relied on. */
  def keeps(body: Tree, x: String, m: String, of: Option[VarType] = None): Option[List[Tree]] =
    val vt = of.orElse(ctx.local.get(x).flatMap(id => sizeType(s, s.symbols(id).info))).getOrElse(VarType.U64)
    size(Trees.Ident(x, body.span), m, ctx.local, vt).zip(size(body, m, ctx.local, vt)).filter { (a, b) =>
      a == b || !unknown(b) && {
        assumeFacts()
        proves(Formula.Cmp(CmpOp.Eq, a, b), reading)
      }
    }.map(_ => relied.toList)

  /** The term of `t` at this goal's site, and its size there. */
  def here(t: Tree): Option[Term] = term(t, ctx.local)
  def sizeHere(t: Tree): Option[Term] = sizeIn(t, sizeOf, ctx.local)
  def sizeIn(t: Tree, m: String, scope: Map[String, SymbolId]): Option[Term] = size(t, m, scope, VarType.U64)

  /** Whether what is known at this goal's site shows `goal`, by members of the built-in types and laws alone. */
  def shows(goal: Formula): Boolean =
    assumeFacts()
    proves(goal, reading) && onCalls.isEmpty

  /** The variables `vs` of the callee whose table is `table` as this goal's ([[adopt]]). What they read of a parameter,
    * its fields (those only an invariant names too), its size and its sides, equals the same of its argument in `args`:
    * each by its name after the parameter's, renamed, with the argument's.
    */
  private def applied(
      table: EffectTable,
      vs: List[(String, VarType)],
      args: List[Argument]
  ): (String => String, List[(String, String, Term)]) =
    val r = adopt(vs, table.params, terms(args))
    val read =
      for
        (q, a, scope) <- args
        parameter = s"${spelled(s, q)}."
        (v, vt) <- vs if v.startsWith(parameter)
        m = v.stripPrefix(parameter)
        z <- part(a, table.data.get(q), m, scope, vt)
      yield (m, r(v), z)
    hyps ++= read.map((_, v, z) => Formula.Cmp(CmpOp.Eq, Term.Var(v), z))
    (r, read)

  /** What the prover finds of `0 <= i` and `i + last < n` for each position `i` with `n` the size or side of `a` it goes
    * with; it is not asked where nothing known bounds one of these from below.
    */
  def positionIn(a: Tree, is: List[(Tree, String)], last: Int): Option[ReadGoal] =
    val at = is.flatMap((i, m) => size(a, m, ctx.local, VarType.U64).zip(term(i, ctx.local)))
    Option.when(at.nonEmpty && at.size == is.size) {
      assumeFacts()
      def end(x: Term) = if last == 0 then x else Term.Add(x, Term.Const(last))
      val goal = at.map((n, x) => Formula.And(Formula.Cmp(CmpOp.Ge, x, zeroC), Formula.Cmp(CmpOp.Lt, end(x), n)))
        .reduce(Formula.And(_, _))
      def found = if at.forall((n, _) => Obligation.spoken(n, hyps.toList)) then left(goal, reading) else unasked(goal)
      val rest = placing(found)(_.isEmpty)
      ReadGoal(rest, relied.toList)
    }

  /** What the prover finds of `goal`, that an operation fits its type, which may be left as `plain`: it is asked again
    * only where a premise is new.
    */
  def fits(goal: Formula, plain: Option[Obligation]): ReadGoal =
    assumeFacts()
    positions()
    ReadGoal(plain.filter(entry(goal).contains).orElse(left(goal, reading)), relied.toList)

  /** The obligation left of a read's `goal` that nothing here can prove. */
  private def unasked(goal: Formula): Option[Obligation] = entry(goal).orElse(Some(Obligation(Nil, Nil, goal)))

  /** The counts of the `tabulate`s around this site are below 2^63: the array is allocated before the first position is
    * passed, the runtime refuses a longer one, and no side of a grid with a cell exceeds it. That each position is below
    * its count is what the member states ([[Callbacks]]).
    */
  def positions(): Unit = ctx.filled.foreach { (_, count, call, around) =>
    term(count, around).foreach { c =>
      relied += call
      lawless += call
      hyps += Formula.Cmp(CmpOp.Le, c, Term.Const(VarType.I64.hi))
    }
  }

  /** What `ask` finds, and where that is not `enough`, what it finds with [[positions]], which hold of the built-in types
    * alone.
    */
  def placing[A](ask: => A)(enough: A => Boolean): A =
    val found = ask
    if ctx.filled.isEmpty || enough(found) then found
    else
      positions()
      ask

  /** Entry `e` of the table of `call`'s callee as a goal here, its variables renamed apart, its integer parameters equal
    * to their arguments and what it reads of the others to the same of theirs, which it gives too ([[applied]]).
    */
  def taken(call: EffectTables.Call, e: Obligation): (Formula, List[(String, String, Term)]) =
    val (r, read) = applied(call.table, e.vars.collect { case (n, vt: VarType) => n -> vt }, call.args)
    hyps ++= e.hypotheses.map(Obligation.renamed(_, r))
    assumeFacts()
    (Obligation.renamed(e.goal, r), read)

  /** What the prover finds of entry `e` for a read at `call`; it is not asked where nothing here bounds the size read. */
  def readAt(call: EffectTables.Call, e: Obligation): ReadGoal =
    val (goal, sizes) = taken(call, e)
    positions()
    val read = Obligation.names(goal)
    val open = sizes.exists { (m, v, z) =>
      val others = hyps.filterNot(_ == Formula.Cmp(CmpOp.Eq, Term.Var(v), z)).toList
      (sizeOf :: sides).contains(m) && read(v) && !Obligation.spoken(Term.Var(v), others) &&
      !Obligation.spoken(z, others)
    }
    ReadGoal(if open then unasked(goal) else left(goal, reading), relied.toList)

  /** `t` as what a constructor's field or a predicate reads of it ([[siteKnows]]); `sure` as in [[formula]]. Nothing says
    * what a `bool` is, so not that the right operand of its `&&` or `||` was evaluated.
    */
  def value(t: Tree, scope: Map[String, SymbolId], sure: Boolean = true): Invariants.Value =
    val bool = s.types.get(t).flatMap(typed).contains(VarType.Bool)
    import Invariants.Value.*
    if bool then formula(t, scope, false, true).fold(Unknown)(Bool(_))
    else if s.typeOf(t).exists(isArray(s, _)) && (sure || path(t, scope).isDefined) then
      size(t, sizeOf, scope, VarType.U64).fold(Unknown)(Sized(_, path(t, scope)))
    else term(t, scope, sure).map(Num(_)).orElse(path(t, scope).map(Named(_))).getOrElse(Unknown)

  /** The terms of the calls that [[callName]] names, so that each is one term wherever it is written. */
  private val calls = scala.collection.mutable.Map.empty[String, Term]

  /** Call `a`'s term: its callee's result ([[returned]]) or a value of its type; in a prop body one term for every
    * call [[callName]] names alike, the callee's variables renamed apart once.
    */
  private def called(a: Tree, scope: Map[String, SymbolId]): Option[Term] =
    def made = members.valued(a)(argument(_, scope))(
      returned(a, scope).orElse(intType(a).map(rangeOnly(a, scope, _))).map { v =>
        result(a, scope).foreach(stated(_, Invariants.Value.Num(v)))
        v
      }
    )
    callName(a, scope).fold(made)(k => calls.get(k).orElse(made.map(v => calls.getOrElseUpdate(k, v))))

  private val members = MemberCalls(s, ctx)

  /** `a` as an argument of a call of a member with laws: an integer, a value with a name, or one that is like no other. */
  private def argument(a: Tree, scope: Map[String, SymbolId]): Term =
    intType(a).flatMap(_ => term(a, scope))
      .getOrElse(Term.Var(path(a, scope).getOrElse(s"#${opaque.next()}")))

  /** Whether the prover shows the condition `t` of a prop body, where this goal's context holds. */
  def holds(t: Tree): Boolean = formula(t, ctx.local, true, true).exists { f =>
    assumeFacts()
    proves(f, "prop")
  }

  /** An integer of type `vt` known by its type's range only: one variable wherever it is written where it is a
    * field read or, in a prop body, a call with named arguments ([[callName]]), else a fresh one.
    */
  private def rangeOnly(t: Tree, scope: Map[String, SymbolId], vt: VarType): Term =
    path(t, scope).orElse(callName(t, scope)).fold(fresh(vt)) { name =>
      vars(name) = vt
      Term.Var(name)
    }

  private def callName(t: Tree, scope: Map[String, SymbolId]): Option[String] =
    if ctx.erased then
      Ranges.callName(s, t, n => scope.get(n).orElse(ctx.global.get(n)).map(name), name, path(_, scope))
    else None

  /** A field read on a binding, `p.x` or `p.a.b`: the same value wherever it is written. */
  private def path(t: Tree, scope: Map[String, SymbolId]): Option[String] = t match
    case Trees.Ident(n, _) => scope.get(n).orElse(ctx.global.get(n)).map { id =>
        if typed(s.symbols(id).info).isEmpty then premise(id)
        name(id)
      }
    case m @ Trees.MethodCall(recv, field, None, _) =>
      s.types.resolution(m).collect { case _: Resolution.Field => field }.flatMap(f =>
        path(recv, scope).map { p =>
          s.typeOf(recv).foreach(invariants(p, _, "." + f))
          p + "." + f
        }
      )
    case Trees.Ascribed(a, _, _) => path(a, scope)
    case _                       => None

  /** `t`, known to be `positive`ly true or false, as a formula. The right operand of `&&` was
    * evaluated only if the `&&` is true, that of `||` only if it is false; `sure` holds while the
    * part being read was certainly evaluated.
    */
  private def formula(t: Tree, scope: Map[String, SymbolId], sure: Boolean, positive: Boolean): Option[Formula] =
    import Trees.BinOperator.*
    val cmp = fixed.prover.Props.comparison
    t match
      case Trees.BoolLit(b, _)                          => Some(Formula.Lit(b))
      case Trees.UnaryOp(Trees.UnaryOperator.Not, a, _) => formula(a, scope, sure, !positive).map(Formula.Not(_))
      case Trees.BinOp(op @ (And | Or), a, b, _)        =>
        val right = formula(b, scope, sure && positive == (op == And), positive)
        formula(a, scope, sure, positive).zip(right).map((x, y) =>
          if op == And then Formula.And(x, y) else Formula.Or(x, y)
        )

      /** `c == true` is `c`, as a `match` on a condition states it. */
      case Trees.BinOp(Eq, a, Trees.BoolLit(b, _), _) =>
        formula(a, scope, sure, positive == b).map(f => if b then f else Formula.Not(f))
      case Trees.BinOp(op, a, b, _) if cmp.contains(op) && intType(a).orElse(intType(b)).isDefined =>
        term(a, scope, sure).zip(term(b, scope, sure)).map((x, y) => Formula.Cmp(cmp(op), x, y))
      case Trees.Ident(n, _) =>
        binding(n, scope).filter(_._2 == VarType.Bool).map { (name, vt) =>
          vars(name) = vt
          Formula.BoolVar(name)
        }
      case Trees.Apply(Trees.Ident(f, _), args, _) if !scope.contains(f) =>
        val says = Invariants.applied(s, ctx.global, f, args.map(value(_, scope, sure)))
        vars ++= says.toList.flatMap(Invariants.calls)
        says
      case _ => None

  /** Each conjunct of each condition known to hold that lies in the fragment is a premise, and what the refined
    * parameters in scope met, whether the goal names them or not: `x: u64 is below(w)` says that `w` is not 0.
    */
  def assumeFacts(): Unit =
    facts(ctx)
    ctx.local.values.filter(id => s.symbols.refinementsOf(id).nonEmpty || ctx.met.contains(id)).toList.sortBy(_.toInt)
      .foreach(premise)

  private def known(c: Tree, scope: Map[String, SymbolId]): Unit =
    conjuncts(c).foreach { t =>
      formula(t, scope, true, true).foreach(hyps += _)
      for (a, b) <- DataEquality.operands(s, t); ty <- s.typeOf(a) do
        for v <- DataEquality.variants(s, ty); (x, y) <- whole(a, ty, v, scope).zip(whole(b, ty, v, scope)) do
          hyps ++= DataEquality.same(x, y)
        for e <- DataEquality.written(s, ctx, ty) if accepted(e.prop) do
          hyps ++= Invariants.read(s.symbols, e.says, Map(e.a -> operand(a, scope), e.b -> operand(b, scope))).toOption
      if receiver.nonEmpty then Ranges.reads(t).foreach(ran(_, scope))
    }

  /** The call `m` of an `at` ran: its position is in range, as the built-in array's `at` stops past the end. A program's
    * own need not, so this is a premise only where `m`'s receiver is one of [[receivers]].
    */
  private def ran(m: Trees.MethodCall, scope: Map[String, SymbolId]): Unit =
    val measures =
      if member(m, "DenseIndexed", "at") then List(sizeOf) else if member(m, "Grid", "at") then sides else Nil
    for
      a <- path(m.receiver, scope) if measures.nonEmpty && receivers.exists(path(_, _).contains(a))
      (i, side) <- m.args.toList.flatten.zip(measures)
      n <- size(m.receiver, side, scope, VarType.U64)
      x <- term(i, scope)
    do placed(n, x)

  /** The position `x` is one below `n`. */
  def placed(n: Term, x: Term): Unit =
    hyps ++= List(Formula.Cmp(CmpOp.Ge, x, zeroC), Formula.Cmp(CmpOp.Lt, x, n))

  /** The value `receiver` and those it is made of by `set`, all of one type and of one size where that is the built-in
    * array. What is taken of them needs no check that it is ([[onCalls]]): the goal is a refinement of the type's own
    * member, whose body in a program's type takes no premise from it ([[MemberFacts.implementing]]).
    */
  private lazy val receivers: List[(Tree, Map[String, SymbolId])] = receiver.toList.flatMap(made(_, ctx.local))

  private def made(t: Tree, scope: Map[String, SymbolId]): List[(Tree, Map[String, SymbolId])] =
    val from = t match
      case m: Trees.MethodCall if member(m, "Updating", "set") || member(m, "Grid", "set") => made(m.receiver, scope)
      case Trees.Ascribed(a, _, _)                                                         => made(a, scope)
      case Trees.Ident(n, _) => scope.get(n).flatMap(s.lets.get).toList.flatMap(made)
      case _                 => Nil
    (t, scope) :: from

  private def facts(at: Context): Unit =
    at.facts.foreach(known)
    at.elements.foreach((p, e, around) => element(variable(p), e, around.values.toSet))

  /** `x` (a parameter bound in a lambda whose surrounding scope holds the bindings `shared`) is an
    * element `e`: it equals `e.head` where `e.at`'s facts and elements held, or is an element of
    * `e`'s builder's summary, whose parameters equal the call's arguments. Bindings in `shared` are
    * the same values in the head's code (it was evaluated within their scope); every other binding
    * there is renamed apart, since another element, or another call of the builder, has its own.
    */
  private def element(x: Option[Term], e: Elem, shared: Set[SymbolId]): Unit =
    val outer = naming.top
    val args = terms(e.args)
    e.from.fold {
      val inst = instances.next()
      naming.push(id => if shared(id) then outer(id) else s"${outer(id)}~$inst")
      x.zip(term(e.head, e.at.local)).foreach((v, h) => hyps += Formula.Cmp(CmpOp.Eq, v, h))
      facts(e.at)
      val _ = naming.pop()
    }(id => s.known.summaries.get(id).foreach(summarised(x, _, args)))

  /** Each parameter of a call with its argument as a term, where it is one. */
  private def terms(args: List[(SymbolId, Tree, Map[String, SymbolId])]): List[(SymbolId, Term)] =
    args.flatMap((q, a, scope) => term(a, scope).map(q -> _))

  /** `x` is an element of a builder's summary `sm`, at a call whose arguments are `args`. */
  private def summarised(x: Option[Term], sm: Summary, args: List[(SymbolId, Term)]): Unit =
    val r = adopt(sm.vars, sm.params, args)
    x.foreach(v => hyps += Formula.Cmp(CmpOp.Eq, v, Term.Var(r(sm.elem))))
    hyps ++= sm.hyps.map(Obligation.renamed(_, r))

  /** The variables `vs` of a callee whose parameters' variables are `params`, at a call whose arguments are `args`,
    * renamed apart as a new instance, become this goal's, each parameter among them equal to its argument; the
    * renaming.
    */
  private def adopt(vs: List[(String, VarType)], params: Map[SymbolId, String], args: List[(SymbolId, Term)]) =
    val inst = instances.next()
    val r = (n: String) => s"$n~$inst"
    vs.foreach((n, vt) => vars(r(n)) = vt)
    val declared = vs.map(_._1).toSet
    args.foreach((q, v) =>
      params.get(q).filter(declared).foreach(n => hyps += Formula.Cmp(CmpOp.Eq, Term.Var(r(n)), v))
    )
    r

  /** The summary of a builder whose `params` are these and whose elements are `e`, if they are integers. */
  def summary(e: Elem, params: List[SymbolId]): Option[Summary] =
    val elemType = e.from.fold(intType(e.head))(id =>
      s.known.summaries.get(id).flatMap(sm => sm.vars.toMap.get(sm.elem))
    )
    elemType.map { vt =>
      val x = freshName(vt)
      val named = paramVars(params)
      element(Some(Term.Var(x)), e, params.toSet)
      Summary(named, vars.toList, x, hyps.toList)
    }

  /** Whether `goal`, which removes `effect`, is proved: evaluated if it has no variable, else by
    * the prover over the premises that share a variable with it, transitively.
    */
  def proves(goal: Formula, effect: String): Boolean = left(goal, effect).isEmpty

  /** What the prover finds of `goal`, and the obligation it was given ([[entry]], or the goal alone): [[GoalProof]]. */
  def decide(goal: Formula, effect: String): (Result, Obligation) =
    GoalProof(s, site, effect, vars.toList, hyps.toVector, divisions.toMap)(goal, members.instances(vars.contains))

  /** `None` where `goal`, which removes `effect`, is proved; else the obligation left, an entry of a table. */
  def left(goal: Formula, effect: String): Option[Obligation] =
    SignBit.unbounded(goal, entry(goal)).orElse(decide(goal, effect) match
      case (Result.Proved(_), _) => None
      case (_, ob)               => Some(ob))

  /** The obligation of `goal` over this goal's premises that it depends on ([[Obligation.linked]]). */
  def entry(goal: Formula): Option[Obligation] = Obligation.linked(vars.toList, hyps.toVector, goal)

  /** The entry of a site reached under this goal's premises: their negation, none without a premise. */
  def unreachable(): Option[Obligation] =
    assumeFacts()
    hyps.reduceOption(Formula.And(_, _)).map(Formula.Not(_)).map { goal =>
      val used = Obligation.mentioned(Obligation(Nil, Nil, goal))
      Obligation(vars.toList.filter((n, _) => used(n)), Nil, goal)
    }

  /** The variables of the integer parameters `params`. */
  def paramVars(params: List[SymbolId]): Map[SymbolId, String] =
    params.flatMap(p => variable(p).collect { case Term.Var(n) => p -> n }).toMap

  /** The result of call `t` of a `fn` by name, outside a cycle, whose table states it ([[EffectTables.returned]]):
    * its term, the callee's variables renamed apart and its parameters equal to the arguments.
    */
  private def returned(t: Tree, scope: Map[String, SymbolId]): Option[Term] =
    tableAt(t, scope).flatMap((tb, args) =>
      tb.returned.map { rt =>
        val (r, _) = applied(tb, rt.vars, args)
        hyps ++= rt.hyps.map(Obligation.renamed(_, r))
        Obligation.renamed(rt.value, r)
      }
    )

  private def tableAt(t: Tree, scope: Map[String, SymbolId]) = EffectTables.at(s, t)(using ctx.copy(local = scope))

  /** The term of `body`, a `fn`'s body in this goal's scope, where it is one integer expression after `let`
    * bindings, or an `if` or a `match` of them ([[branched]]): with the variables and premises true where the body
    * returns.
    */
  def result(body: Tree): Option[Returned] =
    returning(body).flatMap((scope, last) => term(last, scope)).filterNot(unknown)
      .map(stating)

  /** The size or side `m` of what `body`, a `fn`'s body in this goal's scope, returns at type `ret`, as [[result]] its
    * value. The calls it takes for members of the built-in types have the type of a value the body returns, or the
    * result's own: they are where the result is.
    */
  def resultSize(body: Tree, ret: Type, m: String): Option[Returned] =
    returning(body).flatMap((scope, last) => size(last, m, scope, VarType.U64))
      .filter { _ =>
        val own = tails(body).flatMap(s.typeOf(_)).toSet
        relied.forall(s.typeOf(_).exists(t => own(t) || bounds(s, t) == bounds(s, ret)))
      }
      .filterNot(unknown)
      .map(stating)

  /** `v` with the premises and the variables they or it name: a branch left ([[branches]]) may have others. */
  private def stating(v: Term): Returned =
    val used = hyps.flatMap(Obligation.names).toSet ++ Obligation.names(Formula.Cmp(CmpOp.Eq, v, zeroC))
    Returned(vars.toList.filter((n, _) => used(n)), hyps.toList, v)

  /** A variable no premise says anything of. */
  private def unknown(v: Term): Boolean = v match
    case Term.Var(n) => n.startsWith("#") && !hyps.exists(Obligation.names(_)(n))
    case _           => false

  private def returning(body: Tree) = Ranges.returning(s, body)(using ctx)

  /** The variables and premises of `ob` join this goal's; its goal. */
  def adopted(ob: Obligation): Formula =
    ob.vars.foreach { case (n, vt: VarType) => vars(n) = vt; case _ => () }
    hyps ++= ob.hypotheses
    ob.goal

private[typer] object RangeGoal:
  private[typer] val zeroC = Term.Const(0)
  private[typer] val reading = "OutOfBounds"

  /** The most branches of one `if` or `match` whose values are premises, and the most of them in one goal: the premises
    * of a branch are read anew for each.
    */
  private val (maxBranches, maxBranchings) = (8, 16)
