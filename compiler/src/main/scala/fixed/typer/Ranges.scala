package fixed.typer

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.core.{Denotation, EffectBound, EffectRow, SymKind, SymbolId, Type, render}
import fixed.diagnostics.*
import fixed.prover.*
import fixed.source.Span

/** The arithmetic effects of integer operations (`spec/effects.md` §3.6). An operation `+`, `-`,
  * `*`, `/`, `%` or unary `-` performs `Overflow` (and `/`, `%` also `DivideByZero`) as Rule E3.6.b
  * says, unless Rule E3.6.d removes it: on constant operands the compiler evaluates it (`T025` when
  * the result does not fit, checked when the unit finishes), and on a bounded integer type the static
  * prover may prove the range goal. The goal's premises are the ranges of the operands' types and
  * the conditions of the enclosing `if` branches and `match` guards ([[Context.facts]]); a goal is
  * decided while the body is typed, so that a lambda's row is known where it is passed, through
  * [[RangeGoals]]: once per compile, under the package's budget, or from `props.lock`. The
  * refinement of a parameter of a top-level `fn` ([[Refinements]]) is a premise in its body and an
  * obligation at each call by name, proved there from what the caller knows or `E107`
  * ([[established]]); a `fn` with one is not named but in a call ([[reference]]).
  * Each decision is recorded as [[Resolution.Arith]] for the backend.
  *
  * Element ranges (Rule E3.6.d, item 4): the typer knows the elements of a list ([[Elem]]) built by
  * `List.unfold` whose step returns `List.Cons(h, …)` in one place (else `List.Nil`, or diverges):
  * each element is a value of `h` where the step's conditions hold; by a `map` with a lambda: a
  * value of its body; by a binding of such a list, or a call of a `fn` whose result is one but not a
  * builder's call (a builder). A call of a builder has the elements its [[Summary]] states, from
  * the previous round or, for a builder typed before the call, from this one, its parameters equal to the call's arguments, unless the builder calls the caller
  * (a cycle gives its members no premise). A `map` function or `fold` step of such a list takes its
  * element parameter as one of them: a premise of its range goals.
  */
object Ranges:

  /** Operation `t` on operands of type `ty`. */
  def operation(s: TyperState, t: Tree, ty: Type)(using ctx: Context): TyperState =
    val div = t match
      case Trees.BinOp(Trees.BinOperator.Div | Trees.BinOperator.Mod, _, _, _) => true
      case _                                                                   => false
    OpenTypes.of(s, t.span, ty) match
      case _ if MemberBodies.literal(t).isDefined => folded(s, t)
      case f if Unifier.isFloat(f)                => rounded(s, t)
      case Type.PrimType(n)                       =>
        bounded(n).fold(s) { vt =>
          if constant(s, t) then folded(s, t)
          else
            val (overflow, zero, left) = decide(s, t, vt)
            if !ctx.erased then s.types.recordRead(t, left.toMap.get("Overflow").flatMap(unneeded(s, t, vt, _)))
            left.foldLeft(kept(s, t, ty, Resolution.Arith(!overflow, div && !zero))) { case (si, (e, ob)) =>
              effect(si, e).fold(si)(b => EffectTables.enter(si, t.span, b.sym, List(ob)))
            }
        }
      case Type.NeverType                      => s
      case _: Type.TypeVar if constant(s, t)   => folded(s, t)
      case _ if OpenTypes.waits(s, t.span, ty) => s
      case r                                   =>
        builderCall(kept(rounded(s, t), t, r, Resolution.Arith(true, div)), t, Some(r))

  /** The `checks` of operation `t` on `ty` that no rule removed: performed in code that runs; in a prop body, which
    * never runs, `E103` (`spec/properties.md` Rule P4.2).
    */
  private def kept(s: TyperState, t: Tree, ty: Type, checks: Resolution.Arith)(using ctx: Context): TyperState =
    if !ctx.erased then perform(s, t, checks.overflow, checks.zero)
    else if checks.overflow || checks.zero then PropTyper.unprovedArithmetic(s, t, ty, checks)
    else s

  /** A literal of a type parameter's type, or of a data type's, reaches it through the member of
    * [[MemberBodies.literal]] (Rule E3.6.c, item 2). At a known type it performs no `Rounding`: the program wrote the
    * value (Rule E3.6.k). In a prop body it performs nothing: that it fits is a condition of the prop
    * (`spec/properties.md` Rule P4.2).
    */
  def literal(s: TyperState, lit: Tree, t: Type)(using ctx: Context): TyperState =
    val at = OpenTypes.of(s, lit.span, t)
    if ctx.erased || !requirement(s, at) then s
    else
      val marked = if Members.abstractType(s, at) then rounded(s, lit) else s
      builderCall(perform(marked, lit, true, false), lit, Some(at))

  /** Whether an operation or a literal at `t` performs the requirement's row: at a type parameter or a capability, and at
    * a data type that satisfies `FromInteger`, whose members the operation runs.
    */
  private[typer] def requirement(s: TyperState, t: Type): Boolean = Members.abstractType(s, t) ||
    Members.satisfyingData(s, t, "FromInteger")

  /** Member call `t` on a receiver of type `recv` performs its requirement's row,
    * less what the type's member performs (Rule E3.6.c, item 1): `Numeric`'s members on `f32` and
    * `f64` nothing, `div` and `rem` on an unsigned type no `Overflow`.
    */
  def member(s: TyperState, member: SymbolId, recv: Type, t: Trees.MethodCall)(using Context): TyperState =
    val name = s.symbols(member).name
    val free = (s.symbols.preludeName(s.symbols(member).owner), recv) match
      case ("Numeric", Type.PrimType("f32" | "f64"))                                => List("Overflow", "DivideByZero")
      case ("Numeric" | "ToInteger", ty) if OpenTypes.waits(s, t.receiver.span, ty) => List("Overflow", "DivideByZero")
      case ("Numeric", Type.PrimType(u)) if u.startsWith("u") && Set("div", "rem")(name) => List("Overflow")
      case ("ToInteger", Type.PrimType(n)) if bounded(n).exists(from => VarType.target(name).exists(_.holds(from))) =>
        List("Overflow")
      case _ => Nil
    val open = OpenTypes.waits(s, t.receiver.span, recv)
    val row = dropped(s, t.span, if open then "Rounding" :: free else free)
    asOperator(exact(row, t, recv, s.symbols(member)), member, recv, t)

  /** In a prop body, a call of `Numeric`'s `add`, `sub`, `mul`, `div`, `rem`, `negate`, `wrappingDiv`, `wrappingRem`
    * or `saturatingDiv` on a bounded integer type: the range goals of the operator it stands for, whose proof removes
    * their effects from the call's row, as an operator's (`spec/properties.md` Rule P4.2).
    */
  private def asOperator(s: TyperState, member: SymbolId, recv: Type, t: Trees.MethodCall)(using
      ctx: Context
  ): TyperState =
    (operator(s, member, t), s.unifier.resolve(recv)) match
      case (Some(op), Type.PrimType(n)) if ctx.erased =>
        bounded(n).fold(s) { vt =>
          val (overflow, zero, _) = decide(s, op, vt)
          val gone = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, e) => e }
          dropped(s, t.span, gone)
        }
      case (None, Type.PrimType(n)) if s.symbols.preludeName(s.symbols(member).owner) == "ToInteger" =>
        VarType.target(s.symbols(member).name).filterNot(to => bounded(n).exists(to.holds)).fold(s)(converted(s, t, _))
      case _ => s

  /** `t`, the conversion of an integer to `to`, which may not have its value: the range goal of an operation, whose
    * proof removes `Overflow` and the check (`spec/stdlib.md` Rule S4.9.l).
    */
  private def converted(s: TyperState, t: Trees.MethodCall, to: VarType)(using ctx: Context): TyperState =
    val (fits, _, left) = decide(s, t, to)
    val open = left.map(_._2)
    if !ctx.erased then
      s.types.recordRead(t, if fits then Some(ReadGoal(None, Nil)) else open.headOption.flatMap(unneeded(s, t, to, _)))
    if fits then dropped(s, t.span, List("Overflow"))
    else effect(s, "Overflow").fold(s)(e => EffectTables.enter(s, t.span, e.sym, open))

  /** The operator `Numeric`'s member `member`, called by `t`, stands for, as a tree over the call's operands. */
  private[typer] def operator(s: TyperState, member: SymbolId, t: Trees.MethodCall): Option[Tree] =
    val name = s.symbols(member).name
    Option.when(s.symbols.preludeName(s.symbols(member).owner) == "Numeric")(t.args.getOrElse(Nil)).flatMap {
      case List(other)             => binary.get(name).map(Trees.BinOp(_, t.receiver, other, t.span))
      case Nil if name == "negate" => Some(Trees.UnaryOp(Trees.UnaryOperator.Neg, t.receiver, t.span))
      case _                       => None
    }

  /** The binary operator each member of `Numeric` with `Overflow` or `DivideByZero` stands for. */
  private val binary =
    import Trees.BinOperator.*
    Map("add" -> Add, "sub" -> Sub, "mul" -> Mul, "div" -> Div, "rem" -> Mod) ++
      Map("wrappingDiv" -> Div, "wrappingRem" -> Mod, "saturatingDiv" -> Div)

  /** `s` without the prelude's effects `names` at `at`. */
  private[typer] def dropped(s: TyperState, at: Span, names: List[String]): TyperState =
    val gone = names.flatMap(s.symbols.prelude.get)
    if gone.isEmpty then s else s.copy(row = s.row.filterNot((e, sp) => sp == at && gone.contains(e.sym)))

  /** `let name = init`: a constant binding is an operand of constant arithmetic (Rule 6.3.3, v0);
    * a binding of a list whose elements are known has them; an integer binding equals its initialiser's term
    * wherever it is in scope (Rule E3.6.e.4).
    */
  def let(s: TyperState, init: Tree, bound: Option[SymbolId])(using ctx: Context): TyperState =
    bound.foreach(id => s.types.elementsOf(init).foreach(s.types.withBound(id, _)))
    val known = bound.fold(s)(id => s.copy(lets = s.lets.updated(id, init -> ctx.local)))
    bound.filter(_ => constant(s, init)).flatMap(id => value(s, init).toOption.map(id -> _)).fold(known) { (id, v) =>
      known.copy(constants = known.constants.updated(id.toInt, v))
    }

  /** `T025` for each constant operation whose result does not fit its type, once types are solved. */
  def checkFolded(s: TyperState): TyperState =
    s.folded.reverse.foldLeft(s) { case (si, (t, result)) =>
      val typed = si.typeOf(t).collect { case Type.PrimType(n) => n }.flatMap(bounded)
      (typed, result) match
        case (Some(vt), Right(v)) if !vt.contains(v) =>
          val what = if quotient(t).isDefined then "quotient" else "result"
          si.error(DiagCode.T025, t.span, s"constant arithmetic does not fit ${vt.spelling}: the $what is $v")
        case (Some(_), Left(why)) => si.error(DiagCode.T025, t.span, s"constant arithmetic: $why")
        case _                    => si
    }

  /** The prelude capability and the member that `t`, resolved to `origin`, calls on a receiver of type `recv`, if it is
    * a `List` or an array.
    */
  private def elementMember(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall) =
    origin match
      case Resolution.CapMember(c, m) if isOwn(s, recv, "List") || Elements.inArray(s, t.receiver, recv) =>
        Some(s.symbols.preludeName(c) -> s.symbols(m).name)
      case _ => None

  /** The lambda of `recv.map(f)` or `recv.fold(init, f)`, whose last parameter is an element. */
  private def elementLambda(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall) =
    (elementMember(s, recv, origin, t), t.args) match
      case (Some(("Functor", "map")), Some(List(l @ Trees.LambdaExpr(List(_), _, _))))        => Some(l)
      case (Some(("Folding", "fold")), Some(List(_, l @ Trees.LambdaExpr(List(_, _), _, _)))) => Some(l)
      case _                                                                                  => None

  /** The context of the arguments of call `t`: its lambda takes the receiver's elements. */
  def elementArg(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall)(using ctx: Context): Context =
    ctx.copy(elementLambda =
      elementLambda(s, recv, origin, t).map((_, s.types.elementsOf(t.receiver), Elements.each(s, t.receiver)))
    )

  /** The context of the arguments of call `t`: a lambda passed for a parameter whose function type has refinements meets
    * them.
    */
  def passing(s: TyperState, t: Trees.Apply)(using ctx: Context): Context =
    Callbacks.passing(s, arguments(s, t))

  /** Each parameter of the `fn` call `t` names with its argument. */
  private def arguments(s: TyperState, t: Trees.Apply)(using ctx: Context): List[Argument] =
    passed(callee(s, t).toList.flatMap(valueParams(s, _)), t.args)

  /** The context of lambda `t`'s body: its last parameter is an element if [[elementArg]] says so. */
  def lambda(s: TyperState, t: Trees.LambdaExpr, inner: Context)(using ctx: Context): Context =
    val element =
      for
        (_, made, met) <- ctx.elementLambda.toList.filter(_._1 eq t)
        p <- t.params.lastOption.flatMap(p => inner.local.get(p.name))
      yield (p, made, met)
    val filled = ctx.filling.filter(_.args.exists(_.lastOption.exists(_ eq t))).toList.flatMap(c =>
      c.args.toList.flatten.init.map((_, c, ctx.local))
    )
    val met = ctx.passing.filter(_._1 eq t).flatMap { (_, ms) =>
      val own = passed(ms.map(_._1), t.params.map(p => Trees.Ident(p.name, p.span)))(using inner)
      t.params.zip(ms).flatMap((p, m) => inner.local.get(p.name).map(_ -> m._2.copy(args = own ++ m._2.args)))
    }
    val seed =
      t.params.headOption.filter(_ => s.known.unfoldBounds.contains(t.span)).flatMap(p => inner.local.get(p.name))
    inner
      .copy(
        elements = element.flatMap((p, e, _) => e.map((p, _, ctx.local))) ++ inner.elements,
        filled = filled ++ inner.filled,
        met = inner.met ++ met ++ element.flatMap((p, _, m) => m.map(p -> _)),
        steady = inner.steady ++ Folds.accumulator(t, inner),
        paths = inner.paths ++ Folds.fields(t, inner),
        seeds = inner.seeds ++ seed.map(_ -> t.span)
      )

  /** The context of the arguments of static call `t` of a member of `owner`: the lambda of `Updating.tabulate(n, f)`
    * takes the positions below `n`, that of `Grid.tabulate(w, h, f)` the columns below `w` and the rows below `h`.
    */
  def filling(s: TyperState, owner: SymbolId, t: Trees.StaticCall)(using ctx: Context): Context =
    val tabulate = t.method == "tabulate" && Set("Updating", "Grid")(s.symbols.preludeName(owner))
    s.types.recordTabulate(t, tabulate)
    if tabulate then ctx.copy(filling = Some(t)) else ctx

  /** `let (x, y) = (a, b)`: each binder equals its component's term, as the binder of a plain `let` its
    * initialiser's ([[let]]). Any other pattern records its binders as a `match` does ([[Guards.paths]]).
    */
  def components(s: TyperState, let: Trees.LetExpr, bound: Context)(using ctx: Context): (TyperState, Context) =
    (let.pattern, let.init) match
      case (Trees.TuplePat(ps, _), Trees.TupleExpr(es, _)) if ps.size == es.size =>
        val lets = ps.zip(es).flatMap {
          case (Trees.BinderPat(n, _), e) => bound.lookup(n).map(_ -> (e -> ctx.local))
          case _                          => None
        }
        (s.copy(lets = s.lets ++ lets), bound)
      case (_: Trees.BinderPat, _) => (s, bound)
      case (pattern, init)         =>
        s -> s.typeOf(init).fold(bound)(t => Guards.paths(s, Guards.Scrutinee.of(s, init, t), pattern, bound))

  /** What a goal knows of an array, its size, and of a grid, its sides: each a value that never changes, named
    * `a.size()`, `g.width` and `g.height` for the binding or the field `a` or `g`.
    */
  private[typer] val sizeOf = "size()"
  private[typer] val sides = List("width", "height")

  /** What a goal knows of a value of type `t`. */
  private[typer] def measuresOf(s: TyperState, t: Type): List[String] =
    if reaches(s, t, "Grid") then sides else List(sizeOf).filter(_ => reaches(s, t, "Sized"))

  /** Whether `t`, or a bound of it, is or satisfies a capability that reaches the prelude's `cap`. */
  private[typer] def reaches(s: TyperState, t: Type, cap: String): Boolean =
    val root = s.symbols.prelude.get(cap)
    def of(c: Type): Boolean = c match
      case Type.CapRef(c, _, _) => root.exists(r => s.members.closure(c).contains(r.toInt))
      case _                    => false
    bounds(s, upper(s, t)).exists(b => of(b) || s.symbols.satisfactionsOf(b).exists(of))

  /** `t`, or the bound of the type parameter it is. */
  private def upper(s: TyperState, t: Type): Type = s.unifier.resolve(t) match
    case Type.TypeRef(p, _) if s.symbols(p).kind == SymKind.TypeParam => Type.IsBound(Members.boundsOf(s.symbols, p))
    case other                                                        => other

  /** Whether `m` is a side that a program's grid type `d` gives itself: a field of `d` may have that name. */
  private[typer] def ofGrid(s: TyperState, d: Option[SymbolId], m: String): Boolean =
    sides.contains(m) && d.filterNot(s.symbols.prelude.get("Raster").contains)
      .exists(id => reaches(s, Type.TypeRef(id, Nil), "Grid"))

  private[typer] def dataType(s: TyperState, t: Type): Option[SymbolId] = Some(s.unifier.resolve(t)).collect {
    case Type.TypeRef(d, _) if s.symbols(d).kind == SymKind.Data => d
  }

  /** The integer type of the size of a value of type `t`, where a bound of `t` says that it has one. */
  private[typer] def sizeType(s: TyperState, t: Type): Option[VarType] =
    s.symbols.prelude.get("Sized").flatMap { sized =>
      bounds(s, upper(s, t)).collect { case c: Type.CapRef => Members.argumentsAt(s, Some(c), sized, Nil)._1 }
        .collectFirst { case List(_, Type.PrimType(p)) => p }.flatMap(bounded)
    }

  /** `t`, or the capabilities of the bound it is, or has where it is not known yet, its aliases expanded. */
  private[typer] def bounds(s: TyperState, t: Type): List[Type] = Members.expandAliases(
    s.symbols,
    s.unifier.resolve(t) match
      case Type.IsBound(bs) => bs
      case Type.TypeVar(id) => s.unifier.boundsOf(id)
      case other            => List(other)
  )

  /** The type of the prover that a primitive type has, or a type parameter that is one of `types`. */
  private[typer] def primitive(s: TyperState, t: Type, types: Map[SymbolId, Type]): Option[VarType] =
    s.unifier.resolve(t) match
      case Type.PrimType(p)     => VarType.named(p)
      case Type.TypeRef(p, Nil) => types.get(p).flatMap(primitive(s, _, types))
      case _                    => None

  private[typer] def integer(s: TyperState, t: Type, types: Map[SymbolId, Type]): Boolean =
    primitive(s, t, types).exists(_ != VarType.Bool)

  /** Whether `t` is the built-in array. */
  private[typer] def isArray(s: TyperState, t: Type): Boolean = isOwn(s, s.unifier.resolve(t), "Array")

  /** Whether `t` is the prelude's data type `name`. */
  private[typer] def isOwn(s: TyperState, t: Type, name: String): Boolean = t match
    case Type.TypeRef(d, _) => s.symbols.prelude.get(name).contains(d)
    case _                  => false

  /** Entry `ob` for a read of the callee's table at `call`: what the prover finds of it from what the caller knows. */
  def readAt(s: TyperState, call: EffectTables.Call, ob: Obligation)(using ctx: Context): ReadGoal =
    RangeGoal(s, ctx, call.at, arrays = true, callee = true).readAt(call, ob)

  /** `recv.map(f)` on a `List` or an array with a lambda: its elements are values of the lambda's body. */
  def mapped(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall): TyperState =
    t.args match
      case Some(List(l: Trees.LambdaExpr)) if elementMember(s, recv, origin, t).contains("Functor" -> "map") =>
        has(s, t, s.types.elementsOf(l))
      case _ => s

  /** `s` where `t`'s elements are `e`, if known. */
  private def has(s: TyperState, t: Tree, e: Option[Elem]): TyperState =
    e.foreach(s.types.withElements(t, _))
    s

  /** The [[tails]] of `t` that return. */
  private[typer] def returns(s: TyperState, t: Tree): List[Tree] =
    tails(t).filterNot(s.typeOf(_).contains(Type.NeverType))

  /** The expressions whose value is `b`'s. */
  private[fixed] def tails(b: Tree): List[Tree] = b match
    case Trees.IfExpr(_, a, c, _)                => tails(a) ++ tails(c)
    case Trees.Block(stmts, _) if stmts.nonEmpty => tails(stmts.last)
    case Trees.MatchExpr(_, cases, _)            => cases.flatMap(c => tails(c.body))
    case other                                   => List(other)

  /** What `m` reads of its receiver, `Sized.size` or a side of a `Grid`, by name. */
  private[typer] def measured(s: TyperState, m: Trees.MethodCall): Option[String] = s.memberOf(m) match
    case Some(("Sized", "size"))                      => Some(sizeOf)
    case Some(("Grid", side)) if sides.contains(side) => Some(side)
    case _                                            => None

  /** The last expression of `body`, and its scope. */
  private[typer] def returning(s: TyperState, body: Tree)(using ctx: Context): Option[(Map[String, SymbolId], Tree)] =
    body match
      case Trees.Block(ss, _) if ss.nonEmpty => s.contextOf(ss.last).map(_.local -> ss.last)
      case other                             => Some(ctx.local -> other)

  /** The data type of `t`, which may be a name with no type of its own. */
  private[typer] def dataOf(s: TyperState, t: Tree, scope: Map[String, SymbolId]): Option[SymbolId] =
    val of = t match
      case Trees.Ident(n, _) => scope.get(n).map(s.symbols(_).info)
      case _                 => s.typeOf(t)
    of.flatMap(dataType(s, _))

  /** Each branch of `t` that returns: its last expression, the conditions known there beside the `outer` ones known at
    * `t`, and its scope; none where the typer recorded no context.
    */
  private[typer] def leaves(
      s: TyperState,
      t: Tree,
      outer: Int
  ): Option[List[(Tree, List[(Tree, Map[String, SymbolId])], Map[String, SymbolId])]] =
    val ends = returns(s, t).map(e => s.contextOf(e).map(e -> _))
    Option.when(ends.forall(_.isDefined))(ends.flatten.map((e, at) =>
      (e, at.facts.dropRight(outer), at.local)
    ))

  /** `List.Cons(h, _)`, as a layer an `unfold` step returns, gives the element `h`;
    * `List.unfold(seed, step)` has the elements of the one layer its step's results build.
    */
  def built(s0: TyperState, owner: SymbolId, t: Trees.StaticCall)(using ctx: Context): TyperState =
    val s = Invariants.site(s0, owner, t)
    val byName = EffectTables.arithmetic.exists(s.symbols.prelude.get(_).contains(owner))
    (t.method, t.args) match
      case _ if byName => EffectTables.enter(s, t.span, owner, unreached(s, t.span))
      case ("fromUtf8", _) if s.symbols.prelude.get("String").contains(owner) => Elements.text(s, t)
      case ("tabulate", Some(List(_, f))) if s.types.isTabulate(t)            => has(s, t, s.types.elementsOf(f))
      case _ if !s.symbols.prelude.get("List").contains(owner)                => s
      case ("Cons", Some(List(h, _)))                        => s.copy(types = s.types.withLayer(t, Elem(h, ctx)))
      case (m, Some(args)) if Unfolding.layered(m).isDefined =>
        args.drop(if Unfolding.layered(m).exists(_.bounded) then 2 else 1) match
          case (step: Trees.LambdaExpr) :: end if end.forall(empty) => unfoldElements(s, t, step)
          case _                                                    => s
      case _ => s

  /** The empty list, by its constructor or as `[]`. */
  private def empty(t: Tree): Boolean =
    t match
      case Trees.StaticCall(_, "Nil", None | Some(Nil), _) | Trees.ListExpr(Nil, _) => true
      case _                                                                        => false

  private def unfoldElements(s: TyperState, t: Tree, step: Trees.LambdaExpr): TyperState =
    val made = tails(step.body).filterNot {
      case Trees.StaticCall(_, Unfolding.skip, _, _)             => true
      case Trees.StaticCall(_, Unfolding.done, Some(List(r)), _) => Elements.never(s, r)
      case r                                                     => empty(r) || Elements.never(s, r)
    }
    has(s, t, made match { case List(r) => s.types.layerOf(r); case _ => None })

  /** A `fn` whose body's value has known elements is a builder: a call gives its parameters. */
  def builder(s: TyperState, id: SymbolId, body: Tree): Unit =
    tails(body) match
      case List(r) => s.types.elementsOf(r).filter(_.args.isEmpty).foreach(s.types.withBound(id, _))
      case _       => ()

  /** `t`, written with its type, has the elements of what it writes the type of. */
  def ascribed(s: TyperState, t: Trees.Ascribed): TyperState = has(s, t, s.types.elementsOf(t.expr))

  /** A local binding of a list or an array with known elements. */
  def ident(s: TyperState, t: Trees.Ident)(using ctx: Context): TyperState =
    has(s, t, ctx.local.get(t.name).filter(s.symbols(_).kind == SymKind.Local).flatMap(s.types.boundOf))

  /** `params` with the arguments `args` of a call here. */
  private[typer] def passed(params: List[SymbolId], args: List[Tree])(using ctx: Context): List[Argument] =
    params.zip(args).map((p, a) => (p, a, ctx.local))

  /** The `fn` that call `t` names or the body of a member that it runs ([[MemberBodies]]), an operator or a literal of
    * type `typed` too, and each of its parameters with its argument. In a prop body, no member with a refined parameter.
    */
  private[typer] def run(s: TyperState, t: Tree, typed: Option[Type] = None)(using
      ctx: Context
  ): Option[(SymbolId, List[Argument])] =
    def member(on: Option[Type], args: List[Tree]) =
      s.types.resolution(t).collect { case Resolution.CapMember(_, m) => m }
        .filterNot(m => ctx.erased && valueParams(s, s.members.identity(m)).exists(s.symbols.refinementsOf(_).nonEmpty))
        .flatMap(m => on.flatMap(s.bodies.of(s, _, m))).map(_ -> args)
    val found = t match
      case a: Trees.Apply      => callee(s, a).map(_ -> a.args)
      case m: Trees.MethodCall => member(s.typeOf(m.receiver), m.receiver :: m.args.toList.flatten)
      case c: Trees.StaticCall => member(s.staticSelf(c), c.args.toList.flatten)
      case _                   => typed.flatMap(s.bodies.ran(s, t, _))
    found.map((id, args) => (id, valueParams(s, id), args)).collect {
      case (id, params, args) if params.sizeCompare(args) == 0 =>
        id -> passed(params, args)
    }

  /** The scope of the member's body `id`, whose parameters and `self` have the types `locals` gives. */
  def within(s: TyperState, id: SymbolId, locals: List[(String, Type)])(using ctx: Context): (TyperState, Context) =
    val types = locals.toMap
    valueParams(s, id).foldLeft((s, ctx.copy(body = Some(id)))) { case ((si, ci), p) =>
      val name = si.symbols(p).name
      (types.get(name).fold(si)(t => si.copy(symbols = si.symbols.refine(p, t))), ci.bind(name, p))
    }

  /** A call of a `fn` by name, or of a member whose body is known, recorded; of a builder outside a cycle with the caller: its elements are those of its
    * summary, its parameters equal to the arguments, read in the caller's scope. A call in a prop body too: the callee's
    * table may remove its effects there, which must be shown absent (`spec/properties.md` Rule P4.2).
    */
  def builderCall(s: TyperState, t: Tree, on: Option[Type] = None)(using ctx: Context): TyperState =
    run(s, t, on).fold(s) { (id, args) =>
      val fits = !s.known.reaches(id, ctx.caller)
      lazy val now = s.types.boundOf(id).flatMap(summaryOf(s, id, _))
      val taken = Option.when(fits)(s.known.summaries.get(id).orElse(now)).flatten
      val table = Option.when(fits)(s.known.tables.get(id).orElse(s.tables.get(id))).flatten
      val noted = s.copy(
        calls = s.calls + (ctx.caller -> id),
        consulted = if fits then s.consulted + Took(ctx.caller, id, taken, table) else s.consulted,
        known = taken.fold(s.known)(sm => s.known.copy(summaries = s.known.summaries + (id -> sm)))
      )
      val site = table.map(EffectTables.Call(t.span, _, args))
      val called = if fits then EffectTables.call(noted, t.span, site) else noted
      ReadTables.call(called, t, site)
      has(called, t, taken.map(_ => Elem(t, ctx, args, Some(id))))
    }

  /** The `fn` call `t` names, if it calls one by name. */
  private[typer] def callee(s: TyperState, t: Trees.Apply)(using ctx: Context): Option[SymbolId] = t.fn match
    case Trees.Ident(n, _) => ctx.lookup(n).filter(s.symbols(_).kind == SymKind.Fn)
    case _                 => None

  /** Call `t` establishes the refinements of each parameter of the `fn` it names, or of the function type of the
    * parameter it names, on its argument: the static prover proves them from what the caller knows, or the call is
    * `E107` (Rule E3.6.e).
    */
  def established(s: TyperState, t: Trees.Apply)(using ctx: Context): TyperState =
    val named = t.fn match
      case Trees.Ident(n, _) => ctx.lookup(n)
      case _                 => None
    val args = passed(named.toList.flatMap(valueParams(s, _)), t.args)
    if ctx.erased then s
    else
      args.foldLeft(s) { case (si, (p, a, _)) =>
        establish(
          si,
          Met(s.symbols.refinementsOf(p).filterNot(TypeParamRefinements.stands(s, _, args, a)), args),
          s.symbols(p).info,
          a,
          t.span
        )
      }

  private[typer] def isLiteral(t: Tree): Boolean = Trees.bare(t) match
    case _: Trees.IntLit => true
    case _               => false

  private[typer] def nonzeroLiteral(t: Tree): Boolean = Trees.bare(t) match
    case Trees.IntLit(k, _) => k != 0
    case _                  => false

  private[typer] def conjuncts(t: Tree): List[Tree] = t match
    case Trees.BinOp(Trees.BinOperator.And, a, b, _) => conjuncts(a) ++ conjuncts(b)
    case _                                           => List(t)

  /** In a prop body, a call by name, or of a capability's member, whose arguments are bindings, field reads, integer
    * literals or such calls: the same value wherever it is written at one type, since no effect but an arithmetic one,
    * which aborts, reaches a prop body (`spec/properties.md` Rule P4.2) *(author's choice)*. `called` names a `fn`,
    * `member` a member and `path` a binding or a field read.
    */
  private[typer] def callName(
      s: TyperState,
      t: Tree,
      called: String => Option[String],
      member: SymbolId => String,
      path: Tree => Option[String]
  ): Option[String] =
    def arg(a: Tree): Option[String] = a match
      case IntLiteral(v) => Some(v.toString)
      case _             => path(a).orElse(callName(s, a, called, member, path))
    def args(as: List[Tree]): Option[String] =
      val named = as.map(arg)
      Option.when(named.forall(_.isDefined))(named.flatten.mkString("(", ",", ")"))
    val callee = t match
      case Trees.Apply(Trees.Ident(f, _), as, _) => called(f).zip(args(as))
      case m @ Trees.MethodCall(recv, _, as, _)  =>
        val of = s.types.resolution(m).collect { case Resolution.CapMember(_, id) => member(id) }
        of.zip(arg(recv)).map((n, r) => s"$r.$n").zip(args(as.getOrElse(Nil)))
      case _ => None
    callee.zip(s.typeOf(t)).map { case ((f, a), ty) => s"$f$a:${s.symbols.render(ty)}" }

  /** Whether `t` calls nothing but functions and members without an effect besides the arithmetic ones, which abort, and
    * `Diverge`: where it gives a value at all, it gives the same again.
    */
  private[typer] def repeats(s: TyperState, t: Tree): Boolean =
    Trees.subtrees(t).forall {
      case Trees.Apply(f, _, _) => s.typeOf(f).exists(!Unfolding.loud(s, _))
      case m: Trees.MethodCall  => s.types.resolution(m).exists {
          case Resolution.CapMember(_, id) => !Unfolding.loud(s, s.symbols(id).info)
          case _: Resolution.Field         => true
          case _                           => false
        }
      case _ => true
    }

  /** The body `body` of `fn` `id` establishes the refinements of its result on each value it returns, or that value is
    * `E107`.
    */
  def returns(s: TyperState, id: SymbolId, body: Tree)(using ctx: Context): TyperState =
    s.symbols(id).info match
      case Type.ArrowType(_, ret, _) => returning(s, Met(s.symbols.refinementsOf(id), Nil), ret, body)
      case _                         => s

  /** Each value of type `ret` that `body` returns has the refinements of `met`. */
  private[typer] def returning(s: TyperState, met: Met, ret: Type, body: Tree)(using ctx: Context): TyperState =
    returns(s, body).foldLeft(s)((si, e) =>
      establish(si, met, ret, e, e.span)(using si.contextOf(e).getOrElse(ctx))
    )

  /** `arg`, of type `ty`, has the refinements of `m` in the code at `at`, or is `E107`. Where nothing else proves them,
    * the proof may take what one of a read may ([[read]]): the size of what the built-in array's `tabulate` builds and
    * the positions it passes among it, if those calls are the built-in array's ([[onArrays]]).
    */
  private[typer] def establish(s: TyperState, met: Met, ty: Type, arg: Tree, at: Span, receiver: Option[Tree] = None)(
      using Context
  ): TyperState =
    val (elements, own) = met.refinements.partition(_.elements)
    val before = Elements.establish(s, met.copy(refinements = elements), arg)
    val itself = met.copy(refinements = own)
    UnfoldResults.established(before, itself, ty, arg, at, valued(before, itself, ty, arg, at, receiver))

  def named(s: TyperState, m: Met): String = s"refinement ${m.refinements.map(s.symbols.render).mkString(" + ")}"

  /** [[establish]] for the refinements of the value itself. */
  private def valued(s: TyperState, m: Met, ty: Type, arg: Tree, at: Span, receiver: Option[Tree])(using
      ctx: Context
  ): TyperState =
    val on = s"${named(s, m)} on ${s.symbols.render(ty)}"
    val bySize = m.refinements.forall(Refinements.sized(s, _).nonEmpty)
    val number = TypeParamRefinements.number(s, ty, arg)
    def asked(arrays: Boolean) =
      val g = RangeGoal(s, ctx, at, arrays = arrays, receiver = receiver.filter(_ => arrays))
      val self = g.operand(arg, ctx.local)
      val claims = self match
        case Invariants.Value.Unknown if !bySize => Left(unread)
        case _: Invariants.Value.Num if !number  => Left(unread)
        case _                                   => g.claim(m, self, Some(arg -> ctx.local))
      val found = claims.map { cs =>
        g.assumeFacts()
        val goal = cs.reduce(Formula.And(_, _))
        if arrays then g.placing(g.decide(goal, "E107"))(_._1.proved) else g.decide(goal, "E107")
      }
      (found, self, g.onCalls)
    if m.refinements.isEmpty then s
    else
      val plain = asked(false)
      lazy val more = asked(true)
      val (found, self, calls) = if proved(plain._1) then plain.copy(_3 = Nil) else more
      val why = found match
        case Left(reason)                          => Some(reason -> Nil)
        case Right((Result.Proved(_), _))          => None
        case Right((Result.Refuted(vs, _, _), ob)) => Some(counterexample(vs, self) -> ob.hypotheses)
        case Right((Result.Open(reason, _), ob))   => Some(openReason(s, reason) -> ob.hypotheses)
      why.fold(onArrays(s, calls, arg.span, on)) { (w, used) =>
        val hint = s"${Refinements.knownHere(used)}test the argument with an `if` whose condition the prover reads"
        unproved(s, arg.span, s"$on is not proved here: $w", Some(hint))
      }

  private val unread = "an argument is not an integer the prover reads"

  private def proved(found: Either[String, (Result, Obligation)]): Boolean = found.exists(_._1.proved)

  /** `E107` at `at` where one of `calls`, which the proof of `on` took for the built-in array's, is not one. */
  private[typer] def onArrays(s: TyperState, calls: List[Tree], at: Span, on: String): TyperState =
    if calls.forall(OpenTypes.of(s, _).exists(t => isArray(s, t) || isOwn(s, t, "Raster"))) then s
    else
      val message = s"$on is not proved here: the proof takes a value for the built-in array"
      unproved(s, at, message, Some("write the type `Array of …` where the value is"))

  /** Why a goal is open, as a diagnostic says it: the budget where it ran out. */
  private[typer] def openReason(s: TyperState, reason: String): String =
    if reason == Prover.exhausted then s"not proved within the budget of ${s.goals.budget} steps" else reason

  /** The value of the argument in the prover's countermodel, where it gives one. */
  private def counterexample(values: Map[String, BigInt], arg: Invariants.Value): String = arg match
    case Invariants.Value.Num(t) =>
      Obligation.evalTerm(t, values).fold("refuted")(v => s"counterexample: the argument may be $v")
    case Invariants.Value.Data(_, fields, _) => Invariants.counterexample(values, fields)
    case _                                   => "refuted"

  /** `E107` (or `code`) at `span`, counted apart from the errors that make a candidate member wrong
    * ([[TyperState.typeErrors]]).
    */
  private[typer] def unproved(
      s: TyperState,
      span: Span,
      message: String,
      hint: Option[String] = None,
      code: DiagCode = DiagCode.E107
  ): TyperState =
    val reported = s.error(code, span, message, hint)
    reported.copy(unproved = reported.unproved + reported.errors - s.errors)

  /** Where constructor call `t` meets what its caller knows (`spec/properties.md` Rule P3.2.a): its arguments read as
    * values, each an integer term, a `bool` formula, the size of an array, or unknown, and `claim` of them, an
    * obligation whose variables and premises join the caller's, proved there from the conditions, refinements and
    * elements in scope, under the package's budget and recorded as `E111`. The result, the obligation given to the
    * prover and what `claim` gave beside its obligation; `Left` where the claim is outside the fragment. Where an
    * argument is an array, the sizes of what `tabulate` and `set` build are known if each such call is one of the
    * built-in array.
    */
  def siteKnows[A](s: TyperState, t: Trees.StaticCall)(
      claim: List[Invariants.Value] => Either[String, (Obligation, A)]
  )(using ctx: Context): Either[String, (Result, Obligation, A)] =
    val args = t.args.getOrElse(Nil)
    def asked(arrays: Boolean) =
      val g = RangeGoal(s, ctx, t.span, arrays = arrays)
      val found = claim(args.map(g.value(_, ctx.local))).map { (claimed, a) =>
        val goal = g.adopted(claimed)
        g.assumeFacts()
        val (r, ob) = g.decide(goal, "E111")
        (r, ob, a)
      }
      Option.when(g.reliedOn.forall(s.typeOf(_).exists(isArray(s, _))))(found)
    val arrays = args.exists(s.typeOf(_).exists(isArray(s, _)))
    Option.when(arrays)(asked(true)).flatten.orElse(asked(false)).get

  /** `id`, a `fn` or a parameter, named at `span`: one with a refined parameter is named only as the function of a call,
    * where the call establishes the refinement, or passed for a parameter whose function type states as much
    * ([[Callbacks.handed]]); named as another value, its calls would not (`E107`).
    */
  def reference(s: TyperState, id: SymbolId, span: Span)(using ctx: Context): TyperState =
    if ctx.callee.contains(span) then s
    else
      val named = LocalCalls.named(s, id)
      valueParams(s, id).find(s.symbols.refinementsOf(_).nonEmpty && !ctx.erased).fold(named)(p =>
        Callbacks.handed(named, id, span).getOrElse(usedAsValue(named, p, id, span))
      )

  /** `E107` at `span`, where `id`, whose parameter `p` has a refinement, is a value. */
  private[typer] def usedAsValue(s: TyperState, p: SymbolId, id: SymbolId, span: Span): TyperState =
    val rs = s.symbols.refinementsOf(p).map(s.symbols.render).mkString(" + ")
    val name = s.symbols(id).name
    val msg = s"refinement $rs on parameter ${s.symbols(p).name} of $name is not proved here: " +
      s"$name is used as a value, and a refinement is established only at a call by name"
    unproved(s, span, msg)

  /** What round `s` of the code `tree` learnt: the summary of each builder a body calls, the calls, the effect summary
    * tables and the rest of [[BuilderFacts]].
    */
  def facts(s: TyperState, tree: Tree): BuilderFacts =
    val summaries = s.calls.map(_._2).flatMap(id => s.types.boundOf(id).flatMap(summaryOf(s, id, _)).map(id -> _))
    BuilderFacts(
      summaries.toMap,
      s.calls,
      s.tables,
      s.steady,
      s.ownSizes,
      unfoldBounds = UnfoldBounds(s, tree).found,
      locals = LocalCalls.found(s)
    )

  /** The result of `fn` `id` whose body is `body`, as a term over its parameters ([[EffectTables.found]]). */
  def result(s: TyperState, body: Tree)(using ctx: Context): Option[Returned] =
    RangeGoal(s, ctx, body.span).result(body)

  /** The variables of `fn`'s integer parameters, as its range goals name them. */
  def paramVars(s: TyperState, fn: SymbolId): Map[SymbolId, String] =
    RangeGoal(s, Context(Map.empty, Map.empty, fn), Span.NoSpan).paramVars(valueParams(s, fn))

  /** Entry `e`, which removes `effect`, of the callee's table at `call` ([[RangeGoal.taken]]): `None` where the caller
    * proves it, else the entry left over the caller's variables (with a parameter free, where its argument is not a
    * term).
    */
  def instance(s: TyperState, call: EffectTables.Call, e: Obligation, effect: String)(using
      ctx: Context
  ): Option[Obligation] =
    val g = RangeGoal(s, ctx, call.at, callee = true)
    g.left(g.taken(call, e)._1, effect)

  private def summaryOf(s: TyperState, id: SymbolId, e: Elem): Option[Summary] =
    RangeGoal(s, e.at, e.head.span).summary(e, valueParams(s, id))

  /** The size of the array, or the sides of the grid, that `fn` returns, whose body is `body`, by name ([[sizeOf]],
    * [[sides]]): each a term over its parameters and their sizes and sides.
    */
  def resultSizes(s: TyperState, fn: SymbolId, body: Tree)(using ctx: Context): List[(String, Returned)] =
    s.symbols(fn).info match
      case Type.ArrowType(_, _: Type.PrimType, _) => Nil
      case Type.ArrowType(_, ret, _)              =>
        measuresOf(s, ret).flatMap(m =>
          RangeGoal(s, ctx, body.span, arrays = true).resultSize(body, ret, m).map(m -> _)
        )
      case _ => Nil

  /** The variable of binding `id` in a goal and in a table. */
  private[typer] def spelled(s: TyperState, id: SymbolId): String = s"${s.symbols(id).name}#${id.toInt}"

  private[fixed] def valueParams(s: TyperState, fn: SymbolId): List[SymbolId] =
    s.symbols.membersOf(fn).filter(_.kind == SymKind.ValueParam).map(_.id).toList

  private[typer] def bounded(n: String): Option[VarType] = VarType.integer(n)

  private def effect(s: TyperState, name: String): Option[EffectBound] =
    s.symbols.prelude.get(name).map(EffectBound(_, Nil))

  /** Perform `Overflow` if `overflow`, `DivideByZero` if `zero`, at `t`, and record those checks. */
  private def perform(s: TyperState, t: Tree, overflow: Boolean, zero: Boolean): TyperState =
    val fx = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, n) => n }.flatMap(effect(s, _))
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(overflow, zero)))
    Effects.perform(recorded, EffectRow(fx), t.span)

  /** `s` after the `Rounding` of operation or literal `t`, on a type that may not have its exact value: not of `%` or a
    * negation, which every such type has (`spec/effects.md` Rule E3.6.k), nor in a prop body.
    */
  private def rounded(s: TyperState, t: Tree)(using ctx: Context): TyperState = t match
    case Trees.BinOp(Trees.BinOperator.Mod, _, _, _)         => s
    case _: Trees.UnaryOp if MemberBodies.literal(t).isEmpty => s
    case _ if ctx.erased                                     => s
    case _ => Effects.perform(s, EffectRow(effect(s, "Rounding").toList), t.span)

  /** [[exact]] of a typed call `t` of the member that `origin` names, if it names one. */
  def exactly(typed: (TyperState, Type), t: Tree, on: Type, origin: Resolution)(using Context): (TyperState, Type) =
    origin match
      case Resolution.CapMember(_, m) => (exact(typed._1, t, on, typed._1.symbols(m)), typed._2)
      case _                          => typed

  /** `s` without the `Rounding` of `t`, a call of a prelude member on the primitive type `on` whose result every such
    * value has: all of an integer type's, and a conversion to a float type whose significand holds each value, or this
    * one, which the prover shows ([[held]]).
    */
  private def exact(s: TyperState, t: Tree, on: Type, member: Denotation)(using Context): TyperState =
    def done = dropped(s, t.span, List("Rounding"))
    def most(float: String) = BigInt(1) << (if float == "f32" then 24 else 53)
    (s.unifier.resolve(on), s.symbols.preludeName(member.owner), t) match
      case (Type.PrimType(n), "ToFloat", m: Trees.MethodCall) =>
        val to = member.name.stripPrefix("to").toLowerCase
        if n == "f32" || n == to || bounded(n).exists(_.hi <= most(to)) then done
        else if bounded(n).isDefined then held(s, t, m.receiver, most(to))
        else s
      case (Type.PrimType(n @ ("f32" | "f64")), "FromInteger", c: Trees.MemberCall) =>
        c.args.toList.flatten.headOption.fold(s)(held(dropped(s, t.span, List("Overflow")), t, _, most(n)))
      case (Type.PrimType(n), _, _) if bounded(n).isDefined => done
      case _                                                => s

  /** `t`, the conversion of integer `n` to a type that has every integer from `-most` to `most`: the goal that `n` is
    * one, whose proof removes `Rounding`.
    */
  private def held(s: TyperState, t: Tree, n: Tree, most: BigInt)(using ctx: Context): TyperState =
    val g = RangeGoal(s, ctx, t.span)
    val goal = g.term(n, ctx.local).map(v =>
      Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(-most)), Formula.Cmp(CmpOp.Le, v, Term.Const(most)))
    )
    g.assumeFacts()
    goal.filterNot(_ => ctx.erased).zip(effect(s, "Rounding")).fold(s) { (fits, e) =>
      g.left(fits, "Rounding").fold(dropped(s, t.span, List("Rounding")))(ob =>
        EffectTables.enter(s, t.span, e.sym, List(ob))
      )
    }

  private def isArith(op: Trees.BinOperator): Boolean =
    import Trees.BinOperator.*
    op == Add || op == Sub || op == Mul || op == Div || op == Mod

  private def constant(s: TyperState, t: Tree)(using ctx: Context): Boolean = t match
    case _: Trees.IntLit                              => true
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => constant(s, a)
    case Trees.Ascribed(a, _, _)                      => constant(s, a)
    case Trees.BinOp(op, a, b, _) if isArith(op)      => constant(s, a) && constant(s, b)
    case Trees.Ident(n, _)                            => ctx.lookup(n).exists(id => s.constants.contains(id.toInt))
    case _                                            => false

  /** The mathematical value of constant `t`, or why it has none. */
  private def value(s: TyperState, t: Tree)(using ctx: Context): Either[String, BigInt] =
    import Trees.BinOperator.*
    t match
      case Trees.IntLit(v, _)                           => Right(v)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => value(s, a).map(-_)
      case Trees.Ascribed(a, _, _)                      => value(s, a)
      case Trees.Ident(n, _)                            =>
        ctx.lookup(n).flatMap(id => s.constants.get(id.toInt)).toRight(s"$n is not a constant")
      case Trees.BinOp(op, a, b, _) =>
        for
          x <- value(s, a)
          y <- value(s, b)
          v <- op match
            case Add                 => Right(x + y)
            case Sub                 => Right(x - y)
            case Mul                 => Right(x * y)
            case Div | Mod if y == 0 => Left("division by zero")
            case Div                 => Right(x / y)
            case _                   => Right(x % y)
        yield v
      case _ => Left("not a constant")

  /** The division whose quotient decides whether constant remainder `t` overflows: `MIN % -1` does (Rule E3.6.b). */
  private def quotient(t: Tree): Option[Tree] = t match
    case Trees.BinOp(Trees.BinOperator.Mod, a, b, at) => Some(Trees.BinOp(Trees.BinOperator.Div, a, b, at))
    case _                                            => None

  /** A constant operation: no effect, no check; its value is checked against its type at the end. */
  private def folded(s: TyperState, t: Tree)(using Context): TyperState =
    val operands = t match
      case Trees.BinOp(_, a, b, _) => List(a, b)
      case Trees.UnaryOp(_, a, _)  => List(a)
      case _                       => Nil
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(false, false)))
    if MemberBodies.literal(t).isDefined || operands.exists(value(s, _).isLeft) then recorded
    else recorded.copy(folded = (t, value(s, quotient(t).getOrElse(t))) :: recorded.folded)

  /** Rule E3.6.d, item 2: whether the range goals of `t` at type `vt` are proved, the one of
    * `Overflow` and the one of `DivideByZero`, and the entry of each goal not proved, by effect
    * ([[EffectTables]]).
    */
  private def decide(s: TyperState, t: Tree, vt: VarType)(using
      ctx: Context
  ): (Boolean, Boolean, List[(String, Obligation)]) =
    val g = RangeGoal(s, ctx, t.span)
    val (overflow, zero) = goals(g, t, vt)
    g.assumeFacts()
    val (o, z) = (overflow.map(g.left(_, "Overflow")), zero.map(g.left(_, "DivideByZero")))
    (
      o.contains(None),
      z.contains(None),
      List("Overflow" -> o.flatten, "DivideByZero" -> z.flatten).collect {
        case (e, Some(ob)) => e -> ob
      }
    )

  /** What the prover finds of the `Overflow` goal of `t`, a `+`, `-`, `*` or a conversion, left as `plain` by [[decide]], with the
    * premises of a read ([[read]]): a proof removes the check and not the effect (Rule E3.6.e.6). The prelude's
    * operations keep their checks.
    */
  private def unneeded(s: TyperState, t: Tree, vt: VarType, plain: Obligation)(using ctx: Context): Option[ReadGoal] =
    import Trees.BinOperator.*
    t match
      case Trees.BinOp(Add | Sub | Mul, _, _, _) | _: Trees.MethodCall if !s.inPrelude =>
        val g = RangeGoal(s, ctx, t.span, arrays = true)
        goals(g, t, vt)._1.map(g.fits(_, Some(plain)))
      case _ => None

  /** The range goals of `t` at type `vt` in `g`: the one of `Overflow` and the one of `DivideByZero`. */
  private def goals(g: RangeGoal, t: Tree, vt: VarType)(using ctx: Context): (Option[Formula], Option[Formula]) =
    import Trees.BinOperator.*
    def inRange(v: Term) = Conditions.inRange(v, vt)
    t match
      case Trees.BinOp(op, a, b, _) =>
        val (x, y) = (g.term(a, ctx.local), g.term(b, ctx.local))
        val both = x.zip(y)
        op match
          case Add => (both.map((p, q) => inRange(Term.Add(p, q))), None)
          case Sub => (both.map((p, q) => inRange(Term.Sub(p, q))), None)
          case Mul => (both.map((p, q) => inRange(Term.Mul(p, q))), None)
          case _   =>
            val notMinByMinusOne = both.map((p, q) =>
              Formula.Or(Formula.Cmp(CmpOp.Neq, p, Term.Const(vt.lo)), Formula.Cmp(CmpOp.Neq, q, Term.Const(-1)))
            )
            (
              if vt.lo < 0 then notMinByMinusOne else Some(Formula.Lit(true)),
              y.map(Formula.Cmp(CmpOp.Neq, _, RangeGoal.zeroC))
            )
      case Trees.UnaryOp(_, a, _) =>
        val opnd = g.term(a, ctx.local)
        (
          opnd.map(p =>
            if vt.lo < 0 then Formula.Cmp(CmpOp.Neq, p, Term.Const(vt.lo))
            else Formula.Cmp(CmpOp.Eq, p, RangeGoal.zeroC)
          ),
          None
        )
      case Trees.MethodCall(a, _, _, _) => (g.term(a, ctx.local).map(inRange), None)
      case _                            => (None, None)

  /** Whether the path at `at`, with the conditions and facts `ctx` holds, is excluded by the
    * facts-lane props `accepted` allows (`spec/properties.md` Rules P7.8, P9.2). Used by the
    * backend's internal may-panic analysis; the result is `false` where nothing contradicts the
    * path or where the prover does not prove its negation.
    */
  def pathUnreachable(
      unit: Program,
      s: TyperState,
      ctx: Context,
      at: Span,
      accepted: Span => Boolean
  ): Boolean =
    unreachable(RangeGoal(s, ctx, at, accepted)).exists { ob =>
      (if ob.vars.isEmpty then closed(ob.goal) else unit.prover(ob, unit.proverSteps)).proved
    }

  /** The entry of the site at `at` that performs its effect wherever it is reached: that what is known there does not
    * hold. None where no condition is around it, since the rest is true at every call.
    */
  def unreached(s: TyperState, at: Span)(using ctx: Context): List[Obligation] =
    if ctx.facts.isEmpty && ctx.cases.isEmpty then Nil else unreachable(RangeGoal(s, ctx, at)).toList

  /** The entry of a site reached under the premises of `g`, a goal there: their negation, none without a premise. */
  private def unreachable(g: RangeGoal): Option[Obligation] =
    g.assumeFacts()
    g.hyps.reduceOption(Formula.And(_, _)).map(Formula.Not(_)).map { goal =>
      val used = Obligation.mentioned(Obligation(Nil, Nil, goal))
      Obligation(g.vars.toList.filter((n, _) => used(n)), Nil, goal)
    }

  /** A goal without a variable, evaluated. */
  private[typer] def closed(goal: Formula): Result = Obligation.evalFormula(goal, Map.empty) match
    case Some(true)  => Result.Proved(0)
    case Some(false) => Result.Refuted(Map.empty, 0)
    case None        => Result.Open("an operation without a value", 0)
