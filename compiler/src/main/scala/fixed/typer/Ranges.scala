package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, EffectBound, EffectRow, Elem, SymKind, SymbolId, Type, render}
import fixed.prover.{CmpOp, Formula, Obligation, Products, Prover, Result, Term, VarType}
import fixed.util.{DiagCode, Span}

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
  private val f64 = Type.PrimType("f64")
  private val floatTypes = Set[Type](f64, Type.PrimType("f32"))

  /** Operation `t` on operands of type `ty`. One whose type is still a variable is noted, and
    * performs nothing where the round before solved that type to `f32` or `f64` ([[floats]]).
    */
  def operation(s: TyperState, t: Tree, ty: Type)(using ctx: Context): TyperState =
    s.unifier.resolve(ty) match
      case v: Type.TypeVar =>
        val noted = s.copy(openOps = (t.span, ty) :: s.openOps)
        if s.lateFloats(t.span) then noted else decided(noted, t, v)
      case r => decided(s, t, r)

  /** The operations of round `s` whose type, a variable when they were typed, is `f32` or `f64` once
    * the round's types are solved and defaulted: the next round types them as float operations.
    */
  def floats(s: TyperState): Set[Span] =
    val (float, other) = s.openOps.partition((_, ty) => floatTypes(s.unifier.zonk(ty)))
    float.map(_._1).toSet -- other.map(_._1)

  private def decided(s: TyperState, t: Tree, resolved: Type)(using ctx: Context): TyperState =
    val div = t match
      case Trees.BinOp(Trees.BinOperator.Div | Trees.BinOperator.Mod, _, _, _) => true
      case _                                                                   => false
    resolved match
      case Type.PrimType(n) =>
        bounded(n).fold(s) { vt =>
          if constant(s, t) then folded(s, t, unsolved = false)
          else
            val (overflow, zero, left) = decide(s, t, vt, None)
            left.foldLeft(kept(s, t, resolved, Resolution.Arith(!overflow, div && !zero))) { case (si, (e, ob)) =>
              effect(si, e).fold(si)(b => EffectTables.enter(si, t.span, b.sym, List(ob)))
            }
        }
      case Type.NeverType                                               => s
      case Type.TypeVar(id) if s.unifier.defaults.get(id).contains(f64) => s
      case Type.TypeVar(_) if constant(s, t)                            => folded(s, t, unsolved = true)
      case Type.TypeVar(id) if s.unifier.numericVars(id)                => unsolved(s, t, id, div)
      case _ => kept(s, t, resolved, Resolution.Arith(true, div))

  /** The `checks` of operation `t` on `ty` that no rule removed: performed in code that runs; in a prop body, which
    * never runs, `E103` (`spec/properties.md` Rule P4.2).
    */
  private def kept(s: TyperState, t: Tree, ty: Type, checks: Resolution.Arith)(using ctx: Context): TyperState =
    if !ctx.erased then perform(s, t, checks.overflow, checks.zero)
    else if checks.overflow || checks.zero then PropTyper.unprovedArithmetic(s, t, ty, checks)
    else s

  /** An operation whose type is a literal's variable not solved yet: a goal is removed only where it
    * holds at every bounded integer type the variable may take ([[settle]] covers the others).
    */
  private def unsolved(s: TyperState, t: Tree, id: Int, div: Boolean)(using ctx: Context): TyperState =
    val proved = VarType.values.toList.filter(_ != VarType.Bool).map(decide(s, t, _, Some(id)))
    val (overflow, zero) = (proved.forall(_._1), div && proved.forall(_._2))
    val left = kept(s, t, s.unifier.defaults.getOrElse(id, Type.TypeVar(id)), Resolution.Arith(!overflow, div && !zero))
    if overflow || zero then deferred(left, t, div) else left

  /** Operation `t`, which divides or not, whose effects were removed while its type was a literal's variable: [[settle]]
    * checks it again once types are solved, as code or, in a prop body, as a prop's operation.
    */
  private def deferred(s: TyperState, t: Tree, div: Boolean)(using ctx: Context): TyperState =
    if ctx.erased then s.copy(propOps = (t, div) :: s.propOps) else s.copy(assumed = (t, div) :: s.assumed)

  /** An integer literal of a type parameter's type reaches it through `fromI64` (Rule E3.6.c, item 2);
    * one whose type is not known yet is [[settle]]d. In a prop body it performs nothing: that it fits is a condition
    * of the prop (`spec/properties.md` Rule P4.2).
    */
  def literal(s: TyperState, lit: Tree, t: Type)(using ctx: Context): TyperState =
    s.unifier.resolve(t) match
      case _ if ctx.erased         => s
      case Type.TypeVar(_)         => s.copy(assumed = (lit, false) :: s.assumed)
      case r if !requirement(s, r) => s
      case _                       => perform(s, lit, true, false)

  /** Whether an operation or a literal at `t` performs the requirement's row: at a type parameter or a capability, and at
    * a program's data type that satisfies `Numeric`, whose members the operation runs.
    */
  private def requirement(s: TyperState, t: Type): Boolean = Members.abstractType(s, t) || Members.numericData(s, t)

  /** Once types are solved and before rows are checked: an operation or literal decided before its
    * type was known whose type is a type parameter or a capability performs the requirement's row
    * (Rule E3.6.c) after all, in the innermost body whose row is checked; the tables of the `fn`s around it
    * ([[EffectTables]]), found before, have no entry for it, so their effects are never removable. Such an operation
    * of a prop body is `E103` ([[PropTyper.unprovedArithmetic]]).
    */
  def settle(s: TyperState): TyperState =
    val props = s.propOps.foldLeft(s) { case (si, (t, div)) =>
      si.typeOf(t).filter(requirement(si, _)).fold(si) { ty =>
        PropTyper.unprovedArithmetic(si, t, ty, Resolution.Arith(true, div))
      }
    }
    s.assumed.foldLeft(props) { case (si, (t, div)) =>
      val generic = si.typeOf(t).exists(requirement(si, _))
      val within = si.rowChecks.filter(_.span.encloses(t.span)).minByOption(_.span.length)
      within.filter(_ => generic).fold(si) { c =>
        val fx = (effect(si, "Overflow").toList ++ effect(si, "DivideByZero").filter(_ => div)).map(_ -> t.span)
        val updated = c.copy(performed = fx ++ c.performed)
        si.copy(
          types = si.types.resolved(t, Resolution.Arith(true, div)),
          rowChecks = si.rowChecks.map(r => if r eq c then updated else r),
          tables = EffectTables.unstated(si, t.span, fx.map(_._1.sym))
        )
      }
    }

  /** Member call `t` on a receiver of type `recv` performs its requirement's row,
    * less what the type's member performs (Rule E3.6.c, item 1): `Numeric`'s members on `f32` and
    * `f64` nothing, `div` and `rem` on an unsigned type no `Overflow`; and a `List`'s `length`, which
    * the backend runs as the generated member (Rule E3.6.g), nothing. A receiver whose type is still a
    * variable is noted as [[operation]] notes one, and has the row of a float's member where the
    * round before solved it to a float.
    */
  def member(s: TyperState, member: SymbolId, recv: Type, t: Trees.MethodCall)(using Context): TyperState =
    recv match
      case Type.TypeVar(_) =>
        val solved = if s.lateFloats(t.span) then f64 else recv
        memberRow(s.copy(openOps = (t.span, recv) :: s.openOps), member, solved, t)
      case _ => asOperator(memberRow(s, member, recv, t), member, recv, t)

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
          val (overflow, zero, _) = decide(s, op, vt, None)
          val gone = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, e) => e }
          dropped(s, t.span, gone)
        }
      case _ => s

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
  private def dropped(s: TyperState, at: Span, names: List[String]): TyperState =
    val gone = names.flatMap(s.symbols.prelude.get)
    if gone.isEmpty then s else s.copy(row = s.row.filterNot((e, sp) => sp == at && gone.contains(e.sym)))

  /** The row of `t`, a call of capability member `member` (by its own name, whatever name the call uses). */
  private def memberRow(s: TyperState, member: SymbolId, recv: Type, t: Trees.MethodCall): TyperState =
    val name = s.symbols(member).name
    val free = (s.symbols.preludeName(s.symbols(member).owner), recv) match
      case ("Numeric", Type.PrimType("f32" | "f64")) => List("Overflow", "DivideByZero")
      case ("Numeric", Type.PrimType(u)) if u.startsWith("u") && Set("div", "rem")(name) => List("Overflow")
      case ("Sequencing", _) if isList(s, recv) && name == "length"                      =>
        List("Overflow")
      case _ => Nil
    dropped(s, t.span, free)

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
          si.error(DiagCode.T025, t.span, s"constant arithmetic does not fit ${vt.spelling}: the result is $v")
        case (Some(_), Left(why)) => si.error(DiagCode.T025, t.span, s"constant arithmetic: $why")
        case _                    => si
    }

  /** Whether `t` is a `List`. */
  private def isList(s: TyperState, t: Type): Boolean = t match
    case Type.TypeRef(d, _) => s.symbols.prelude.get("List").contains(d)
    case _                  => false

  /** The prelude capability and the member `origin` calls on a receiver of type `recv`, if it is a
    * `List`.
    */
  private def listMember(s: TyperState, recv: Type, origin: Resolution): Option[(String, String)] =
    origin match
      case Resolution.CapMember(c, m) if isList(s, recv) => Some(s.symbols.preludeName(c) -> s.symbols(m).name)
      case _                                             => None

  /** The lambda of `recv.map(f)` or `recv.fold(init, f)` on a `List`, whose last parameter is an element. */
  private def elementLambda(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall) =
    (listMember(s, recv, origin), t.args) match
      case (Some(("Functor", "map")), Some(List(l @ Trees.LambdaExpr(List(_), _, _))))        => Some(l)
      case (Some(("Folding", "fold")), Some(List(_, l @ Trees.LambdaExpr(List(_, _), _, _)))) => Some(l)
      case _                                                                                  => None

  /** The context of the arguments of call `t`: its lambda takes the receiver's elements. */
  def elementArg(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall)(using ctx: Context): Context =
    elementLambda(s, recv, origin, t).zip(s.types.elementsOf(t.receiver)).fold(ctx)(e =>
      ctx.copy(elementLambda = Some(e))
    )

  /** The context of lambda `t`'s body: its last parameter is an element if [[elementArg]] says so. */
  def lambda(t: Trees.LambdaExpr, inner: Context)(using ctx: Context): Context =
    val known =
      ctx.elementLambda.filter(_._1 eq t).map(_._2).zip(t.params.lastOption.flatMap(p => inner.local.get(p.name)))
    val filled = ctx.filling.filter(_.args.exists(_.lastOption.exists(_ eq t))).toList.flatMap(c =>
      t.params.zip(c.args.toList.flatten.init).flatMap((p, n) => inner.local.get(p.name).map((_, n, c, ctx.local)))
    )
    known.fold(inner)((e, p) => inner.copy(elements = (p, e, ctx.local) :: inner.elements))
      .copy(filled = filled ++ inner.filled)

  /** The context of the arguments of static call `t` of a member of `owner`: the lambda of `Updating.tabulate(n, f)`
    * takes the positions below `n`, that of `Grid.tabulate(w, h, f)` the columns below `w` and the rows below `h`.
    */
  def filling(s: TyperState, owner: SymbolId, t: Trees.StaticCall)(using ctx: Context): Context =
    val tabulate = t.method == "tabulate" && Set("Updating", "Grid")(s.symbols.preludeName(owner))
    s.types.recordTabulate(t, tabulate)
    if tabulate then ctx.copy(filling = Some(t)) else ctx

  /** `let (x, y) = (a, b)`: each binder equals its component's term, as the binder of a plain `let` its
    * initialiser's ([[let]]).
    */
  def components(s: TyperState, let: Trees.LetExpr, bound: Context)(using ctx: Context): TyperState =
    (let.pattern, let.init) match
      case (Trees.TuplePat(ps, _), Trees.TupleExpr(es, _)) if ps.size == es.size =>
        s.copy(lets = s.lets ++ ps.zip(es).flatMap {
          case (Trees.BinderPat(n, _), e) => bound.lookup(n).map(_ -> (e -> ctx.local))
          case _                          => None
        })
      case _ => s

  /** `t`, a call of capability member `member`: for `a.at(i)` with `a` a binding, whether the prover shows
    * `0 <= i < a.size()` (`spec/stdlib.md` Rule S4.16.e), and for `g.at(x, y)` on a grid that `x` is below its width
    * and `y` below its height (Rule S4.16.f). The proof may take the size of what the built-in array's
    * `tabulate` and `set` build, and the positions its `tabulate` passes, which nothing proves of a program's own
    * type; so it is recorded with those calls, for the backend to read where every type is known. The row keeps
    * `OutOfBounds`.
    */
  def read(s: TyperState, member: SymbolId, t: Trees.MethodCall)(using ctx: Context): TyperState =
    val bounds = s.symbols.preludeName(s.symbols(member).owner) match
      case "DenseIndexed" => List(sizeOf)
      case "Grid"         => sides
      case _              => Nil
    if s.symbols(member).name == "at" && bounds.nonEmpty && !ctx.erased then
      val g = Goal(s, ctx, None, t.span, arrays = true, branches = true)
      s.types.recordRead(t, g.positionIn(t.receiver, t.args.toList.flatten.zip(bounds)))
    s

  /** What a goal knows of an array, its size, and of a grid, its sides: each a value that never changes, named
    * `a.size()`, `g.width` and `g.height` for the binding or the field `a` or `g`.
    */
  private[typer] val sizeOf = "size()"
  private val sides = List("width", "height")

  /** What a goal knows of a value of type `t`. */
  private def measuresOf(s: TyperState, t: Type): List[String] =
    def grid(t: Type): Boolean = t match
      case Type.CapRef(c, _)  => s.symbols.preludeName(c) == "Grid"
      case Type.TypeRef(d, _) => s.symbols.prelude.get("Raster").contains(d)
      case _                  => false
    if bounds(s, t).exists(grid) then sides else List(sizeOf)

  /** `t`, or the capabilities of the bound it is, its aliases expanded. */
  private def bounds(s: TyperState, t: Type): List[Type] = Members.expandAliases(
    s.symbols,
    s.unifier.resolve(t) match
      case Type.IsBound(bs) => bs
      case other            => List(other)
  )

  /** Whether `t` is the built-in array. */
  private[typer] def isArray(s: TyperState, t: Type): Boolean = s.unifier.resolve(t) match
    case Type.TypeRef(d, _) => s.symbols.prelude.get("Array").contains(d)
    case _                  => false

  /** Entry `ob` for a read of the callee's table at `call`: what the prover finds of it from what the caller knows. */
  def readAt(s: TyperState, call: EffectTables.Call, ob: Obligation)(using ctx: Context): ReadGoal =
    Goal(s, ctx, None, call.at, arrays = true, branches = true).readAt(call, ob)

  /** `recv.map(f)` on a `List` with a lambda: its elements are values of the lambda's body. */
  def mapped(s: TyperState, recv: Type, origin: Resolution, t: Trees.MethodCall): TyperState =
    t.args match
      case Some(List(l: Trees.LambdaExpr)) if listMember(s, recv, origin).contains("Functor" -> "map") =>
        has(s, t, s.types.elementsOf(l))
      case _ => s

  /** `s` where `t`'s elements are `e`, if known. */
  private def has(s: TyperState, t: Tree, e: Option[Elem]): TyperState =
    e.foreach(s.types.withElements(t, _))
    s

  /** The expressions whose value is `b`'s. */
  private def tails(b: Tree): List[Tree] = b match
    case Trees.IfExpr(_, a, c, _)                => tails(a) ++ tails(c)
    case Trees.Block(stmts, _) if stmts.nonEmpty => tails(stmts.last)
    case Trees.MatchExpr(_, cases, _)            => cases.flatMap(c => tails(c.body))
    case other                                   => List(other)

  /** `List.Cons(h, _)`, as a layer an `unfold` step returns, gives the element `h`;
    * `List.unfold(seed, step)` has the elements of the one layer its step's results build.
    */
  def built(s0: TyperState, owner: SymbolId, t: Trees.StaticCall)(using ctx: Context): TyperState =
    val s = Invariants.site(s0, owner, t)
    val byName = EffectTables.arithmetic.exists(s.symbols.prelude.get(_).contains(owner))
    (t.method, t.args) match
      case _ if byName => EffectTables.enter(s, t.span, owner, Goal(s, ctx, None, t.span).unreachable().toList)
      case _ if !s.symbols.prelude.get("List").contains(owner) => s
      case ("Cons", Some(List(h, _)))                          => s.copy(types = s.types.withLayer(t, Elem(h, ctx)))
      case ("unfold", Some(List(_, step: Trees.LambdaExpr)))   => unfoldElements(s, t, step)
      case ("unfoldN", Some(List(_, _, step: Trees.LambdaExpr, Trees.StaticCall(_, "Nil", None | Some(Nil), _)))) =>
        unfoldElements(s, t, step)
      case _ => s

  private def unfoldElements(s: TyperState, t: Tree, step: Trees.LambdaExpr): TyperState =
    val made = tails(step.body).filterNot {
      case Trees.StaticCall(_, "Nil", None | Some(Nil), _) => true
      case r                                               => s.typeOf(r).contains(Type.NeverType)
    }
    has(s, t, made match { case List(r) => s.types.layerOf(r); case _ => None })

  /** A `fn` whose body's value has known elements is a builder: a call gives its parameters. */
  def builder(s: TyperState, id: SymbolId, body: Tree): Unit =
    tails(body) match
      case List(r) => s.types.elementsOf(r).filter(_.args.isEmpty).foreach(s.types.withBound(id, _))
      case _       => ()

  /** A local binding of a list with known elements. */
  def ident(s: TyperState, t: Trees.Ident)(using ctx: Context): TyperState =
    has(s, t, ctx.local.get(t.name).filter(s.symbols(_).kind == SymKind.Local).flatMap(s.types.boundOf))

  /** A call of a `fn` by name, recorded; of a builder outside a cycle with the caller: its elements are those of its
    * summary, its parameters equal to the arguments, read in the caller's scope. A call in a prop body too: the callee's
    * table may remove its effects there, which must be shown absent (`spec/properties.md` Rule P4.2).
    */
  def builderCall(s: TyperState, t: Trees.Apply)(using ctx: Context): TyperState =
    callee(s, t).fold(s) { id =>
      val params = valueParams(s, id)
      val fits = params.size == t.args.size && !s.known.reaches(id, ctx.owner)
      lazy val now = s.types.boundOf(id).flatMap(summaryOf(s, id, _))
      val taken = Option.when(fits)(s.known.summaries.get(id).orElse(now)).flatten
      val table = Option.when(fits)(s.known.tables.get(id).orElse(s.tables.get(id))).flatten
      val args = params.zip(t.args).map((p, a) => (p, a, ctx.local))
      val noted = s.copy(
        calls = s.calls + (ctx.owner -> id),
        consulted = if fits then s.consulted + Took(ctx.owner, id, taken, table) else s.consulted,
        known = taken.fold(s.known)(sm => s.known.copy(summaries = s.known.summaries + (id -> sm)))
      )
      val site = table.map(EffectTables.Call(t.span, _, args))
      val called = EffectTables.call(noted, site)
      ReadTables.call(called, t, site)
      has(called, t, taken.map(_ => Elem(t, ctx, args, Some(id))))
    }

  /** The `fn` call `t` names, if it calls one by name. */
  private def callee(s: TyperState, t: Trees.Apply)(using ctx: Context): Option[SymbolId] = t.fn match
    case Trees.Ident(n, _) => ctx.lookup(n).filter(s.symbols(_).kind == SymKind.Fn)
    case _                 => None

  /** Call `t` establishes the refinement of each refined parameter of the `fn` it names on its argument: the static
    * prover proves it from what the caller knows ([[callerKnows]]), or the call is `E107` (Rule E3.6.e).
    */
  def established(s: TyperState, t: Trees.Apply)(using ctx: Context): TyperState =
    val params = if ctx.erased then Nil else callee(s, t).toList.flatMap(valueParams(s, _))
    params.zip(t.args).foldLeft(s) { case (si, (p, arg)) =>
      val rs = si.symbols.refinementsOf(p)
      if rs.isEmpty then si else establish(si, rs, s.symbols(p).info, arg)
    }

  private def establish(s: TyperState, rs: List[Type.RefinementType], ty: Type, arg: Tree)(using
      ctx: Context
  ): TyperState =
    val known = callerKnows(s, arg.span, List(arg), "E107")(vs =>
      Prover.all(vs.flatMap(v => rs.map(Refinements.claim(s.symbols, _, v))))
        .map(cs => Obligation(Nil, Nil, cs.reduce(Formula.And(_, _))))
    ).map((r, args, ob) => (r, args, ob.hypotheses))
    val why = known match
      case Left(reason)                                  => Some(reason -> Nil)
      case Right((Result.Proved(_), _, _))               => None
      case Right((Result.Refuted(vs, _, _), args, used)) => Some(counterexample(vs, args) -> used)
      case Right((Result.Open(reason, _), _, used))      => Some(openReason(s, reason) -> used)
    why.fold(s) { (w, used) =>
      val rendered = rs.map(s.symbols.render).mkString(" + ")
      val facts = Refinements.knownHere(used)
      val hint = s"${facts}test the argument with an `if` whose condition the prover reads"
      unproved(s, arg.span, s"refinement $rendered on ${s.symbols.render(ty)} is not proved here: $w", Some(hint))
    }

  /** Why a goal is open, as a diagnostic says it: the budget where it ran out. */
  private[typer] def openReason(s: TyperState, reason: String): String =
    if reason == Prover.exhausted then s"not proved within the budget of ${s.goals.budget} steps" else reason

  /** The value of the argument in the prover's countermodel, where it gives one. */
  private def counterexample(values: Map[String, BigInt], args: List[Term]): String =
    args.flatMap(Obligation.evalTerm(_, values)).headOption
      .fold("refuted")(v => s"counterexample: the argument may be $v")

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

  /** The seam where a call meets what its caller knows (a refinement of `E107`, an entry of an effect summary table,
    * [[instance]]): `args`, the caller's expressions, as terms over its bindings, and `claim` of them, an obligation
    * whose variables and premises join the caller's, proved at `site` from the conditions, refinements and elements
    * in scope, under the package's budget and recorded like a range goal of `label`. The result, the terms and the
    * obligation given to the prover; `Left` with the reason where an argument or the claim is outside the fragment.
    */
  def callerKnows(s: TyperState, site: Span, args: List[Tree], label: String)(
      claim: List[Term] => Either[String, Obligation]
  )(using Context): Either[String, (Result, List[Term], Obligation)] =
    known(s, Seam(site, args, label)) { values =>
      val terms = Prover.all(values.map {
        case Invariants.Value.Num(t) => Right(t)
        case _                       => Left("an argument is not an integer the prover reads")
      })
      terms.flatMap(ts => claim(ts).map(_ -> ts))
    }.map((r, ob, terms) => (r, terms, ob))

  /** [[callerKnows]] for the arguments of constructor call `t` (`spec/properties.md` Rule P3.2.a), recorded as `E111`:
    * each an integer term, a `bool` formula, the size of an array, or unknown.
    */
  def siteKnows[A](s: TyperState, t: Trees.StaticCall)(
      claim: List[Invariants.Value] => Either[String, (Obligation, A)]
  )(using Context): Either[String, (Result, Obligation, A)] =
    known(s, Seam(t.span, t.args.getOrElse(Nil), "E111"))(claim)

  /** Where a call meets what its caller knows: the site, the caller's expressions, and the label of the goal. */
  final private case class Seam(site: Span, args: List[Tree], label: String)

  /** [[callerKnows]] over `seam`'s arguments read as values: the result, the obligation given to the prover and what
    * `claim` gave beside its obligation, `Left` where the claim is outside. Where an argument is an array, the sizes of
    * what `tabulate` and `set` build are known if each such call is one of the built-in array.
    */
  private def known[A](s: TyperState, seam: Seam)(
      claim: List[Invariants.Value] => Either[String, (Obligation, A)]
  )(using ctx: Context): Either[String, (Result, Obligation, A)] =
    def asked(arrays: Boolean) =
      val g = Goal(s, ctx, None, seam.site, arrays = arrays)
      val found = claim(seam.args.map(g.value(_, ctx.local))).map { (claimed, a) =>
        val goal = g.adopted(claimed)
        g.assumeFacts()
        val (r, ob) = g.decide(goal, seam.label)
        (r, ob, a)
      }
      Option.when(g.onArrays)(found)
    val arrays = seam.args.exists(s.typeOf(_).exists(isArray(s, _)))
    Option.when(arrays)(asked(true)).flatten.orElse(asked(false)).get

  /** `fn` `id`, named at `span`: one with a refined parameter is named only as the function of a call, where the call
    * establishes the refinement; named as a value, its calls would not (`E107`).
    */
  def reference(s: TyperState, id: SymbolId, span: Span)(using ctx: Context): TyperState =
    if ctx.callee.contains(span) || ctx.erased then s
    else
      valueParams(s, id).find(p => s.symbols.refinementsOf(p).nonEmpty).fold(s) { p =>
        val rs = s.symbols.refinementsOf(p).map(s.symbols.render).mkString(" + ")
        val name = s.symbols(id).name
        val msg = s"refinement $rs on parameter ${s.symbols(p).name} of $name is not proved here: " +
          s"$name is used as a value, and a refinement is established only at a call by name"
        unproved(s, span, msg)
      }

  /** What round `s` learnt: the summary of each builder a body calls, the calls, and the effect summary tables. */
  def facts(s: TyperState): BuilderFacts =
    val summaries = s.calls.map(_._2).flatMap(id => s.types.boundOf(id).flatMap(summaryOf(s, id, _)).map(id -> _))
    BuilderFacts(summaries.toMap, s.calls, s.tables)

  /** The result of `fn` `id` whose body is `body`, as a term over its parameters ([[EffectTables.found]]). */
  def result(s: TyperState, body: Tree)(using ctx: Context): Option[Returned] =
    Goal(s, ctx, None, body.span, branches = true).result(body)

  /** The variables of `fn`'s integer parameters, as its range goals name them. */
  def paramVars(s: TyperState, fn: SymbolId): Map[SymbolId, String] =
    Goal(s, Context(Map.empty, Map.empty, fn), None, Span.NoSpan).paramVars(valueParams(s, fn))

  /** Entry `e`, which removes `effect`, of the callee's table at `call`, its variables renamed apart and its integer
    * parameters equal to their arguments, through [[callerKnows]]: `None` where the caller proves it, else the entry
    * left over the caller's variables (with the parameters free, where an argument is not a term).
    */
  def instance(s: TyperState, call: EffectTables.Call, e: Obligation, effect: String)(using
      ctx: Context
  ): Option[Obligation] =
    val r = (n: String) => s"$n~c"
    val renamed = Obligation(
      e.vars.map((n, vt) => r(n) -> vt),
      e.hypotheses.map(Obligation.renamed(_, r)),
      Obligation.renamed(e.goal, r)
    )
    val declared = e.vars.map(_._1).toSet
    val (ps, as) = call.args.flatMap((q, a, _) => call.table.params.get(q).filter(declared).map(_ -> a)).unzip
    callerKnows(s, call.at, as, effect) { terms =>
      val eqs = ps.zip(terms).map((p, v) => Formula.Cmp(CmpOp.Eq, Term.Var(r(p)), v))
      Right(renamed.copy(hypotheses = eqs ++ renamed.hypotheses))
    } match
      case Right((Result.Proved(_), _, _)) => None
      case Right((_, _, ob))               => Some(ob)
      case Left(_)                         => Some(renamed)

  private def summaryOf(s: TyperState, id: SymbolId, e: Elem): Option[Summary] =
    Goal(s, e.at, None, e.head.span).summary(e, valueParams(s, id))

  /** The size of the array, or the sides of the grid, that `fn` returns, whose body is `body`, by name ([[sizeOf]],
    * [[sides]]): each a term over its parameters and their sizes and sides.
    */
  def resultSizes(s: TyperState, fn: SymbolId, body: Tree)(using ctx: Context): List[(String, Returned)] =
    s.symbols(fn).info match
      case Type.ArrowType(_, ret, _) if !ret.isInstanceOf[Type.PrimType] =>
        measuresOf(s, ret).flatMap(m =>
          Goal(s, ctx, None, body.span, arrays = true, branches = true).resultSize(body, ret, m).map(m -> _)
        )
      case _ => Nil

  /** The variable of binding `id` in a goal and in a table. */
  private[typer] def spelled(s: TyperState, id: SymbolId): String = s"${s.symbols(id).name}#${id.toInt}"

  private[typer] def valueParams(s: TyperState, fn: SymbolId): List[SymbolId] =
    s.symbols.membersOf(fn).filter(_.kind == SymKind.ValueParam).map(_.id).toList

  private def bounded(n: String): Option[VarType] = VarType.integer(n)

  private def effect(s: TyperState, name: String): Option[EffectBound] =
    s.symbols.prelude.get(name).map(EffectBound(_, Nil))

  /** Perform `Overflow` if `overflow`, `DivideByZero` if `zero`, at `t`, and record those checks. */
  private def perform(s: TyperState, t: Tree, overflow: Boolean, zero: Boolean): TyperState =
    val fx = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, n) => n }.flatMap(effect(s, _))
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(overflow, zero)))
    Effects.perform(recorded, EffectRow(fx), t.span)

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

  /** A constant operation: no effect, no check; its value is checked against its type at the end. */
  private def folded(s: TyperState, t: Tree, unsolved: Boolean)(using Context): TyperState =
    val operands = t match
      case Trees.BinOp(_, a, b, _) => List(a, b)
      case Trees.UnaryOp(_, a, _)  => List(a)
      case _                       => Nil
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(false, false)))
    val negatedLiteral = t match
      case Trees.UnaryOp(_, _: Trees.IntLit, _) => true
      case _                                    => false
    val typed = if unsolved then deferred(recorded, t, false) else recorded
    if negatedLiteral || operands.exists(value(s, _).isLeft) then typed
    else typed.copy(folded = (t, value(s, t)) :: typed.folded)

  /** Rule E3.6.d, item 2: whether the range goals of `t` at type `vt` are proved, the one of
    * `Overflow` and the one of `DivideByZero`, and the entry of each goal not proved, by effect
    * ([[EffectTables]]). `assumed`: the literal variable taken as `vt`.
    */
  private def decide(s: TyperState, t: Tree, vt: VarType, assumed: Option[Int])(using
      ctx: Context
  ): (Boolean, Boolean, List[(String, Obligation)]) =
    import Trees.BinOperator.*
    val g = Goal(s, ctx, assumed.map(_ -> vt), t.span)
    def inRange(v: Term) = g.inRange(v, vt)
    val (overflow, zero) = t match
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
            (if vt.lo < 0 then notMinByMinusOne else Some(Formula.Lit(true)), y.map(Formula.Cmp(CmpOp.Neq, _, zeroC)))
      case Trees.UnaryOp(_, a, _) =>
        val opnd = g.term(a, ctx.local)
        (
          opnd.map(p =>
            if vt.lo < 0 then Formula.Cmp(CmpOp.Neq, p, Term.Const(vt.lo)) else Formula.Cmp(CmpOp.Eq, p, zeroC)
          ),
          None
        )
      case _ => (None, None)
    g.assumeFacts()
    val (o, z) = (overflow.map(g.left(_, "Overflow")), zero.map(g.left(_, "DivideByZero")))
    (
      o.contains(None),
      z.contains(None),
      List("Overflow" -> o.flatten, "DivideByZero" -> z.flatten).collect {
        case (e, Some(ob)) => e -> ob
      }
    )

  private val zeroC = Term.Const(0)

  /** The label of the range goal of a read. */
  private val reading = "OutOfBounds"

  /** The most branches of one `if` or `match` whose values are premises, and the most of them in one goal: the premises
    * of a branch are read anew for each.
    */
  private val (maxBranches, maxBranchings) = (8, 16)

  /** Whether the path at `at`, with the conditions and facts `ctx` holds, is excluded by the
    * facts-lane props `accepted` allows (`spec/properties.md` Rules P7.8, P9.2). Used by the
    * backend's internal may-panic analysis; the result is `false` where nothing contradicts the
    * path or where the prover does not prove its negation.
    */
  def pathUnreachable(
      unit: fixed.CompilationUnit,
      s: TyperState,
      ctx: Context,
      at: Span,
      accepted: Span => Boolean
  ): Boolean =
    Goal(s, ctx, None, at, accepted).unreachable().exists { ob =>
      val result = if ob.vars.isEmpty then closed(ob.goal) else unit.prover(ob, unit.proverSteps)
      result match
        case _: Result.Proved => true
        case _                => false
    }

  /** A goal without a variable, evaluated. */
  private[typer] def closed(goal: Formula): Result = Obligation.evalFormula(goal, Map.empty) match
    case Some(true)  => Result.Proved(0)
    case Some(false) => Result.Refuted(Map.empty, 0)
    case None        => Result.Open("an operation without a value", 0)

  /** One range goal under construction: its variables (a binding by its symbol, any other integer
    * expression as a fresh variable of its type) and premises. `accepted` keeps only the props a
    * facts-lane decision may rely on (`spec/properties.md` Rule P7.8); the typer's own range goals
    * accept every prop it recorded. `arrays`: every array is the built-in one ([[read]]), so sizes are known.
    * `branches`: an `if` or a `match` has its branches' values ([[branched]]), as in the result of a `fn` and in a read;
    * an arithmetic goal knows such an operand by its type's range.
    */
  final private class Goal(
      s: TyperState,
      ctx: Context,
      assumed: Option[(Int, VarType)],
      site: Span,
      accepted: Span => Boolean = _ => true,
      arrays: Boolean = false,
      branches: Boolean = false
  ):
    private val vars = scala.collection.mutable.LinkedHashMap.empty[String, VarType]
    private val hyps = scala.collection.mutable.ListBuffer.empty[Formula]
    private val opaque = Iterator.from(1)
    private val instances = Iterator.from(1)

    /** A binding's variable. Inside the premise of an element ([[element]]), the bindings of the
      * code that produced it are that element's own: renamed apart, once per premise.
      */
    private val naming = scala.collection.mutable.Stack[SymbolId => String](spelled(s, _))
    private def name(id: SymbolId): String = ctx.paths.get(id).fold(naming.top(id)) { (d, suffix) =>
      val root = name(d)
      invariants(root, s.symbols(d).info, suffix)
      root + suffix
    }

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

    private val premised = scala.collection.mutable.Set.empty[(SymbolId, String)]

    /** The refinements of parameter `id`, true of its value in its `fn` (Rule E3.6.d, item 3), and the term of the
      * initialiser of a `let` binding `id`, which it equals wherever it is in scope (Rule E3.6.e.4), as premises.
      */
    private def premise(id: SymbolId): Unit =
      if premised.add(id -> name(id)) then
        s.symbols.refinementsOf(id).foreach(r =>
          Refinements.claim(s.symbols, r, Term.Var(name(id)), accepted).foreach(hyps += _)
        )
        s.lets.get(id).flatMap((init, scope) => term(init, scope)).foreach(v =>
          hyps += Formula.Cmp(CmpOp.Eq, Term.Var(name(id)), v)
        )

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
        case Trees.BinOp(Div, a, Trees.IntLit(k, _), _) if k > 0 =>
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
        case Trees.BinOp(op @ (Div | Mod), a, b, _) if sure && !literal(b) =>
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
        case a: Trees.Apply if sure                                                    => called(a, scope)
        case _: Trees.IfExpr | _: Trees.MatchExpr | _: Trees.Block if sure && branches => branched(t, scope)
        case m @ Trees.MethodCall(a, op @ ("wrappingAdd" | "wrappingMul"), Some(List(b)), _)
            if sure && arrays && member(m, "Numeric", op) =>
          intType(m).map { vt =>
            val v = fresh(vt)
            term(a, scope).zip(term(b, scope)).foreach { (x, y) =>
              val exact = if op == "wrappingAdd" then Term.Add(x, y) else Term.Mul(x, y)
              hyps += Formula.Implies(inRange(exact, vt), Formula.Cmp(CmpOp.Eq, v, exact))
            }
            v
          }
        case m @ Trees.MethodCall(a, _, None | Some(Nil), _) if measured(m).isDefined =>
          intType(m).flatMap(vt =>
            measured(m).flatMap(size(a, _, scope, vt)).orElse(Some(rangeOnly(m, scope, vt)))
          )
        case Trees.MethodCall(Trees.Ident(p, _), m @ ("max" | "min"), None, _)
            if scope.get(p).orElse(ctx.global.get(p)).isEmpty =>
          bounded(p).map(vt => Term.Const(if m == "max" then vt.hi else vt.lo))
        case _ => intType(t).map(rangeOnly(t, scope, _))

    /** Counts the `if`s and `match`es read, at most [[maxBranchings]]. */
    private val branchings = Iterator.from(1)

    /** `t`, an `if`, a `match` or a block of them that ran: a value that is, for the branch taken, the branch's, where
      * the branch's conditions held (Rule E3.6.e.4). A branch of type `!` was not taken. The bindings in scope at `t` are
      * read first, so that their premises hold in every branch and are stated once.
      */
    private def branched(t: Tree, scope: Map[String, SymbolId]): Option[Term] =
      def unknown(vt: VarType) = Some(rangeOnly(t, scope, vt))
      intType(t).flatMap { vt =>
        s.contextOf(t).map(_.facts.size).flatMap(leaves(t, _)) match
          case Some(List((end, facts, local))) =>
            facts.foreach(known)
            term(end, local)
          case Some(ends) if ends.nonEmpty && ends.size <= maxBranches && branchings.next() <= maxBranchings =>
            Trees.subtrees(t).collect { case Trees.Ident(n, _) => n }.distinct.foreach(binding(_, scope))
            val v = fresh(vt)
            hyps += ends.map { (end, facts, local) =>
              within {
                facts.foreach(known)
                term(end, local).foreach(x => hyps += Formula.Cmp(CmpOp.Eq, v, x))
              }
            }.reduce(Formula.Or(_, _))
            Some(v)
          case _ => unknown(vt)
      }

    /** Each branch of `t` that returns: its last expression, the conditions known there beside the `outer` ones known at
      * `t`, and its scope; none where the typer recorded no context.
      */
    private def leaves(
        t: Tree,
        outer: Int
    ): Option[List[(Tree, List[(Tree, Map[String, SymbolId])], Map[String, SymbolId])]] =
      val ends = tails(t).filterNot(s.typeOf(_).contains(Type.NeverType)).map(e => s.contextOf(e).map(e -> _))
      Option.when(ends.forall(_.isDefined))(ends.flatten.map((e, at) =>
        (e, at.facts.dropRight(outer), at.local)
      ))

    /** The premises `read` adds, as one formula in place of them: true only where the code read ran. What was stated
      * once for a goal is stated again outside.
      */
    private def within(read: => Unit): Formula =
      val (before, once, checked, divided) = (hyps.size, premised.toSet, invariantsOf.toSet, divisions.keySet.toSet)
      read
      val added = hyps.drop(before).toList.distinct
      hyps.takeInPlace(before)
      premised.filterInPlace(once)
      invariantsOf.filterInPlace(checked)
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
          hyps ++= Products.division(x, y, signed = vt.lo < 0)(q, r)
          (q, r)
        }
      )

    /** What `m` reads of its receiver, `Sized.size` or a side of a `Grid`, by name. */
    private def measured(m: Trees.MethodCall): Option[String] =
      if member(m, "Sized", "size") then Some(sizeOf) else sides.find(member(m, "Grid", _))

    private def member(m: Trees.MethodCall, cap: String, name: String): Boolean =
      s.types.resolution(m).exists {
        case Resolution.CapMember(_, id) =>
          s.symbols(id).name == name && s.symbols.preludeName(s.symbols(id).owner) == cap
        case _ => false
      }

    /** The calls taken for members of the built-in array or of the prelude's `Raster`, where `arrays`. */
    private val relied = scala.collection.mutable.ListBuffer.empty[Tree]

    /** Whether each call relied on is one of the built-in array. */
    def onArrays: Boolean = relied.forall(s.typeOf(_).exists(isArray(s, _)))

    /** The size or side `m` ([[measuresOf]]) of `t`: of a binding or a field read on one, one variable wherever it is
      * written, since a value never changes, of type `vt`; where `arrays`, that of what binds it, of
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
      case c: Trees.Apply if arrays =>
        tableAt(c, scope).flatMap((tb, args) =>
          tb.sizes.toMap.get(m).map { z =>
            relied += c
            val r = adopt(z.vars, tb.params, terms(args))
            sized(z.vars, args, r)
            hyps ++= z.hyps.map(Obligation.renamed(_, r))
            Obligation.renamed(z.value, r)
          }
        )
      case _ =>
        path(t, scope).map { p =>
          val v = s"$p.$m"
          if !vars.contains(v) then
            vars(v) = vt
            t match
              case Trees.Ident(n, _) if arrays =>
                scope.get(n).flatMap(s.lets.get).flatMap((init, at) => size(init, m, at, vt))
                  .foreach(z => hyps += Formula.Cmp(CmpOp.Eq, Term.Var(v), z))
              case _ => ()
          Term.Var(v)
        }

    /** The size and the sides of each argument of `args` equal those of its parameter that are among the callee's
      * variables `vs`, which `r` renames; the renamed ones, each with its argument's.
      */
    private def sized(
        vs: List[(String, VarType)],
        args: List[(SymbolId, Tree, Map[String, SymbolId])],
        r: String => String
    ): List[(String, Term)] =
      val declared = vs.map(_._1).toSet
      val sizes =
        for
          (q, a, scope) <- args
          m <- sizeOf :: sides
          v = s"${spelled(s, q)}.$m" if declared(v)
          z <- size(a, m, scope, VarType.U64)
        yield r(v) -> z
      hyps ++= sizes.map((v, z) => Formula.Cmp(CmpOp.Eq, Term.Var(v), z))
      sizes

    /** What the prover finds of `0 <= i < n` for each position `i` with `n` the size or side of `a` it goes with; it is
      * not asked where nothing known bounds one of these from below.
      */
    def positionIn(a: Tree, is: List[(Tree, String)]): Option[ReadGoal] =
      val at = is.flatMap((i, m) => size(a, m, ctx.local, VarType.U64).zip(term(i, ctx.local)))
      Option.when(at.nonEmpty && at.size == is.size) {
        assumeFacts()
        positions()
        val known = at.forall((n, _) => spoken(n, hyps.toList))
        val goal = at.map((n, x) => Formula.And(Formula.Cmp(CmpOp.Ge, x, zeroC), Formula.Cmp(CmpOp.Lt, x, n)))
          .reduce(Formula.And(_, _))
        ReadGoal(if known then left(goal, reading) else unasked(goal), relied.toList)
      }

    /** Whether the size `n` is a constant or one of `premises` speaks of it. */
    private def spoken(n: Term, premises: List[Formula]): Boolean =
      val vs = Obligation.names(Formula.Cmp(CmpOp.Eq, n, zeroC))
      vs.isEmpty || premises.exists(h => vs.exists(Obligation.names(h)))

    /** The obligation left of a read's `goal` that nothing here can prove. */
    private def unasked(goal: Formula): Option[Obligation] = entry(goal).orElse(Some(Obligation(Nil, Nil, goal)))

    /** The positions that the `tabulate`s around this site pass are below their counts. */
    private def positions(): Unit = ctx.filled.foreach { (p, count, call, around) =>
      for
        v <- variable(p)
        c <- term(count, around)
      do
        relied += call
        hyps += Formula.Cmp(CmpOp.Lt, v, c)
    }

    /** Entry `e` for a read of the table of `call`'s callee, its variables renamed apart, its integer parameters equal
      * to their arguments and the sizes of its array parameters to theirs; the prover is not asked where nothing here
      * bounds the size it reads.
      */
    def readAt(call: EffectTables.Call, e: Obligation): ReadGoal =
      val vs = e.vars.collect { case (n, vt: VarType) => n -> vt }
      val r = adopt(vs, call.table.params, terms(call.args))
      hyps ++= e.hypotheses.map(Obligation.renamed(_, r))
      assumeFacts()
      positions()
      val goal = Obligation.renamed(e.goal, r)
      val read = Obligation.names(goal)
      val open = sized(vs, call.args, r).exists { (v, z) =>
        val others = hyps.filterNot(_ == Formula.Cmp(CmpOp.Eq, Term.Var(v), z)).toList
        read(v) && !spoken(Term.Var(v), others) && !spoken(z, others)
      }
      ReadGoal(if open then unasked(goal) else left(goal, reading), relied.toList)

    /** `t` as what a constructor's field reads of it ([[siteKnows]]). */
    def value(t: Tree, scope: Map[String, SymbolId]): Invariants.Value =
      val bool = s.types.get(t).flatMap(typed).contains(VarType.Bool)
      if bool then formula(t, scope, true, true).fold(Invariants.Value.Unknown)(Invariants.Value.Bool(_))
      else if s.typeOf(t).exists(isArray(s, _)) then
        size(t, sizeOf, scope, VarType.U64).fold(Invariants.Value.Unknown)(Invariants.Value.Sized(_))
      else term(t, scope).fold(Invariants.Value.Unknown)(Invariants.Value.Num(_))

    /** The terms of the calls that [[callName]] names, so that each is one term wherever it is written. */
    private val calls = scala.collection.mutable.Map.empty[String, Term]

    /** Call `a`'s term: its callee's result ([[returned]]) or a value of its type; in a prop body one term for every
      * call [[callName]] names alike, the callee's variables renamed apart once.
      */
    private def called(a: Trees.Apply, scope: Map[String, SymbolId]): Option[Term] =
      def made = returned(a, scope).orElse(intType(a).map(rangeOnly(a, scope, _)))
      callName(a, scope).fold(made)(k => calls.get(k).orElse(made.map(v => calls.getOrElseUpdate(k, v))))

    /** An integer of type `vt` known by its type's range only: one variable wherever it is written where it is a
      * field read or, in a prop body, a call with named arguments ([[callName]]), else a fresh one.
      */
    private def rangeOnly(t: Tree, scope: Map[String, SymbolId], vt: VarType): Term =
      path(t, scope).orElse(callName(t, scope)).fold(fresh(vt)) { name =>
        vars(name) = vt
        Term.Var(name)
      }

    /** In a prop body, a call by name, or of a capability's member, whose arguments are bindings, field reads, integer
      * literals or such calls: the same value wherever it is written at one type, since no effect but an arithmetic one,
      * which aborts, reaches a prop body (`spec/properties.md` Rule P4.2) *(author's choice)*.
      */
    private def callName(t: Tree, scope: Map[String, SymbolId]): Option[String] =
      def arg(a: Tree): Option[String] = a match
        case Trees.IntLit(v, _) => Some(v.toString)
        case _                  => path(a, scope).orElse(callName(a, scope))
      def args(as: List[Tree]): Option[String] =
        val named = as.map(arg)
        Option.when(named.forall(_.isDefined))(named.flatten.mkString("(", ",", ")"))
      val callee = if !ctx.erased then None
      else
        t match
          case Trees.Apply(Trees.Ident(f, _), as, _) => scope.get(f).orElse(ctx.global.get(f)).map(name).zip(args(as))
          case m @ Trees.MethodCall(recv, _, as, _)  =>
            val member = s.types.resolution(m).collect { case Resolution.CapMember(_, id) => name(id) }
            member.zip(arg(recv)).map((n, r) => s"$r.$n").zip(args(as.getOrElse(Nil)))
          case _ => None
      callee.zip(s.typeOf(t)).map { case ((f, a), ty) => s"$f$a:${s.symbols.render(ty)}" }

    private def literal(t: Tree): Boolean = t match
      case _: Trees.IntLit => true
      case _               => false

    private def nonzeroLiteral(t: Tree): Boolean = t match
      case Trees.IntLit(k, _) => k != 0
      case _                  => false

    /** A field read on a binding, `p.x` or `p.a.b`: the same value wherever it is written. */
    private def path(t: Tree, scope: Map[String, SymbolId]): Option[String] = t match
      case Trees.Ident(n, _)                          => scope.get(n).orElse(ctx.global.get(n)).map(name(_))
      case m @ Trees.MethodCall(recv, field, None, _) =>
        s.types.resolution(m).collect { case _: Resolution.Field => field }.flatMap(f =>
          path(recv, scope).map { p =>
            s.typeOf(recv).foreach(invariants(p, _, "." + f))
            p + "." + f
          }
        )
      case _ => None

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
        case Trees.BinOp(op, a, b, _) if cmp.contains(op) && intType(a).orElse(intType(b)).isDefined =>
          term(a, scope, sure).zip(term(b, scope, sure)).map((x, y) => Formula.Cmp(cmp(op), x, y))
        case Trees.Ident(n, _) =>
          binding(n, scope).filter(_._2 == VarType.Bool).map { (name, vt) =>
            vars(name) = vt
            Formula.BoolVar(name)
          }
        case _ => None

    /** Each conjunct of each condition known to hold that lies in the fragment is a premise. */
    def assumeFacts(): Unit = facts(ctx)

    private def known(c: Tree, scope: Map[String, SymbolId]): Unit =
      def conjuncts(t: Tree): List[Tree] = t match
        case Trees.BinOp(Trees.BinOperator.And, a, b, _) => conjuncts(a) ++ conjuncts(b)
        case _                                           => List(t)
      conjuncts(c).foreach(formula(_, scope, true, true).foreach(hyps += _))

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

    /** What the prover finds of `goal`, and the obligation it was given ([[entry]], or the goal alone). One with
      * products of variables is decided without the premises that have them, whose counterexample then says nothing, and
      * where that does not settle it, with the lemmas for products ([[Products]]). One whose own goal has them takes the
      * lemmas first, since the solver may spend its budget on a quotient it reads itself; that of a read, which no
      * message explains, takes the lemmas alone.
      */
    def decide(goal: Formula, effect: String): (Result, Obligation) =
      def asked(ob: Obligation) = s.goals.decide(ob, site, effect, s.inPrelude)
      entry(goal).fold((closed(goal), Obligation(Nil, Nil, goal))) { ob =>
        val (plain, products) = (Products.without(ob), Products.in(ob))

        /** [[Products.linear]] leaves out a premise it cannot read, so a counterexample of its result is none of `ob`. */
        lazy val linear = asked(Products.linear(ob)) match
          case Result.Refuted(_, steps, _) => Result.Open(Prover.unchecked, steps)
          case other                       => other
        val result =
          if products && (effect == reading || (plain == ob && linear.isInstanceOf[Result.Proved])) then linear
          else
            asked(plain) match
              case proved: Result.Proved                  => proved
              case refuted: Result.Refuted if plain == ob => refuted
              case _ if products                          => linear
              case open                                   => open
        (result, ob)
      }

    /** `None` where `goal`, which removes `effect`, is proved; else the obligation left, an entry of a table. */
    def left(goal: Formula, effect: String): Option[Obligation] = decide(goal, effect) match
      case (Result.Proved(_), _) => None
      case (_, ob)               => Some(ob)

    /** The obligation of `goal` over the premises that share a variable with it, transitively; none if `goal` has no
      * variable.
      */
    def entry(goal: Formula): Option[Obligation] =
      val vs = (f: Formula) => Obligation.mentioned(Obligation(Nil, Nil, f))
      @scala.annotation.tailrec
      def close(seen: Set[String], kept: List[Formula], rest: List[Formula]): (Set[String], List[Formula]) =
        val (linked, other) = rest.partition(h => vs(h).exists(seen))
        if linked.isEmpty then (seen, kept)
        else close(seen ++ linked.flatMap(vs), kept ++ linked, other)
      Option.when(vs(goal).nonEmpty) {
        val (used, premises) = close(vs(goal), Nil, hyps.toList)
        Obligation(vars.toList.filter((n, _) => used(n)), premises, goal)
      }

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
    private def returned(t: Trees.Apply, scope: Map[String, SymbolId]): Option[Term] =
      tableAt(t, scope).flatMap((tb, args) =>
        tb.returned.map { rt =>
          val r = adopt(rt.vars, tb.params, terms(args))
          hyps ++= rt.hyps.map(Obligation.renamed(_, r))
          Obligation.renamed(rt.value, r)
        }
      )

    /** The table of the `fn` call `t` names, outside a cycle, and its parameters with their arguments. */
    private def tableAt(t: Trees.Apply, scope: Map[String, SymbolId]) =
      for
        id <- callee(s, t)(using ctx.copy(local = scope)).filterNot(s.known.reaches(_, ctx.owner))
        tb <- s.known.tables.get(id).orElse(s.tables.get(id))
        params = valueParams(s, id) if params.size == t.args.size
      yield tb -> params.zip(t.args).map((p, a) => (p, a, scope))

    /** The term of `body`, a `fn`'s body in this goal's scope, where it is one integer expression after `let`
      * bindings, or an `if` or a `match` of them ([[branched]]): with the variables and premises true where the body
      * returns.
      */
    def result(body: Tree): Option[Returned] =
      returning(body).flatMap((scope, last) => term(last, scope)).filterNot(unknown)
        .map(Returned(vars.toList, hyps.toList, _))

    /** The size or side `m` of what `body`, a `fn`'s body in this goal's scope, returns at type `ret`, as [[result]] its
      * value. The calls it takes for members of the built-in types have the result's own type: they are where the result
      * is.
      */
    def resultSize(body: Tree, ret: Type, m: String): Option[Returned] =
      returning(body).flatMap((scope, last) => size(last, m, scope, VarType.U64))
        .filter(_ => relied.forall(s.typeOf(_).exists(bounds(s, _) == bounds(s, ret))))
        .filterNot(unknown)
        .map(Returned(vars.toList, hyps.toList, _))

    /** A variable no premise says anything of. */
    private def unknown(v: Term): Boolean = v match
      case Term.Var(n) => n.startsWith("#") && !hyps.exists(Obligation.names(_)(n))
      case _           => false

    /** The last expression of `body`, and its scope: `body`'s own `let`s of one name each come before it. */
    private def returning(body: Tree): Option[(Map[String, SymbolId], Tree)] =
      val (stmts, last) = body match
        case Trees.Block(ss, _) if ss.nonEmpty => (ss.init, ss.last)
        case other                             => (Nil, other)
      val bound = stmts.map {
        case Trees.LetExpr(Trees.BinderPat(n, _), init, _) =>
          s.lets.collectFirst { case (b, (i, _)) if i eq init => n -> b }
        case _ => None
      }
      Option.when(bound.forall(_.isDefined))((ctx.local ++ bound.flatten) -> last)

    /** The variables and premises of `ob` join this goal's; its goal. */
    def adopted(ob: Obligation): Formula =
      ob.vars.foreach { case (n, vt: VarType) => vars(n) = vt; case _ => () }
      hyps ++= ob.hypotheses
      ob.goal
