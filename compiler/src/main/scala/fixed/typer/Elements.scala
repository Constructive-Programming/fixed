package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, EffectBound, Met, SymKind, SymbolId, SymbolicTerm, Type}
import fixed.prover.{Formula, Obligation, Result, Term, VarType}
import fixed.typer.Ranges.{bounded, isArray, tails, unproved}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** What holds of every element of an array of integers (`spec/effects.md` Rule E3.6.e.11): `Array of u8 is ascii()` on
  * a parameter or a result says that each element has the refinement. It is shown where the array's elements come from:
  * each value that the function of a `tabulate` returns, the value of a `set` and what the array it writes to holds, and
  * the parameters and results that say so. What a `String` is made of loses its `Decode` in the same way
  * (`spec/stdlib.md` Rule S3.7.c).
  */
private[typer] object Elements:
  /** Where an element is not shown to have the refinements, and why; or the calls taken for the built-in array's. */
  private type Shown = Either[(Span, String), List[Tree]]

  /** The value `arg` has the refinements of `m` on its elements, or is `E107`. */
  def establish(s: TyperState, m: Met, arg: Tree)(using ctx: Context): TyperState =
    val on = s"${Ranges.named(s, m)} on the elements of this array"
    if m.refinements.isEmpty then s
    else
      all(s, arg, m, utf8 = false).fold(
        (at, why) => unproved(s, at, s"$on is not proved here: $why", Some(hint)),
        calls => s.copy(onArrays = calls.map(_ -> onArray(arg.span, on)) ++ s.onArrays)
      )

  private val hint = "test the element with an `if` whose condition the prover reads, or write the refinement on the " +
    "parameter or the result that the array comes from"

  private def onArray(at: Span, what: String): Diagnostic =
    val how = "write the type `Array of …` where the value is"
    val message = s"$what is not proved here: the proof takes a value for the built-in array"
    Diagnostic(Severity.Error, DiagCode.E107, at, message, Some(how))

  /** `t`, a call of `String.fromUtf8`, performs no `Decode` where its bytes are shown to be `ascii`, or are the bytes of a
    * `String` as they are.
    */
  def text(s: TyperState, t: Trees.StaticCall)(using ctx: Context): TyperState =
    val ascii = s.symbols.prelude.get("ascii").map(id => new Type.RefinementType(id, Nil, elements = true))
    val shown = ascii.zip(t.args.flatMap(_.headOption)).flatMap((r, a) =>
      all(s, a, Met(List(r), Nil), utf8 = true).toOption
    )
    s.types.recordRead(t, shown.map(ReadGoal(None, _)))
    shown.fold(s)(calls => Ranges.dropped(s, t.span, List("Decode")).copy(decoded = (t, calls) :: s.decoded))

  /** Once types are solved: a call that [[text]] proved by a value that is not the built-in array's, or that a program's
    * own type may be chosen for, performs `Decode` after all.
    */
  def settle(s: TyperState): TyperState =
    lazy val alone = !s.symbols.denotations.exists(d =>
      d.kind == SymKind.Data && Type.TypeRef(d.id, Nil) != array(s) &&
        Ranges.reaches(s, Type.TypeRef(d.id, Nil), "Updating")
    )
    def builtIn(t: Type) = t match
      case _: (Type.TypeVar | Type.IsBound) => alone
      case other                            => isArray(s, other)
    s.decoded.foldLeft(s) { case (si, (t, calls)) =>
      val decode = si.symbols.prelude.get("Decode").filterNot(_ => calls.forall(si.typeOf(_).exists(builtIn)))
      Ranges.late(si, t.span, decode.map(EffectBound(_, Nil)).toList)
    }

  private def array(s: TyperState) = Type.TypeRef(s.symbols.prelude("Array"), Nil)

  /** Whether each element of `t` has the refinements of `m`; where `utf8`, the bytes of a `String` pass too. */
  private def all(s: TyperState, t: Tree, m: Met, utf8: Boolean)(using ctx: Context): Shown = t match
    case _: Trees.IfExpr | _: Trees.MatchExpr | _: Trees.Block =>
      each(tails(t).filterNot(never(s, _)))(e => all(s, e, m, utf8)(using at(s, e)))
    case Trees.Ascribed(a, _, _)                                                  => all(s, a, m, utf8)
    case c @ Trees.StaticCall(_, _, Some(List(_, f)), _) if s.types.isTabulate(c) => made(s, f, m).map(c :: _)
    case c @ Trees.MethodCall(a, _, Some(List(_, v)), _) if s.memberOf(c).contains("Updating" -> "set") =>
      all(s, a, m, utf8 = false).flatMap(calls => has(s, v, m).map(c :: calls ++ _))
    case c @ Trees.MethodCall(a, _, _, _)
        if utf8 && s.memberOf(c).contains("Text" -> "bytes") && s.typeOf(a).exists(isString(s, _)) => Right(Nil)
    case Trees.Ident(n, _) if initialiser(s, n).isDefined =>
      initialiser(s, n).toRight(t.span -> unknown).flatMap((init, scope) =>
        all(s, init, m, utf8)(using ctx.copy(local = scope))
      )
    case _ => follows(s, t, of(s, t), m)

  private val unknown = "nothing is known of its elements"

  /** The refinements that `t`, a parameter, a `let` of a call or a call, has on its elements, each as one of an element. */
  def of(s: TyperState, t: Tree)(using ctx: Context): List[Met] =
    val mets = t match
      case Trees.Ident(n, _) =>
        ctx.lookup(n).toList.flatMap(id =>
          initialiser(s, n).fold(declared(s, id))((init, scope) =>
            of(s, init)(using ctx.copy(local = scope))
          )
        )
      case _: Trees.Apply | _: Trees.MemberCall => MemberFacts.promised(s, t).toList
      case _                                    => Nil
    mets.map(q => q.copy(refinements = q.refinements.filter(_.elements))).filter(_.refinements.nonEmpty)

  /** The refinements that the type of parameter `id` states. */
  def declared(s: TyperState, id: SymbolId)(using ctx: Context): List[Met] =
    Met(s.symbols.refinementsOf(id), Nil) :: ctx.met.get(id).toList

  private def initialiser(s: TyperState, n: String)(using ctx: Context) = ctx.lookup(n).flatMap(s.lets.get)

  /** What the function `f` of a `tabulate` returns has the refinements of `m`. */
  private def made(s: TyperState, f: Tree, m: Met)(using ctx: Context): Shown = f match
    case l: Trees.LambdaExpr => each(tails(l.body).filterNot(never(s, _)))(e => has(s, e, m)(using at(s, e)))
    case Trees.Ident(n, _)   =>
      val fixed = ctx.lookup(n).filter(s.symbols(_).kind == SymKind.Fn).toList.flatMap(s.symbols.refinementsOf)
        .filter(r => !r.elements && !r.valueArgs.exists { case _: SymbolicTerm.BoundVar => true; case _ => false })
      follows(s, f, List(Met(fixed, Nil)), m)
    case _ => Left(f.span -> unknown)

  private def each(ts: List[Tree])(shown: Tree => Shown): Shown =
    ts.foldLeft(Right(Nil): Shown)((acc, t) => acc.flatMap(calls => shown(t).map(calls ++ _)))

  /** The value `v` has the refinements of `m`, by what is known where it stands. */
  private def has(s: TyperState, v: Tree, m: Met)(using ctx: Context): Shown =
    val g = RangeGoal(s, ctx, None, v.span, arrays = true, branches = true)
    decided(g, v, g.operand(v, ctx.local), m, "the prover does not show it of this element")

  /** An element of `t`, of which `known` is known, has the refinements of `m`. */
  private def follows(s: TyperState, t: Tree, known: List[Met], m: Met)(using ctx: Context): Shown =
    val element = "#element"
    val g = RangeGoal(s, ctx, None, t.span)
    val vt = s.typeOf(t).map(s.unifier.resolve).collect {
      case Type.TypeRef(_, List(p))  => p
      case Type.ArrowType(_, ret, _) => ret
    }.map(s.unifier.resolve).flatMap { case Type.PrimType(p) => bounded(p); case _ => None }.getOrElse(VarType.I64)
    val value = Invariants.Value.Num(Term.Var(element))
    val _ = g.adopted(Obligation(List(element -> vt), List(g.inRange(Term.Var(element), vt)), Formula.Lit(true)))
    known.flatMap(q => g.claim(single(q), value).toOption).foreach(fs =>
      g.adopted(Obligation(Nil, fs, Formula.Lit(true)))
    )
    decided(g, t, value, m, unknown)

  private def decided(g: RangeGoal, at: Tree, v: Invariants.Value, m: Met, why: String): Shown =
    g.claim(single(m), v).left.map(at.span -> _).flatMap { fs =>
      g.assumeFacts()
      g.positions()
      g.decide(fs.reduce(Formula.And(_, _)), "E107")._1 match
        case _: Result.Proved => Right(g.onCalls)
        case _                => Left(at.span -> why)
    }

  /** `m` as said of one element. */
  def single(m: Met): Met = m.copy(refinements = m.refinements.map(_.copy(elements = false)))

  private[typer] def never(s: TyperState, e: Tree): Boolean = s.typeOf(e).contains(Type.NeverType)
  private def at(s: TyperState, e: Tree)(using ctx: Context): Context = s.contextOf(e).getOrElse(ctx)
  private def isString(s: TyperState, t: Type): Boolean = s.unifier.resolve(t) match
    case Type.TypeRef(d, _) => s.symbols.prelude.get("String").contains(d)
    case _                  => false
