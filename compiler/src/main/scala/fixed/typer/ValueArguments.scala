package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolicTerm, Type, render}
import fixed.diagnostics.DiagCode
import fixed.prover.VarType
import fixed.source.Span

/** The values of a data type's `of` clause, `data Bounded of (N, lo: N = 16)` (`spec/type_system.md` §7.3). */
private[typer] object ValueArguments:

  /** `b.lo`, a value parameter of the type of `b`, `resolved` (Rule 7.3.b): the literal the type has for it, which takes
    * the place of the read. No value stores it, so where the type leaves it open, in a member of `Bounded`, there is
    * nothing to read (`T005`) but in a prop, which never runs. A field of the same name is the field.
    */
  def read(s: TyperState, t: Trees.MethodCall, resolved: Type)(using ctx: Context): Option[(TyperState, Type)] =
    for
      case Type.TypeRef(data, args) <- Some(resolved)
      if t.args.forall(_.isEmpty) &&
        !s.symbols.variantsOf(data).exists(v => s.symbols.fieldsOf(v.id).exists(_.name == t.method))
      at = s.symbols.argumentsOf(data, args)
      p <- s.symbols.valueParamsOf(data).find(s.symbols(_).name == t.method)
      arg <- at.get(p)
    yield
      val ty = s.symbols(p).info.substituted(at)
      s.unifier.resolve(arg) match
        case Type.ValueArg(term) if literal(term, t.span).isDefined =>
          val value = literal(term, t.span).map(l =>
            if ctx.erased || named(t.receiver) then l else after(t.receiver, l)
          ).getOrElse(t)
          val (s1, _) = Typer.typedExpr(s.copy(types = s.types.expand(t, value)), value, Proto.ExpectedType(ty))
          (s1, ty)
        case _ if ctx.erased => (s, ty)
        case _               =>
          val what = s"${t.method} is not known here: the type ${s.symbols.render(resolved)} has no number for it"
          (s.error(DiagCode.T005, t.span, what, Some("read it where the type of the value has one")), ty)

  /** `T002` for each argument of `t`, written at `span`, that is no value of its parameter's type: a type, or a literal
    * that the type does not have.
    */
  def check(s: TyperState, t: Type, span: Span): TyperState = t match
    case Type.TypeRef(data, args) =>
      val at = s.symbols.argumentsOf(data, args)
      s.symbols.valueParamsOf(data).foldLeft(s) { (si, p) =>
        val ty = si.symbols(p).info.substituted(at)
        if at.get(p).forall(fits(si, ty, _)) then si
        else
          val r = si.symbols.render
          val what = s"${r(t)}: ${at.get(p).fold("")(r)} is not a value of ${si.symbols(p).name}, a ${r(ty)}"
          si.error(DiagCode.T002, span, what)
      }
    case _ => s

  private def fits(s: TyperState, ty: Type, arg: Type): Boolean = (arg, ty) match
    case (Type.ValueArg(SymbolicTerm.LitInt(n)), Type.PrimType(p)) =>
      VarType.integer(p).fold(Unifier.isFloat(ty))(_.contains(n))
    case (Type.ValueArg(SymbolicTerm.LitFloat(_)), _: Type.PrimType) => Unifier.isFloat(ty)
    case (Type.ValueArg(SymbolicTerm.LitBool(_)), _)                 => ty == Type.PrimType("bool")
    case (Type.ValueArg(SymbolicTerm.LitChar(_)), _)                 => ty == Type.PrimType("char")
    case (Type.ValueArg(SymbolicTerm.LitString(_)), _)               =>
      s.symbols.prelude.get("String").exists(ty == Type.TypeRef(_, Nil))
    case (Type.ValueArg(SymbolicTerm.BoundVar(q)), _)                                       => s.symbols(q).info == ty
    case (Type.ValueArg(_: (SymbolicTerm.LitInt | SymbolicTerm.LitFloat)), _: Type.TypeRef) => Members.isNumeric(s, ty)
    case _                                                                                  => false

  /** The literal that `t` is, at `at`. */
  private def literal(t: SymbolicTerm, at: Span): Option[Tree] =
    def signed(minus: Boolean, l: Tree) = if minus then Trees.UnaryOp(Trees.UnaryOperator.Neg, l, at) else l
    t match
      case SymbolicTerm.LitInt(v)                        => Some(signed(v < 0, Trees.IntLit(v.abs, at)))
      case SymbolicTerm.LitFloat(v)                      => Some(signed(v < 0, Trees.FloatLit(v.abs, at)))
      case SymbolicTerm.LitBool(b)                       => Some(Trees.BoolLit(b, at))
      case SymbolicTerm.LitChar(c)                       => Some(Trees.CharLit(c, at))
      case SymbolicTerm.LitString(v)                     => Some(Trees.StringLit(v, at))
      case _: SymbolicTerm.BoundVar | _: SymbolicTerm.Op => None

  /** Whether `t` only reads a name, so that it can be left out. */
  private def named(t: Tree): Boolean = t match
    case _: Trees.Ident                     => true
    case Trees.MethodCall(recv, _, None, _) => named(recv)
    case _                                  => false

  private def after(t: Tree, value: Tree): Tree =
    Trees.Block(List(Trees.LetExpr(Trees.WildcardPat(t.span), t, t.span), value), t.span)
