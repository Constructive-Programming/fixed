package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, Type}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** The checks of literals once types are solved: integer ranges (`T023`) and empty lists (`T029`). */
private[typer] object LiteralChecks:

  /** `T023`: an integer literal, with its sign (`-128` is an `i8`), outside the range of the integer
    * type it took once types are solved; at a type parameter or a data type, outside `i64`, which `fromI64` takes
    * (`spec/stdlib.md` §4.9). A float type takes any integer literal; a literal that already has an
    * error at its span is not checked again.
    */
  def literalRanges(s: TyperState): TyperState =
    signedLiterals(s.types.trees).sortBy((at, _, _) => sourceOrder(at)).foldLeft(s) { case (si, (at, value, lit)) =>
      val integer = si.typeOf(lit).collect {
        case Type.PrimType(n) if n.matches("[iu](8|16|32|64)") => (n, n)
        case t @ Type.TypeRef(id, _) if si.symbols(id).kind == SymKind.TypeParam || Members.takesLiterals(si, t) =>
          ("i64", s"i64, which `fromI64` takes for ${si.symbols(id).name}")
      }
      integer.filterNot(_ => si.diags.exists(_.span == lit.span)).fold(si) { (n, named) =>
        fixed.prover.VarType.integer(n).filterNot(_.contains(value)).fold(si)(vt =>
          si.error(DiagCode.T023, at, s"$value is out of the range of $named (${vt.lo} to ${vt.hi})")
        )
      }
    }

  /** A literal with a point or an exponent, once types are solved (`spec/type_system.md` §5.7): `T023` at a float type
    * that it is too large for; at any other type `T010` where the type has no `fromDecimal`, and `T023` where its digits
    * are more than `fromDecimal` takes.
    */
  def pointLiterals(s: TyperState): TyperState =
    val cap = s.symbols.prelude.get("FromDecimal")
    val literals = s.types.trees.collect { case l: Trees.FloatLit => l }.toList.sortBy(l => sourceOrder(l.span))
    val negated = s.types.trees.collect { case n @ Trees.UnaryOp(Trees.UnaryOperator.Neg, l: Trees.FloatLit, _) =>
      l.span -> n
    }.toMap
    literals.foldLeft(s) { (si, l) =>
      val at = si.typeOf(l).map(si.unifier.zonk).filter(t => Members.takesLiterals(si, t))
      val digits = MemberBodies.literal(negated.getOrElse(l.span, l)).toList.flatMap(_.args.headOption).map(_.value)
      at.zip(cap).filterNot(_ => si.diags.exists(_.span == l.span)).fold(si) { (t, c) =>
        if Unifier.isFloat(t) then
          val infinite = if t == Type.PrimType("f32") then l.value.toFloat.isInfinite else l.value.toDouble.isInfinite
          if infinite then si.error(DiagCode.T023, l.span, s"${l.value} is out of the range of ${Typer.show(si, t)}")
          else si
        else if !Satisfaction.satisfies(si, t, Type.CapRef(c, Nil)) then
          val hint =
            "a literal with a point or an exponent calls `FromDecimal.fromDecimal`: bound the type parameter by it, or satisfy it"
          si.error(DiagCode.T010, l.span, s"${Typer.show(si, t)} does not satisfy FromDecimal", Some(hint))
        else if digits.exists(!_.isValidLong) then
          si.error(DiagCode.T023, l.span, s"${l.value} has more digits than `fromDecimal` takes, those of an i64")
        else si
      }
    }

  /** The integer literals among `trees`, a leading `-` belonging to the literal: each one's span, its value with its
    * sign, and the literal itself, whose type is recorded.
    */
  def signedLiterals(trees: Iterable[Tree]): List[(Span, BigInt, Trees.IntLit)] =
    val negated = trees.collect { case n @ Trees.UnaryOp(Trees.UnaryOperator.Neg, l: Trees.IntLit, _) => (n.span, l) }
    val operands = negated.map(_._2.span).toSet
    val plain = trees.collect { case l: Trees.IntLit if !operands(l.span) => (l.span, l) }
    (negated.map((at, l) => (at, -l.value, l)) ++ plain.map((at, l) => (at, l.value, l))).toList

  /** A sort key for spans: file, then offset. */
  private def sourceOrder(at: Span): (String, Int) = (at.file.fold("")(_.path), at.start)

  /** `T029` (Rule 5.10): an empty list literal whose element type nothing fixed, unless an error
    * is already reported there.
    */
  def emptyLists(s: TyperState): TyperState =
    val empty = s.types.trees.collect { case l @ Trees.ListExpr(Nil, at) => (at, l) }
    empty.sortBy((at, _) => sourceOrder(at)).foldLeft(s) { case (si, (at, l)) =>
      si.typeOf(l) match
        case Some(Type.TypeRef(_, List(Type.TypeVar(_)))) if !si.diags.exists(_.span == at) =>
          val hint = Some("for example `[] is List of u8`")
          si.error(DiagCode.T029, at, "cannot infer the element type of []; ascribe a type", hint)
        case _ => si
    }
