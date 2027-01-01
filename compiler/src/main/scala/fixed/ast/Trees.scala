package fixed.ast

import dev.constructive.eo.generics.plate
import dev.constructive.eo.optics.Plated
import fixed.source.Span

/** How often an operation's continuation may be resumed: at most once in tail position (`Linear`),
  * zero or one time on a path (`Affine`), or any number of times (`Multishot`).
  */
enum ResumptionKind:
  case Linear, Affine, Multishot
  def word: String = this match
    case Linear    => "linear"
    case Affine    => "affine"
    case Multishot => "multishot"

object ResumptionKind:
  def fromWord(word: String): Option[ResumptionKind] = word match
    case "linear"    => Some(Linear)
    case "affine"    => Some(Affine)
    case "multishot" => Some(Multishot)
    case _           => None

  /** The effective resumption contract of an operation: abortive operations have none; otherwise the
    * uniform effect modifier wins, then an explicit operation modifier, then the affine default.
    */
  def effective(
      effect: Option[ResumptionKind],
      operation: Option[ResumptionKind],
      abortive: Boolean
  ): Option[ResumptionKind] =
    if abortive then None
    else Some(effect.orElse(operation).getOrElse(Affine))

/** The Fixed AST. Single hierarchy; every node carries a source span.
  *
  * `Tree` is sealed: every AST node is defined in this file, so the
  * typer gets exhaustiveness checking and the cardinality analyzer can
  * bound every node. The Phase 2.2 concrete-syntax-tree view
  * (`docs/plans/phase-2.1-incremental-parser.md` §5) should get its own
  * trait rather than implement `Tree`.
  */
sealed trait Tree:
  def span: Span

object Trees:

  /** Every direct subtree, also those of the holder records (`FnSig`, `Binding`, `Selection`), written by the compiler
    * from the declarations below, so a new field cannot be missed.
    */
  private val plated: Plated[Tree] = plate[Tree]

  /** The direct subtrees of `t`; of a function, its parameters and body only. The derivation does not look into
    * `CapReturnSpec`, an enum.
    */
  def children(t: Tree): List[Tree] =
    t match
      case f: FnLike                                   => f.params ++ f.body.toList
      case CapType(Some(CapReturnSpec.OfArg(a)), _)    => List(a)
      case CapType(Some(CapReturnSpec.Extends(cs)), _) => cs
      case _                                           => Plated.children(t)(using plated)

  /** `t` with `f` of each of its direct subtrees, a function's types included, in its place. */
  def mapChildren(t: Tree)(f: Tree => Tree): Tree =
    t match
      case CapType(Some(CapReturnSpec.OfArg(a)), at)    => CapType(Some(CapReturnSpec.OfArg(f(a))), at)
      case CapType(Some(CapReturnSpec.Extends(cs)), at) => CapType(Some(CapReturnSpec.Extends(cs.map(f))), at)
      case _                                            => plated.mapChildren(t, f)

  /** `t` and every tree below it, `t` first. */
  def subtrees(t: Tree): List[Tree] = t :: children(t).flatMap(subtrees)

  /** `t` without the ascriptions around it: `e is T` generates no code, so a reader of an expression's shape reads `e`
    * (`spec/type_system.md` Rule 5.11). A lane of a `par` ([[Lane]]) is read so too.
    */
  def bare(t: Tree): Tree =
    t match
      case Ascribed(e, _, _) => bare(e)
      case _                 => t

  /** A production that began but could not complete. `recovered` holds
    * whatever subtrees were built before the parser bailed; often empty.
    * The matching diagnostic carries the human-readable explanation.
    *
    * See spec/syntax_grammar.ebnf Appendix A.1 and
    * docs/plans/phase-2.1-incremental-parser.md §3.2. */
  final case class Error(recovered: List[Tree], span: Span) extends Tree

  final case class CompilationUnit(items: List[Tree], span: Span) extends Tree

  /** `use <dotted path> [satisfies <CapRef>]`. The path is a list of
    * identifier segments (not yet resolved). */
  /** A `use` declaration. `path` is the dotted prefix; if the import is
    * a brace-group like `use a.b.{X, Y}`, `selectors` lists the
    * grouped names — semantically equivalent to one UseDecl per name
    * sharing the prefix. Empty `selectors` means the path itself is the
    * single imported name. */
  final case class UseDecl(
      path: List[String],
      selectors: List[String],
      satisfies: Option[Tree],
      span: Span
  ) extends Tree

  /** A function-shaped declaration: the shape shared by free fns and
    * cap / effect / satisfies methods. The concrete type says where it sits.
    */
  sealed trait FnLike extends Tree:
    def sig: FnSig
    def name: String = sig.name
    def typeParamsHint: List[String] = sig.typeParamsHint
    def params: List[FnParam] = sig.params
    def returnType: Option[Tree] = sig.returnType
    def withClause: Option[Tree] = sig.withClause
    def body: Option[Tree] = sig.body
    def isConstant: Boolean = false

  /** The fields every `FnLike` shares. `returnType` is `None` when `-> T` is omitted (the typer defaults it to Unit).
    * `isRec`: written `rec fn` (`spec/type_system.md` Rule 7.4.h.2).
    */
  final case class FnSig(
      name: String,
      typeParamsHint: List[String],
      params: List[FnParam],
      returnType: Option[Tree],
      withClause: Option[Tree],
      body: Option[Tree],
      isRec: Boolean = false
  )

  /** Flat extractor over `FnSig`, so `FnLike` nodes match field by field:
    * `case FnDecl(name, hints, params, ret, w, body, span) =>`.
    */
  sealed abstract class FnLikeCompanion[T <: FnLike]:
    def unapply(t: T): (String, List[String], List[FnParam], Option[Tree], Option[Tree], Option[Tree], Span) =
      (t.name, t.typeParamsHint, t.params, t.returnType, t.withClause, t.body, t.span)

  /** The `fip` contract on a function (`spec/memory_management.md` §18): `fip` or `fip(strict)`. */
  enum Fip:
    case Plain, Strict

  /** Top-level or block-local `fn`, with its `fip` contract and visibility if declared. A constant, the top-level
    * `let name: T = e`, is one without parameters and effects (`spec/type_system.md` Rule 5.13).
    */
  final case class FnDecl(
      sig: FnSig,
      span: Span,
      fip: Option[Fip] = None,
      isPublic: Boolean = false,
      override val isConstant: Boolean = false
  ) extends FnLike
  object FnDecl extends FnLikeCompanion[FnDecl]

  /** A `cap` declaration. `valueParams` is the optional `(min: N, max: N)`
    * sugar (`cap Between(min: N is Ord, max: N) of N: ...`) that
    * desugars to `fn between(min: N is Ord, max: N) -> cap of N: ...`.
    * `ofParams` is the `of (...)` clause (type-level indices). */
  final case class CapDecl(
      name: String,
      valueParams: List[FnParam],
      ofParams: List[Tree],
      extendsList: List[Tree],
      body: List[Tree],
      span: Span,
      isPublic: Boolean = false,
      isSingular: Boolean = false
  ) extends Tree
  object CapDecl:
    def unapply(t: CapDecl): (String, List[FnParam], List[Tree], List[Tree], List[Tree], Span) =
      (t.name, t.valueParams, t.ofParams, t.extendsList, t.body, t.span)

  /** A `data` declaration. Variants and props are stored separately —
    * the parser knows which is which at dispatch time, so the AST
    * reflects that statically rather than mixing them in one List[Tree]
    * that consumers have to re-partition. */
  final case class DataDecl(
      name: String,
      ofParams: List[Tree],
      variants: List[DataVariant],
      props: List[PropDecl],
      span: Span,
      isPublic: Boolean = false
  ) extends Tree
  object DataDecl:
    def unapply(t: DataDecl): (String, List[Tree], List[DataVariant], List[PropDecl], Span) =
      (t.name, t.ofParams, t.variants, t.props, t.span)

  /** The one variant of `codata name` (`spec/type_system.md` §7.7): no program can write the name, so none builds or
    * matches a value of it. Its fields are the observations, each a function without parameters.
    */
  def codataVariant(name: String): String = s"$$$name"

  final case class EffectDecl(
      modifier: Option[ResumptionKind] = None,
      name: String,
      ofParams: List[Tree],
      members: List[Tree],
      span: Span,
      isPublic: Boolean = false
  ) extends Tree:
    def isLinear: Boolean = modifier.contains(ResumptionKind.Linear)
    def isAffine: Boolean = modifier.contains(ResumptionKind.Affine)
    def isMultishot: Boolean = modifier.contains(ResumptionKind.Multishot)
  object EffectDecl:
    def unapply(t: EffectDecl): (Boolean, String, List[Tree], List[Tree], Span) =
      (t.isLinear, t.name, t.ofParams, t.members, t.span)

  final case class TypeAlias(
      name: String,
      valueParams: List[FnParam],
      rhs: Tree,
      span: Span,
      isPublic: Boolean = false
  ) extends Tree
  object TypeAlias:
    def unapply(t: TypeAlias): (String, List[FnParam], Tree, Span) =
      (t.name, t.valueParams, t.rhs, t.span)

  final case class SatisfiesDecl(
      typeName: String,
      capRef: Tree,
      mappings: List[Tree],
      span: Span,
      isPublic: Boolean = false
  ) extends Tree
  object SatisfiesDecl:
    def unapply(t: SatisfiesDecl): (String, Tree, List[Tree], Span) =
      (t.typeName, t.capRef, t.mappings, t.span)

  /** Whether top-level declaration `t` is marked `pub` (`spec/compilation_model.md` Rule CM6.2). */
  def isPublic(t: Tree): Boolean = t match
    case d: FnDecl        => d.isPublic
    case d: CapDecl       => d.isPublic
    case d: DataDecl      => d.isPublic
    case d: EffectDecl    => d.isPublic
    case d: TypeAlias     => d.isPublic
    case d: SatisfiesDecl => d.isPublic
    case _                => false

  /** `name : Type (= default)?` — the shape shared by parameters and fields. */
  sealed trait Binder extends Tree:
    def binding: Binding
    def name: String = binding.name
    def typeAnn: Tree = binding.typeAnn
    def default: Option[Tree] = binding.default

  /** The fields every `Binder` shares. */
  final case class Binding(name: String, typeAnn: Tree, default: Option[Tree], isConsume: Boolean = false)

  /** Flat extractor over `Binding`: `case FnParam(name, typeAnn, default, span) =>`. */
  sealed abstract class BinderCompanion[T <: Binder]:
    def unapply(t: T): (String, Tree, Option[Tree], Span) = (t.name, t.typeAnn, t.default, t.span)

  /** A fn / lambda / `of (...)` value parameter. */
  final case class FnParam(binding: Binding, span: Span) extends Binder
  object FnParam extends BinderCompanion[FnParam]

  /** `fn` member of a cap, effect or satisfies block. An effect operation may carry its resumption modifier. */
  final case class InstanceMethod(
      sig: FnSig,
      span: Span,
      resumption: Option[ResumptionKind] = None
  ) extends FnLike
  object InstanceMethod extends FnLikeCompanion[InstanceMethod]

  /** The resumption modifier written on an operation-shaped member, if any. */
  def resumptionOf(m: FnLike): Option[ResumptionKind] = m match
    case im: InstanceMethod => im.resumption
    case _                  => None

  /** `Self.fn` member of a cap or satisfies block. */
  final case class StaticMethod(sig: FnSig, span: Span) extends FnLike
  object StaticMethod extends FnLikeCompanion[StaticMethod]

  /** The body of the short form of an equivalence, `prop m == Other.n` in a satisfaction (`spec/type_system.md`
    * Rule 6.2.h): member `m` of the satisfied capability and member `n` of `Other` are equivalent on the type.
    */
  final case class Equivalence(member: String, cap: String, other: String, span: Span) extends Tree

  /** The body of `assume prop transitive` or `assume prop Eq.transitive` in a satisfaction, without `:`
    * (`spec/stdlib.md` §4.7, Rule S4.8.a): the law `name` of `Eq`, `StrictPartialOrd`, `PartialOrd` or `Ord` (of `cap` where written) that
    * the type discharges is `assumed` for it, unless the prover proves or refutes it.
    */
  final case class LawRef(cap: Option[String], name: String, span: Span) extends Tree

  final case class PropDecl(
      name: String,
      body: Tree,
      span: Span,
      assumed: Boolean = false
  ) extends Tree

  final case class DataVariant(
      name: String,
      fields: List[FieldDecl],
      span: Span
  ) extends Tree

  /** A data-variant field. */
  final case class FieldDecl(binding: Binding, span: Span) extends Binder
  object FieldDecl extends BinderCompanion[FieldDecl]

  /** A `<source> as capCtor` item in a satisfies block; the type says what the source is. */
  sealed trait SatisfiesMapping extends Tree:
    def capCtor: String

  /** `Variant as capCtor`. */
  final case class ConstructorMapping(variant: String, capCtor: String, span: Span) extends SatisfiesMapping

  /** `Self as capCtor` — the satisfying type is itself the cap's value. */
  final case class SelfMapping(capCtor: String, span: Span) extends SatisfiesMapping

  /** `impossible as capCtor` — the cap constructor has no counterpart. */
  final case class ImpossibleMapping(capCtor: String, span: Span) extends SatisfiesMapping

  final case class Block(stmts: List[Tree], span: Span) extends Tree

  final case class LetExpr(pattern: Tree, init: Tree, span: Span) extends Tree

  final case class IfExpr(
      cond: Tree,
      thenBranch: Tree,
      elseBranch: Tree,
      span: Span
  ) extends Tree

  final case class MatchExpr(
      scrutinee: Tree,
      cases: List[MatchCase],
      span: Span
  ) extends Tree

  final case class MatchCase(
      pattern: Tree,
      guard: Option[Tree],
      body: Tree,
      span: Span
  ) extends Tree

  /** A `handle` expression. The optional `return(p) => …` clause is
    * stored separately from the operation clauses — well-formed input
    * has at most one. */
  final case class HandleExpr(
      subject: Tree,
      operationClauses: List[OperationClause],
      returnClause: Option[ReturnClause],
      span: Span
  ) extends Tree

  /** `Effect.op(params) => body`. `paramTypes` holds, per parameter, the type written on it
    * (`HandlerParam`, `spec/effects.md` Rule E6.1.a), or `None`; empty when no parameter has one. */
  final case class OperationClause(
      effect: String,
      op: String,
      params: List[Tree],
      body: Tree,
      span: Span,
      paramTypes: List[Option[Tree]] = Nil
  ) extends Tree

  final case class ReturnClause(param: Tree, body: Tree, span: Span) extends Tree

  /** Lambda. Params may carry optional type annotations and defaults. */
  final case class LambdaExpr(
      params: List[LambdaParam],
      body: Tree,
      span: Span
  ) extends Tree

  /** `name (: Type)? (= default)?` — a lambda parameter; `typeAnn` is `None`
    * when the type is left to inference.
    */
  final case class LambdaParam(name: String, typeAnn: Option[Tree], default: Option[Tree], span: Span) extends Tree

  /** `x.method(args)` (`args` = `Some(...)`), or `x.method` with no `(...)` (`args` = `None`) —
    * the grammar's zero-arg member form. The concrete type says what `x` is.
    */
  sealed trait MemberCall extends Tree:
    def selection: Selection
    def method: String = selection.method
    def args: Option[List[Tree]] = selection.args

  /** The fields every `MemberCall` shares: `.method(args)`. */
  final case class Selection(method: String, args: Option[List[Tree]])

  /** Flat extractor over `Selection`, given what the call is made on (`H`):
    * `case MethodCall(receiver, method, args, span) =>`.
    */
  sealed abstract class MemberCallCompanion[H, T <: MemberCall](target: T => H):
    def unapply(t: T): (H, String, Option[List[Tree]], Span) = (target(t), t.method, t.args, t.span)

  /** `recv.method(args)` / `recv.method` — a value receiver. */
  final case class MethodCall(receiver: Tree, selection: Selection, span: Span) extends MemberCall
  object MethodCall extends MemberCallCompanion[Tree, MethodCall](_.receiver)

  /** `T.member(args)` / `T.member` — the qualifier is a type name; the typer
    * decides between a static-method call and a variant construction.
    */
  final case class StaticCall(qualifier: String, selection: Selection, span: Span) extends MemberCall
  object StaticCall extends MemberCallCompanion[String, StaticCall](_.qualifier)

  /** Plain `f(args)` — a value-level function call. */
  final case class Apply(fn: Tree, args: List[Tree], span: Span) extends Tree

  /** Binary operators, by precedence level (lowest first). `symbol` is the source spelling. */
  enum BinOperator(val symbol: String):
    case Or extends BinOperator("||")
    case And extends BinOperator("&&")
    case Eq extends BinOperator("==")
    case Neq extends BinOperator("!=")
    case Lt extends BinOperator("<")
    case Le extends BinOperator("<=")
    case Gt extends BinOperator(">")
    case Ge extends BinOperator(">=")
    case Add extends BinOperator("+")
    case Sub extends BinOperator("-")
    case Mul extends BinOperator("*")
    case Div extends BinOperator("/")
    case Mod extends BinOperator("%")

  /** Prefix operators. `symbol` is the source spelling. */
  enum UnaryOperator(val symbol: String):
    case Neg extends UnaryOperator("-")
    case Not extends UnaryOperator("!")

  final case class BinOp(
      op: BinOperator,
      lhs: Tree,
      rhs: Tree,
      span: Span
  ) extends Tree

  final case class UnaryOp(
      op: UnaryOperator,
      operand: Tree,
      span: Span
  ) extends Tree

  /** `e is T` (Rule 5.11): `e` checked against the type `T`; no code of its own. */
  final case class Ascribed(expr: Tree, tpe: Tree, span: Span) extends Tree

  /** In the place of an ascription's type: the expression is a lane of the `par` at `of` (`spec/quantities.md` Rule
    * Q5.13.e.1). Like a type there it says something of the expression and is no part of its shape ([[bare]]). `whole`: it
    * is the call after the `par` itself, of a `tabulate` or a `fold`, and not one of several arguments.
    */
  final case class Lane(of: Span, span: Span, whole: Boolean = false) extends Tree

  /** Whether `t` is a call of a `tabulate`: a `par` before one makes it a lane as a whole, and its steps are what runs in
    * parallel (Rule Q5.13.e.2).
    */
  def tabulates(t: Tree): Boolean =
    t match
      case StaticCall(_, "tabulate", Some(_), _) => true
      case _                                     => false

  /** Whether `t` is a call of a `fold`, in whatever form: a `par` before one makes it a lane as a whole, and the rounds of
    * its loops are what runs in parallel (Rule Q5.13.e.3).
    */
  def folds(t: Tree): Boolean =
    t match
      case Apply(Ident("fold", _), _, _)     => true
      case MethodCall(_, "fold", Some(_), _) => true
      case StaticCall(_, "fold", Some(_), _) => true
      case Pipe(_, rhs, _)                   => folds(rhs)
      case _                                 => false

  /** In the place of an ascription's type: the expression is an `unfold` of data type `of`, written out as a call that
    * calls itself, since `why`, at `span` (`fixed.typer.Unfolding`).
    */
  final case class Built(of: String, why: String, span: Span) extends Tree

  final case class Pipe(lhs: Tree, rhs: Tree, span: Span) extends Tree

  final case class Ident(name: String, span: Span) extends Tree

  final case class IntLit(value: BigInt, span: Span) extends Tree
  final case class FloatLit(value: BigDecimal, span: Span) extends Tree
  final case class StringLit(value: String, span: Span) extends Tree

  /** The message of a diagnostic sink, `trace"a $x b"`: its texts, one more than the expressions between them. */
  final case class Interpolated(texts: List[String], args: List[Tree], span: Span) extends Tree
  final case class CharLit(value: Char, span: Span) extends Tree
  final case class BoolLit(value: Boolean, span: Span) extends Tree
  final case class UnitLit(span: Span) extends Tree

  final case class TupleExpr(elements: List[Tree], span: Span) extends Tree
  final case class ListExpr(elements: List[Tree], span: Span) extends Tree

  final case class StructLit(
      typeName: String,
      fields: List[(String, Tree)],
      span: Span
  ) extends Tree

  final case class Resume(value: Option[Tree], span: Span) extends Tree

  final case class Unreachable(message: Option[Interpolated], span: Span) extends Tree

  final case class ForallExpr(
      binders: List[FnParam],
      suchThat: Option[Tree],
      body: Tree,
      span: Span
  ) extends Tree

  final case class Implies(
      antecedent: Tree,
      consequent: Tree,
      span: Span
  ) extends Tree

  final case class WildcardPat(span: Span) extends Tree
  final case class BinderPat(name: String, span: Span) extends Tree
  final case class LiteralPat(value: Tree, span: Span) extends Tree
  final case class TuplePat(elements: List[Tree], span: Span) extends Tree

  /** `T.Variant(p1, p2, ...)` or, for a unit variant, `T.Variant` with no
    * fields — `hasArgList` distinguishes the two so the parser preserves
    * the source-level "no parens after a unit variant" rule. */
  final case class DataVariantPat(
      qualifier: Option[String],
      variant: String,
      fields: Option[List[Tree]],
      span: Span
  ) extends Tree

  final case class StructDestructurePat(
      typeName: String,
      fields: List[(String, Tree)],
      hasRest: Boolean,
      span: Span
  ) extends Tree

  final case class OrPat(left: Tree, right: Tree, span: Span) extends Tree

  /** `is C + D + ...` (anonymous capability bound). */
  final case class IsBound(caps: List[Tree], span: Span) extends Tree

  /** `N is C + D + ...` (named capability bound — introduces type variable N). */
  final case class NamedAlias(
      name: String,
      caps: List[Tree],
      span: Span
  ) extends Tree

  /** `Name of A` — a named reference, optionally with a type-arg. */
  sealed trait NamedRef extends Tree:
    def name: String
    def ofArg: Option[Tree]

  /** `C of A` — a capability reference. */
  final case class CapRef(name: String, ofArg: Option[Tree], span: Span) extends NamedRef

  /** `{C items}` — a summand with a block that renames or excludes members of `cap` (a `CapRef`,
    * spec/type_system.md Rule 6.2.f).
    */
  final case class AdaptedCap(cap: Tree, items: List[Tree], span: Span) extends Tree

  /** One item of a block: `m -> n` (both), `-m` (no `rename`), `-> n` (no `member`), or the merge `m == Other.n`
    * (`merge` holds `Other` and `n`, Rule 6.2.g).
    */
  final case class AdaptItem(
      member: Option[String],
      rename: Option[String],
      span: Span,
      merge: Option[(String, String)] = None
  ) extends Tree

  /** `E of A` — one effect in an `EffectRow` / `WithClause`. */
  final case class EffectBound(name: String, ofArg: Option[Tree], span: Span) extends NamedRef

  /** `lower_ident(args)` in is-bound position — a refinement-cap call. */
  final case class RefinementCall(
      name: String,
      args: List[Tree],
      span: Span
  ) extends Tree

  /** `T is g(a) else E`, the type of a parameter: a call that does not prove `refined` tests it, and performs `effect`
    * where it does not hold. The typer reads it before the names are resolved (`Requirements`).
    */
  final case class OrElse(refined: Tree, effect: Tree, span: Span) extends Tree

  /** Primitive type ref: `i64`, `String`, `bool`, etc. */
  final case class PrimitiveType(name: String, span: Span) extends Tree

  /** Bare type reference (uppercase ident, optionally with `of`). */
  final case class TypeRef(name: String, ofArg: Option[Tree], span: Span) extends Tree

  /** Function type `Lhs -> Rhs [with R]`. Lhs is either a single
    * TypeAtom-shape or a parenthesized type list. `names`: those of its parameters, `(k: u64, u64) -> R`, in
    * order; none where no parameter has one. */
  final case class ArrowType(
      lhs: Tree,
      rhs: Tree,
      withClause: Option[Tree],
      span: Span,
      names: List[Option[String]] = Nil
  ) extends Tree

  /** A parenthesised list of types, `(A, B, ...)`: an arrow's parameters (`(A, B) -> R`) or a
    * type's `of` arguments (`T of (A, B)`). A tuple in its own parentheses is one item of such a list. */
  final case class TupleArrowLhs(types: List[Tree], span: Span) extends Tree

  /** The unit type `()` — written as a 0-arity tuple in some positions. */
  final case class UnitType(span: Span) extends Tree

  /** The never type `!`. */
  final case class NeverType(span: Span) extends Tree

  /** `Self` or `Self of B`. */
  final case class SelfType(ofArg: Option[Tree], span: Span) extends Tree

  /** `cap of T` or `cap extends C` in any TypeExpr position. */
  final case class CapType(returnSpec: Option[CapReturnSpec], span: Span) extends Tree

  enum CapReturnSpec:
    case OfArg(arg: Tree)
    case Extends(caps: List[Tree])

  /** `(TypeExpr) of OfArg` — the explicit-binding HKT-application form
    * added in v0.4.5. */
  final case class ParenTypeApp(
      inner: Tree,
      ofArg: Tree,
      span: Span
  ) extends Tree

  final case class WithClause(row: Tree, span: Span) extends Tree

  /** `E + F + G` — a row of effects. */
  final case class EffectRow(effects: List[Tree], span: Span) extends Tree

end Trees
