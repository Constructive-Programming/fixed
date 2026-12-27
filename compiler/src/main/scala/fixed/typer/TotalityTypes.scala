package fixed.typer

import fixed.ast.Tree
import fixed.core.{SymKind, SymbolId, SymbolTable, Type, TypeF}

import Totality.Node

/** Type-shape helpers shared by the totality graph and its concrete inference. */
private[typer] trait TotalityTypes:
  protected def symbols: SymbolTable
  protected def depth: Int

  /** Whether `t` has no unsolved variable, bound or never type; a bare type parameter is allowed
    * where `bareParam` says so, and a type parameter applied to arguments is not. */
  private def shapeOk(t: Type, bareParam: Boolean): Boolean =
    import TypeF.*
    !t.any {
      case TypeRefF(q, args) if symbols(q).kind == SymKind.TypeParam => args.nonEmpty || !bareParam
      case _: (TypeVarF | AppliedVarF[?] | IsBoundF[?] | CapRefF[?] | CapTypeF[?]) | NeverTypeF => true
    }

  /** Whether `t` can be recorded in `instances` within the depth bound: concrete data and primitive types,
    * tuples and type parameters, without unsolved variables or bounds. */
  protected def trackable(t: Type): Boolean = t.depth <= depth && shapeOk(t, bareParam = true)

  /** Whether `t` names no type parameter, unsolved variable or bound. */
  protected def closed(t: Type): Boolean = shapeOk(t, bareParam = false)

  protected def isField(r: Resolution): Boolean =
    r match
      case _: Resolution.Field => true
      case _                   => false

  /** The parameter of `l`, an argument of the member `m` of a value of type `of`, that gets the parts of the value
    * (Rule 7.4.h, point 1): the bodies that the prelude gives its own types hand out nothing else.
    */
  protected def handed(m: Option[Resolution], of: Option[Type], l: fixed.ast.Trees.LambdaExpr): Option[String] =
    (m, of) match
      case (Some(Resolution.CapMember(_, member)), Some(Type.TypeRef(d, _)))
          if !symbols.preludeName(d).isEmpty && handing(symbols.preludeName(symbols(member).owner)) =>
        (if symbols(member).name == "fold" then l.params.lastOption else l.params.headOption).map(_.name)
      case _ => None

  private val handing = Set("Folding", "Functor", "Filtering")

  protected def dataParamsOf(h: Type): List[SymbolId] =
    h match
      case Type.TypeRef(d, _) if symbols(d).kind == SymKind.Data => symbols.typeParamsOf(d)
      case _                                                     => Nil

  /** Whether `n` is an uninstantiated body of a generic data, capability or method. */
  protected def genericBase(n: Totality.Node): Boolean =
    n match
      case Totality.Node.Body(h, m, at) if at.isEmpty =>
        dataParamsOf(h).nonEmpty || symbols.typeParamsOf(symbols(m).owner).nonEmpty || ownParams(m).nonEmpty
      case _ => false

  protected def ownParams(m: SymbolId): List[SymbolId] = (Members.paramTypes(symbols(m).info) ++ returned(m)).flatMap(
    typeParams
  ).filter(symbols(_).owner == m)

  protected def returned(f: SymbolId): Option[Type] =
    symbols(f).info match
      case Type.ArrowType(_, r, _) => Some(r)
      case _                       => None

  /** A type parameter applied to no arguments. */
  protected object Param:
    def unapply(t: Type): Option[SymbolId] =
      t match
        case Type.TypeRef(q, Nil) if symbols(q).kind == SymKind.TypeParam => Some(q)
        case _                                                            => None

  /** A data type at any arguments. */
  protected object Data:
    def unapply(t: Type): Boolean =
      t match
        case Type.TypeRef(id, _) => symbols(id).kind == SymKind.Data
        case _                   => false

  protected def typeParams(t: Type): List[SymbolId] =
    t.folded { case TypeF.TypeRefF(q, Nil) if symbols(q).kind == SymKind.TypeParam => List(q) }

  /** Whether a call on a value of type `t` goes through a capability table: a type parameter or `is C`. */
  protected def abstractType(t: Type): Boolean =
    t match
      case Type.TypeRef(q, _) => symbols(q).kind == SymKind.TypeParam
      case _: Type.IsBound    => true
      case _                  => false

  /** The type each type parameter of parameter type `p` stands for in argument type `a`, where their shapes agree. */
  protected def matching(p: Type, a: Type): List[(SymbolId, Type)] =
    (p, a) match
      case (Param(q), _)                                                                   => List(q -> a)
      case (Type.TypeRef(x, _), Type.TypeRef(y, _)) if x != y                              => Nil
      case _ if p.productPrefix == a.productPrefix && p.children.sizeIs == a.children.size =>
        p.children.zip(a.children).flatMap(matching(_, _))
      case _ => Nil

  protected def withAt(base: Node, own: Map[SymbolId, Type]): Node =
    base match
      case Node.Fn(id, at)     => Node.Fn(id, at ++ own)
      case Node.Body(h, m, at) => Node.Body(h, m, at ++ own)
      case other               => other

  protected def methodParams(m: SymbolId): Boolean =
    symbols(m).kind != SymKind.Fn &&
      (Members.paramTypes(symbols(m).info) ++ returned(m)).flatMap(typeParams).exists(q =>
        symbols(q).owner == m
      )

  /** Function `f`'s parameter types, each with the trees at a use of it that pass a type there: the argument at its
    * position (skipping the receiver for an instance method), and for its result the call itself (`result`), whose
    * type is the one its context expects.
    */
  protected def passing(f: SymbolId, args: List[Tree], result: Option[Tree]): List[(Type, Option[Tree])] =
    val actual = if symbols(f).kind == SymKind.Method then args.drop(1) else args
    Members.paramTypes(symbols(f).info).zipWithIndex.map((p, j) => p -> actual.lift(j)) ++
      returned(f).map(_ -> result)
