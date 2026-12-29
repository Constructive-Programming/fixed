package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*

/** The types that the bodies of the program's `fn`s and constants give their anonymous results (`-> is Show`,
  * `spec/type_system.md` Rule 5.1.2): a body that returns a value of a concrete type fixes the choice point to that
  * type. The typer first checks the program with each such result known by its bound alone, so no use may rely on more;
  * the types that later phases read then come from the same program with the concrete result in the signature.
  */
private[typer] object Results:

  /** The top-level `fn`s among `items` whose result in `s` still has a bound that the body's type settles, each with the
    * result it has then; with `params`, a type parameter of the `fn` settles one too.
    */
  def settled(s: TyperState, items: List[Tree], params: Boolean): Map[SymbolId, Type] =
    items.collect { case fn: Trees.FnDecl => fn }.flatMap { fn =>
      for
        id <- s.symbols.scope.get(fn.name) if s.symbols(id).kind == SymKind.Fn
        case Type.ArrowType(_, declared, _) <- Some(s.symbols(id).info)
        if declared.unresolved
        body <- fn.body

        /** A literal takes the type of another branch, so it is asked last. */
        (literals, others) = Ranges.tails(body).partition(Ranges.isLiteral)
        ret = (others ++ literals).flatMap(s.typeOf).foldLeft(declared)(met(s.symbols, params)) if ret != declared
      yield id -> ret
    }.toMap

  /** `table` with the results `found` in the signatures of their `fn`s. */
  def in(table: SymbolTable, found: Map[SymbolId, Type]): SymbolTable =
    found.foldLeft(table) { case (t, (id, ret)) =>
      t(id).info match
        case a: Type.ArrowType => t.refine(id, a.copy(rhs = ret))
        case _                 => t
    }

  /** `declared` with each bound that a concrete part of `actual` stands for replaced by that part. */
  private def met(table: SymbolTable, params: Boolean)(declared: Type, actual: Type): Type =
    val param = actual match
      case Type.TypeRef(p, _) => table(p).kind == SymKind.TypeParam
      case _                  => false
    if Typer.isBound(declared) then
      if actual.unresolved || param && !params || actual.contains(Type.NeverType) then declared else actual
    else
      (declared, actual) match
        case (Type.TypeRef(d, xs), Type.TypeRef(e, ys)) if d == e && xs.sizeIs == ys.size =>
          Type.TypeRef(d, xs.zip(ys).map(met(table, params)))
        case (Type.TupleType(xs), Type.TupleType(ys)) if xs.sizeIs == ys.size =>
          Type.TupleType(xs.zip(ys).map(met(table, params)))
        case _ => declared
