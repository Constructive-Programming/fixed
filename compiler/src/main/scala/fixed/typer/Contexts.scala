package fixed.typer

import fixed.core.{SymbolId, Type}

/** Where a part stands in a value: each step to it, with the type of the value that it is a step into. */
type Path = List[(Origins.Step, Type)]

/** Local bindings overlay the global scope. Facts and enclosing lambda elements retain their defining scopes. `passed`:
  * the facts that code before gave because it did not stop, with that code. `callee` allows references to refined
  * functions in call position. `paths` traces pattern binders to the scrutinee. `receiving`: the enclosing operation
  * clause and whether it handles the prelude's Fail.fail. `elementLambda`: the lambda that takes elements. `filling`: the `tabulate` call whose arguments are typed;
  * `filled`: each position parameter of each enclosing `tabulate` lambda, the count it is below, the call and the scope
  * around it. `passing`: the lambdas passed for a parameter with a refined function type, by the call that is typed,
  * with that type's parameters; `met`: what each parameter of an enclosing such lambda met. `folding`, `steady`: a
  * [[Steady]] value's step, passed. `cases`: each callback of a derived `fold` or `para` that is typed, with the value
  * it takes apart and the path of each of its parameters that is a field of it. `seedBounds`: the bounds of the seed
  * components of an `unfold` step, by its seed parameter; `unfolding`: the step lambda whose arguments are being typed,
  * with those bounds. `inside`: the nested `fn`s and the lambdas with a name that the code is in, innermost first.
  */
final case class Context(
    local: Map[String, SymbolId],
    global: Map[String, SymbolId],
    owner: SymbolId,
    resume: Option[(Type, Type)] = None,
    facts: List[(fixed.ast.Tree, Map[String, SymbolId])] = Nil,
    passed: List[(fixed.ast.Tree, fixed.source.Span)] = Nil,
    elements: List[(SymbolId, Elem, Map[String, SymbolId])] = Nil,
    elementLambda: Option[(fixed.ast.Tree, Option[Elem], Option[Met])] = None,
    callee: Option[fixed.source.Span] = None,
    erased: Boolean = false,
    paths: Map[SymbolId, (SymbolId, Path)] = Map.empty,
    self: Option[Type] = None,
    receiving: Option[(fixed.ast.Tree, Boolean)] = None,
    filling: Option[fixed.ast.Trees.StaticCall] = None,
    filled: List[(SymbolId, fixed.ast.Tree, fixed.ast.Trees.StaticCall, Map[String, SymbolId])] = Nil,
    passing: List[(fixed.ast.Tree, List[(SymbolId, Met)])] = Nil,
    met: Map[SymbolId, Met] = Map.empty,
    folding: Option[(fixed.ast.Trees.LambdaExpr, String, Steady)] = None,
    steady: Map[SymbolId, Steady] = Map.empty,
    seedBounds: Map[SymbolId, List[SeedBound]] = Map.empty,
    unfolding: Option[(fixed.ast.Tree, List[SeedBound])] = None,
    cases: List[(fixed.ast.Tree, SymbolId, List[Option[Path]])] = Nil,
    body: Option[SymbolId] = None,
    inside: List[fixed.source.Span] = Nil
):
  /** The `fn` or the member's `body` that the code is in. */
  def caller: SymbolId = body.getOrElse(owner)

  def bind(name: String, id: SymbolId): Context =
    if name == "_" then this else copy(local = local.updated(name, id))

  def lookup(name: String): Option[SymbolId] =
    val found = local.get(name)
    if found.isDefined then found else global.get(name)

  def knowing(condition: fixed.ast.Tree): Context = copy(facts = (condition, local) :: facts)

  /** The scope innermost first, for signatures typed inside a body. */
  def frames: List[Map[String, SymbolId]] = List(local, global)

/** The refinements a value met, and the arguments of the call whose parameters they name, each with its scope. */
final case class Met(refinements: List[Type.RefinementType], args: List[Argument])

/** The value `init` in `scope` that a `fold` whose steps keep its size starts from, by the calls `relied` on. */
final case class Steady(init: fixed.ast.Tree, scope: Map[String, SymbolId], relied: List[fixed.ast.Tree])

/** A term in `scope`, shifted by `offset`: an initial component of an unfold seed, or a symbolic limit. */
final case class SeedTerm(tree: fixed.ast.Tree, scope: Map[String, SymbolId], offset: BigInt = BigInt(0))

/** A step bound `c <= base + delta * (limit - 1)` under a symbolic limit, when the step only runs for `limit >= 1`. */
final case class SeedStep(delta: BigInt, base: Either[BigInt, SeedTerm], limit: SeedTerm)

/** An integer component of an `unfold` seed, named `path` from it (`""`, `".0"` a tuple element, `".bit"` a field),
  * of type `vt`: constant or scoped `lower`/`upper` bounds, or a step bound under a symbolic limit.
  */
final case class SeedBound(
    path: String,
    vt: String,
    lower: Option[BigInt] = None,
    upper: Option[BigInt] = None,
    lowerFrom: Option[SeedTerm] = None,
    upperFrom: Option[SeedTerm] = None,
    step: Option[SeedStep] = None
)

/** A parameter with its argument and the scope of that. */
type Argument = (SymbolId, fixed.ast.Tree, Map[String, SymbolId])

/** A list's elements: values of `head` in `at`, or those builder `from`'s summary states; a call's `args` (`Ranges`). */
final case class Elem(
    head: fixed.ast.Tree,
    at: Context,
    args: List[(SymbolId, fixed.ast.Tree, Map[String, SymbolId])] = Nil,
    from: Option[SymbolId] = None
)
