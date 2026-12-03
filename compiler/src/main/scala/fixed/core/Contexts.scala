package fixed.core

/** Lexical typing context: body bindings (`local`) over the top-level scope (`global`), so a
  * binding copies only the small local map. `resume` is set inside a handler clause. `facts`: the
  * conditions that hold here, each with the scope its names resolve in (`spec/effects.md` E3.6.d).
  * `elements`: enclosing lambda parameters that are elements ([[Elem]]), each with the scope
  * around its lambda; `elementLambda`: the next such lambda. `callee`: where the name a call applies is
  * written, the one place a `fn` with a refined parameter may be named (`Ranges.reference`). `erased`: inside a prop
  * body, of quantity 0 (Rule P4.2). `paths`: `match` binders as paths of the scrutinee (`typer.Guards`). `self`: in a
  * default or `satisfies` body, the symbol whose static members `Self.m(…)` calls, and the type `Self` is there.
  */
final case class Context(
    local: Map[String, SymbolId],
    global: Map[String, SymbolId],
    owner: SymbolId,
    resume: Option[(Type, Type)] = None,
    facts: List[(fixed.ast.Tree, Map[String, SymbolId])] = Nil,
    elements: List[(SymbolId, Elem, Map[String, SymbolId])] = Nil,
    elementLambda: Option[(fixed.ast.Tree, Elem)] = None,
    callee: Option[fixed.util.Span] = None,
    erased: Boolean = false,
    paths: Map[SymbolId, (SymbolId, String)] = Map.empty,
    self: Option[(SymbolId, Type)] = None
):
  def bind(name: String, id: SymbolId): Context = copy(local = local.updated(name, id))

  def lookup(name: String): Option[SymbolId] =
    val found = local.get(name)
    if found.isDefined then found else global.get(name)

  def knowing(condition: fixed.ast.Tree): Context = copy(facts = (condition, local) :: facts)

  /** The scope innermost first, for signatures typed inside a body. */
  def frames: List[Map[String, SymbolId]] = List(local, global)

/** A list's elements: values of `head` in `at`, or those builder `from`'s summary states; a call's `args` (`Ranges`). */
final case class Elem(
    head: fixed.ast.Tree,
    at: Context,
    args: List[(SymbolId, fixed.ast.Tree, Map[String, SymbolId])] = Nil,
    from: Option[SymbolId] = None
)
