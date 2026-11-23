package fixed.core

/** Lexical typing context: body bindings (`local`) over the top-level scope (`global`), so a
  * binding copies only the small local map. `resume` is set inside a handler clause. `facts`: the
  * conditions that hold here, each with the scope its names resolve in (`spec/effects.md` E3.6.d).
  */
final case class Context(
    local: Map[String, SymbolId],
    global: Map[String, SymbolId],
    owner: SymbolId,
    resume: Option[(Type, Type)] = None,
    facts: List[(fixed.ast.Tree, Map[String, SymbolId])] = Nil
):
  def bind(name: String, id: SymbolId): Context = copy(local = local.updated(name, id))

  def lookup(name: String): Option[SymbolId] =
    val found = local.get(name)
    if found.isDefined then found else global.get(name)

  def knowing(condition: fixed.ast.Tree): Context = copy(facts = (condition, local) :: facts)

  /** The scope innermost first, for signatures typed inside a body. */
  def frames: List[Map[String, SymbolId]] = List(local, global)
