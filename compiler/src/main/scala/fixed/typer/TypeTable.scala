package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Elem, SymbolId, Type}

/** The type side table, keyed by tree identity.
  *
  * Escape hatch (plan §3.1, §3.5): a `java.util.IdentityHashMap` behind a pure-looking interface.
  * Persistent maps keyed by a structural tree (or its packed span) dominated typer time. Writes
  * are only ever overwrites of the same key with the newer type: a failed overload trial types the
  * same argument trees the winning attempt then re-records, so no stale entry survives a call.
  */
final class TypeTable private (
    entries: java.util.IdentityHashMap[Tree, Type],
    resolutions: java.util.IdentityHashMap[Tree, Resolution],
    instances: java.util.IdentityHashMap[Tree, List[Type]],
    qualifieds: java.util.IdentityHashMap[Tree, Trees.MethodCall],
    expansions: java.util.IdentityHashMap[Tree, Tree],
    elements: java.util.IdentityHashMap[Tree, Elem],
    layers: java.util.IdentityHashMap[Tree, Elem],
    boundElements: java.util.HashMap[Int, Elem],
    selves: java.util.IdentityHashMap[Tree, Type]
):
  def updated(tree: Tree, t: Type): TypeTable =
    val _ = entries.put(tree, t)
    this

  def get(tree: Tree): Option[Type] = Option(entries.get(tree))

  /** Record which member a call resolved to (the winner among candidates), or a nested `fn`'s symbol. */
  def resolved(tree: Tree, r: Resolution): TypeTable =
    val _ = resolutions.put(tree, r)
    this

  def resolution(tree: Tree): Option[Resolution] = Option(resolutions.get(tree))

  /** Record the instantiation of the capability whose member a call resolved to, where its receiver reaches that
    * capability at two (`spec/type_system.md` Rule 6.2.d).
    */
  def instantiated(tree: Tree, at: List[Type]): TypeTable =
    if at.nonEmpty then
      val _ = instances.put(tree, at)
    this

  def instanceOf(tree: Tree): Option[List[Type]] = Option(instances.get(tree))

  /** Record the type whose static member the call `T.m(…)` resolved to, `T` read as a type (`Self`, a parameter). */
  def staticOn(call: Tree, self: Type): TypeTable =
    val _ = selves.put(call, self)
    this

  def staticSelf(call: Tree): Option[Type] = Option(selves.get(call))

  /** Record that the qualified call `call` (`Stack.push(x, v)`) is the member call `as` (`x.push(v)`). */
  def qualify(call: Trees.StaticCall, as: Trees.MethodCall): TypeTable =
    val _ = qualifieds.put(call, as)
    this

  /** The member call a qualified call stands for (`spec/type_system.md` Rule 6.2.e). */
  def qualified(call: Tree): Option[Trees.MethodCall] = Option(qualifieds.get(call))

  /** Record that the short form of an equivalence `short` is the prop body `as` (`spec/type_system.md` Rule 6.2.h). */
  def expand(short: Tree, as: Tree): TypeTable =
    val _ = expansions.put(short, as)
    this

  /** The written-out form of the short form of an equivalence. */
  def expanded(short: Tree): Option[Tree] = Option(expansions.get(short))

  /** The elements of the list `tree` evaluates to, where the typer knows them ([[Ranges]]); a
    * lambda's are its body's, as a `map` function.
    */
  def withElements(tree: Tree, e: Elem): TypeTable =
    val _ = elements.put(tree, e)
    this

  def elementsOf(tree: Tree): Option[Elem] = Option(elements.get(tree))

  /** The element a `List.Cons(h, _)` call gives, for the `unfold` whose step returns it. */
  def withLayer(tree: Tree, e: Elem): TypeTable =
    val _ = layers.put(tree, e)
    this

  def layerOf(tree: Tree): Option[Elem] = Option(layers.get(tree))

  /** The elements of the list a `let` binds, or a builder `fn` returns (its parameters free). */
  def withBound(id: SymbolId, e: Elem): TypeTable =
    val _ = boundElements.put(id.toInt, e)
    this

  def boundOf(id: SymbolId): Option[Elem] = Option(boundElements.get(id.toInt))

  /** Every typed tree, in no particular order. */
  def trees: List[Tree] = entries.keySet.toArray(Array.empty[Tree]).toList

object TypeTable:
  def empty: TypeTable =
    TypeTable(
      java.util.IdentityHashMap[Tree, Type](1024),
      java.util.IdentityHashMap[Tree, Resolution](256),
      java.util.IdentityHashMap[Tree, List[Type]](),
      java.util.IdentityHashMap[Tree, Trees.MethodCall](),
      java.util.IdentityHashMap[Tree, Tree](),
      java.util.IdentityHashMap[Tree, Elem](),
      java.util.IdentityHashMap[Tree, Elem](),
      java.util.HashMap[Int, Elem](),
      java.util.IdentityHashMap[Tree, Type]()
    )
