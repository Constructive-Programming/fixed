package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}

/** The type side table, keyed by tree identity.
  *
  * Escape hatch (plan §3.1, §3.5): a `java.util.IdentityHashMap` behind a pure-looking interface.
  * Persistent maps keyed by a structural tree (or its packed span) dominated typer time. Writes
  * are only ever overwrites of the same key with the newer type: a failed overload trial types the
  * same argument trees the winning attempt then re-records, so no stale entry survives a call.
  */
final class TypeTable private (
    private val entries: java.util.IdentityHashMap[Tree, Type],
    resolutions: java.util.IdentityHashMap[Tree, Resolution],
    private val instances: java.util.IdentityHashMap[Tree, List[Type]],
    qualifieds: java.util.IdentityHashMap[Tree, Trees.MethodCall],
    expansions: java.util.IdentityHashMap[Tree, Tree],
    elements: java.util.IdentityHashMap[Tree, Elem],
    layers: java.util.IdentityHashMap[Tree, Elem],
    boundElements: java.util.HashMap[Int, Elem],
    private val selves: java.util.IdentityHashMap[Tree, Type],
    contexts: java.util.IdentityHashMap[Tree, fixed.typer.Context],
    private val clauses: java.util.IdentityHashMap[Tree, ClauseInfo],
    before: Option[TypeTable] = None
):
  def updated(tree: Tree, t: Type): TypeTable =
    val _ = entries.put(tree, t)
    this

  def get(tree: Tree): Option[Type] = Option(entries.get(tree)).orElse(Option(made.get(tree)))

  /** The types of the trees that the prover makes ([[fixed.props.PropFunctions]]), which are not among [[trees]]. */
  private val made = java.util.IdentityHashMap[Tree, Type]()

  def make(tree: Tree, t: Type): Unit =
    val _ = made.put(tree, t)

  /** Record the lexical typing context of `tree`, for the path facts an internal analysis reads. */
  def withContext(tree: Tree, ctx: fixed.typer.Context): TypeTable =
    val _ = contexts.put(tree, ctx)
    this

  def contextOf(tree: Tree): Option[fixed.typer.Context] = Option(contexts.get(tree))

  /** Record the resolved effect instance and signature of handler clause `tree`. */
  def withClause(tree: Tree, info: ClauseInfo): TypeTable =
    val _ = clauses.put(tree, info)
    this

  def clauseOf(tree: Tree): Option[ClauseInfo] = Option(clauses.get(tree))

  /** Whether some handler clause's information satisfies `p`. */
  def existsClause(p: ClauseInfo => Boolean): Boolean = clauses.values.stream.anyMatch(p(_))

  /** Record which member a call resolved to (the winner among candidates), or a nested `fn`'s symbol. */
  def resolved(tree: Tree, r: Resolution): TypeTable =
    val _ = resolutions.put(tree, r)
    this

  def resolution(tree: Tree): Option[Resolution] = Option(resolutions.get(tree))

  /** Record the instantiation of the capability whose member a call resolved to, where its receiver reaches that
    * capability at two (`spec/type_system.md` Rule 6.2.d); or of the type parameters of a function, at a use of it.
    */
  def instantiated(tree: Tree, at: List[Type]): TypeTable =
    if at.nonEmpty then
      val _ = instances.put(tree, at)
    this

  def instanceOf(tree: Tree): Option[List[Type]] = Option(instances.get(tree))

  /** The selected method's arrow retains the instantiated row, unlike the call's result type. */
  private val methodSignatures = java.util.IdentityHashMap[Trees.MemberCall, Type]()

  def recordMethod(call: Trees.MemberCall, signature: Type): Unit =
    val _ = methodSignatures.put(call, signature)

  def methodSignature(call: Trees.MemberCall): Option[Type] = Option(methodSignatures.get(call))

  /** The calls of the prelude's `Updating.tabulate`. */
  private val tabulates = java.util.IdentityHashMap[Tree, Unit]()

  def recordTabulate(call: Tree, is: Boolean): Unit = if is then tabulates.put(call, ()) else tabulates.remove(call)

  def isTabulate(call: Tree): Boolean = tabulates.containsKey(call)

  /** What the prover found of each read `a.at(i)` ([[Ranges.read]]). */
  private val reads = java.util.IdentityHashMap[Tree, ReadGoal]()

  def recordRead(read: Tree, goal: Option[ReadGoal]): Unit =
    val _ = goal.fold(reads.remove(read))(reads.put(read, _))

  def readOf(read: Tree): Option[ReadGoal] = Option(reads.get(read))

  /** What the prover found of each entry for reads of the callee's table at a call ([[ReadTables]]). */
  private val callee = java.util.IdentityHashMap[Tree, List[ReadGoal]]()

  def recordCallReads(call: Tree, goals: List[ReadGoal]): Unit =
    val _ = if goals.isEmpty then callee.remove(call) else callee.put(call, goals)

  def callReads(call: Tree): List[ReadGoal] = Option(callee.get(call)).getOrElse(Nil)

  /** A callback's consumer may use the expanded release effects where its producer takes Cleanup of T. */
  private val callbackTypes = java.util.IdentityHashMap[Tree, Type]()

  def recordCallback(tree: Tree, expected: Option[Type]): Unit =
    val _ = expected match
      case Some(t) => callbackTypes.put(tree, t)
      case None    => callbackTypes.remove(tree)

  def callbackType(tree: Tree): Option[Type] = Option(callbackTypes.get(tree))

  /** Record the type whose static member the call `T.m(…)` resolved to, `T` read as a type (`Self`, a parameter). */
  def staticOn(call: Tree, self: Type): TypeTable =
    val _ = selves.put(call, self)
    this

  def staticSelf(call: Tree): Option[Type] = Option(selves.get(call))

  /** Forget what an earlier typing of `call` recorded through [[staticOn]]: the table outlives a trial typing that
    * `choose` discards, and a branch that records no self must not read that trial's variables.
    */
  def unstatic(call: Tree): TypeTable =
    val _ = selves.remove(call)
    this

  /** Record that the qualified call `call` (`Stack.push(x, v)`) is the member call `as` (`x.push(v)`). */
  def qualify(call: Trees.StaticCall, as: Trees.MethodCall): TypeTable =
    val _ = qualifieds.put(call, as)
    this

  /** The member call a qualified call stands for (`spec/type_system.md` Rule 6.2.e). */
  def qualified(call: Tree): Option[Trees.MethodCall] = Option(qualifieds.get(call))

  /** The type parameters of a generic function value and what each is, at the callee of each call of one. */
  private val openings = java.util.IdentityHashMap[Tree, (Type.Generic, List[Type])]()

  def opened(callee: Tree, generic: Type.Generic, at: List[Type]): TypeTable =
    val _ = openings.put(callee, generic -> at)
    this

  def openingOf(callee: Tree): Option[(Type.Generic, List[Type])] = Option(openings.get(callee))

  /** Record that `short` is written out as `as`: the short form of an equivalence as the prop body it is
    * (`spec/type_system.md` Rule 6.2.h), a function where one generic otherwise is needed as a lambda (Rule 5.1.4).
    */
  def expand(short: Tree, as: Tree): TypeTable =
    val _ = expansions.put(short, as)
    this

  /** The written-out form of `short`, if it has one. */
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

  /** A table that holds what this one does, and grows apart from it. */
  def copied: TypeTable =
    def of[K, V](m: java.util.IdentityHashMap[K, V]) = java.util.IdentityHashMap[K, V](m)
    val table = TypeTable(
      of(entries),
      of(resolutions),
      of(instances),
      of(qualifieds),
      of(expansions),
      of(elements),
      of(layers),
      java.util.HashMap(boundElements),
      of(selves),
      of(contexts),
      of(clauses),
      Some(this)
    )
    table.methodSignatures.putAll(methodSignatures)
    table.tabulates.putAll(tabulates)
    table.reads.putAll(reads)
    table.callee.putAll(callee)
    table.callbackTypes.putAll(callbackTypes)
    table.openings.putAll(openings)
    table

  /** This table with `f` applied to each type in it. */
  def mapped(f: Type => Type): TypeTable =
    val table = copied
    table.entries.replaceAll((_, t) => f(t))
    table.instances.replaceAll((_, ts) => ts.map(f))
    table.selves.replaceAll((_, t) => f(t))
    table.clauses.replaceAll((_, c) =>
      c.copy(args = c.args.map(f), paramTypes = c.paramTypes.map(f), result = f(c.result))
    )
    table.made.putAll(made)
    table.methodSignatures.replaceAll((_, t) => f(t))
    table.callbackTypes.replaceAll((_, t) => f(t))
    table.openings.replaceAll((_, o) => (f(o._1) match { case g: Type.Generic => g; case _ => o._1 }, o._2.map(f)))
    table

  /** Every tree typed since the table was copied, in no particular order. */
  def trees: List[Tree] =
    entries.keySet.toArray(Array.empty[Tree]).toList.filterNot(t => before.exists(_.entries.containsKey(t)))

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
      java.util.IdentityHashMap[Tree, Type](),
      java.util.IdentityHashMap[Tree, fixed.typer.Context](),
      java.util.IdentityHashMap[Tree, ClauseInfo]()
    )
