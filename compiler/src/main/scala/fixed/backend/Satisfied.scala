package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.typer.{Imports, Members, Merges, Stdlib, TyperPhase}
import fixed.util.{DiagCode, Span}

/** The method bodies of `satisfies` declarations (`spec/type_system.md` §8.3), lowered as functions
  * of their own: a call of the member on a data or scalar type that has one, and the member's entry in that
  * type's capability table, run the body. The program's bodies take the place of what the compiler
  * would generate; the prelude's fill only members it generates nothing for, since a generated
  * `fold`, `length` or `find` on a list computes what the prelude's body computes, in a loop.
  * Since prelude bodies are lowered in the prelude's scope, the trait also holds which top-level
  * scope the code being lowered runs in, for all of `Lower`.
  */
/** How a sequence type reaches its `Sequencing` table, and the hidden parameters of that access. */
final private[backend] case class SeqAccess(table: Atom, holder: SymbolId, params: List[Atom.Var])

private[backend] trait Satisfied extends Generated:
  this: Lower =>

  /** The types a call with argument types `args` and result type `result` gives `member`'s own type parameters. */
  protected def ownTypeArgs(member: SymbolId, args: List[Type], result: Type): Map[SymbolId, Type] =
    val (declared, ret) = TypeOps.signature(symbols(member).info)
    val own = symbols.typeParamsOf(member).toSet
    (declared.zip(args) :+ (ret -> result)).foldLeft(Map.empty[SymbolId, Type])((acc, dc) =>
      TypeOps.solve(own, dc._1, dc._2, acc)
    )

  /** The type such a call gives `member`'s own type parameter, if any; `()` where nothing fixes it. */
  protected def ownTypeArg(member: SymbolId, args: List[Type], result: Type): Option[Type] =
    symbols.typeParamsOf(member).headOption.map(ownTypeArgs(member, args, result).getOrElse(_, Type.UnitType))

  /** Whether the code being lowered is the prelude's: a prelude function or `satisfies` body. */
  protected lazy val inPrelude = scala.util.DynamicVariable(false)

  /** The call whose prelude body is being lowered in its place ([[bodyInPlace]]): what its checks and aborts name as
    * their position.
    */
  protected lazy val calledAt = scala.util.DynamicVariable(Option.empty[Span])

  /** The top-level scope of the code being lowered. */
  protected def globals: Map[String, SymbolId] = symbols.scopeFor(inPrelude.value)

  /** The first capability of the type the typer gave `t`, aliases expanded. */
  protected def capOf(t: fixed.ast.Tree): Option[SymbolId] =
    Members.expandAliases(
      symbols,
      unit.typeOf(t) match
        case Some(Type.IsBound(bs)) => bs
        case other                  => other.toList
    ).collectFirst { case Type.CapRef(c, _, _) => c }

  /** The top-level items of the unit's own source. */
  private lazy val unitItems: List[fixed.ast.Tree] =
    unit.tree.toList.flatMap { case Trees.CompilationUnit(items, _) => items; case _ => Nil }

  /** A typed `satisfies` method body, the member it was written for, its capability's arguments as
    * declared, and whether it is the prelude's; or the default body of a capability's member (Rule 6.1), typed with
    * `Self` the capability's own bound, at the arguments the satisfaction gives that capability.
    */
  private case class Body(
      member: SymbolId,
      cap: SymbolId,
      capArgs: List[Type],
      fn: Trees.FnLike,
      prelude: Boolean,
      default: Boolean = false,
      from: Option[String] = None
  )

  /** The bodies by satisfying type (a data type at no arguments, or a scalar type) and the
    * capability member each defines; a program body replaces a prelude body for the same pair. Where a type's
    * satisfactions give one member two bodies, which the typer admits only where they are shown equivalent
    * (`spec/type_system.md` Rule 6.2.c), the body of the member's own capability is taken, else that of the capability
    * declared first: the choice by cost is not built.
    */
  private lazy val satisfactionBodies: Map[(Type, SymbolId), Body] =
    val own = unitItems
    val prelude = TyperPhase.preludeSatisfactions
    val written = (for
      typing <- unit.typing.toList
      case d @ Trees.SatisfiesDecl(typeName, Trees.CapRef(capName, _, _), methods, _) <- prelude ++ own
      fromPrelude = prelude.exists(_ eq d)
      visible = symbols.scopeFor(fromPrelude)
      self <- visible.get(typeName).filter(symbols(_).kind == SymKind.Data).map(Type.TypeRef(_, Nil))
        .orElse(Some(Type.PrimType(typeName)).filter(Scalars.scalar(_).isDefined)).toList
      cap <- visible.get(capName).flatMap(symbols.capability).toList
      capArgs = symbols.satisfactionsOf(self).collectFirst { case Type.CapRef(`cap`, as, _) => as }
      case fn: Trees.FnLike <- methods if fn.body.isDefined
      entry <- typing.members.definedBy(cap, kindOf(fn), fn.name).take(1)
    yield (self, unit.identity(entry.member.id)) ->
      Body(entry.member.id, cap, capArgs.getOrElse(Nil), fn, fromPrelude)).groupMapReduce(_._1)(_._2)(preferred)
    (defaultBodies.toList ++ importedBodies ++ written.toList).groupMapReduce(_._1)(_._2)(preferred)

  /** The bodies that dependency packages export: such a [[Body]] has no code here, and is called in package `from`. */
  private def importedBodies: List[((Type, SymbolId), Body)] =
    for
      typing <- unit.typing.toList
      s <- imported
      (m, fn) <- s.members(typing.members)
    yield (s.self, unit.identity(m.id)) -> Body(m.id, s.cap, s.args, fn, prelude = false, from = Some(s.pkg))

  private lazy val imported = Imports.satisfactions(symbols, unit.externalModules)

  /** The default bodies of the capabilities (Rule 6.1), by member, and whether the capability is the prelude's
    * (`Numeric`'s `checked…`, `spec/stdlib.md` §4.9).
    */
  private lazy val defaults: Map[SymbolId, (Trees.FnLike, Boolean)] =
    (for
      (items, prelude) <- List(unitItems -> false, Stdlib.prelude -> true)
      case d: Trees.CapDecl <- items
      fn <- d.body.collect { case f: Trees.FnLike if f.body.isDefined => f }
      cap <- symbols.scopeFor(prelude).get(d.name).toList if symbols(cap).kind == SymKind.Cap
      m <- symbols.membersOf(cap).find(m => m.kind == kindOf(fn) && m.name == fn.name)
    yield m.id -> (fn, prelude)).toMap

  /** For each program's satisfaction, and those of the packed array, the default of each member its capability reaches, at the arguments that
    * capability has there; a written body of the same member, in any block of the type, replaces it.
    */
  private def defaultBodies: Map[(Type, SymbolId), Body] =
    val own =
      for
        typing <- unit.typing.toList
        case d: Trees.SatisfiesDecl <- TyperPhase.preludeSatisfactions.filter(Satisfied.packed) ++ unitItems
        self = Merges.named(symbols, d.typeName)
        cap <- Merges.capOf(typing, d).toList
      yield (self, cap, symbols.satisfactionsOf(self).collectFirst { case Type.CapRef(`cap`, as, _) => as })
    (for
      (self, cap, stated) <- own ++ imported.map(s => (s.self, s.cap, Some(s.args)))
      if dataOf(self).isDefined || builtInType(self)
      args = stated.getOrElse(Nil)
      outer = symbols.typeParamsOf(cap).zip(args).toMap
      (c, w) <- Tables.reachedWith(symbols, cap)
      m <- symbols.membersOf(c)
      (fn, prelude) <- defaults.get(m.id)
    yield (self, unit.identity(m.id)) ->
      Body(m.id, c, w.fold(args)(_.map(_.substituted(outer))), fn, prelude, default = true))
      .groupMapReduce(_._1)(_._2)(preferred)

  /** A `Self.fn` body defines a static member. */
  private def kindOf(fn: Trees.FnLike): SymKind = fn match
    case _: Trees.StaticMethod => SymKind.StaticMethod
    case _                     => SymKind.Method

  /** Of two bodies for one member and type: a program's over the prelude's, a written one over a program capability's
    * default, then the one [[satisfactionBodies]] says.
    */
  private def preferred(a: Body, b: Body): Body =
    def rank(x: Body) =
      (x.prelude, x.default, x.from.isDefined, x.cap != symbols(unit.identity(x.member)).owner, x.cap.toInt)
    List(a, b).minBy(rank)

  /** `B005` at the last satisfaction the program declares for a type whose satisfactions reach one
    * capability at two instantiations, directly or through `extends` (`Both satisfies Holder of u8`
    * and `Holder of String`): the typer admits it (`spec/type_system.md` Rule 6.2.d), but a type's
    * bodies and tables are kept per capability, so one instantiation would serve the other's calls.
    */
  protected def twoInstantiations(): Unit =
    val own = unitItems
    own.collect { case d: Trees.SatisfiesDecl => d }.groupBy(_.typeName).values.map(_.maxBy(_.span.start)).foreach {
      d =>
        val self = Merges.named(symbols, d.typeName)
        val reached =
          Members.expandAliases(symbols, symbols.satisfactionsOf(self)).collect { case Type.CapRef(root, args, _) =>
            val outer = symbols.typeParamsOf(root).zip(args).toMap
            Tables.reachedWith(symbols, root).map((c, w) => c -> w.fold(args)(_.map(_.substituted(outer))))
          }.flatten.distinct
        reached.groupBy(_._1).collect { case (cap, at) if at.sizeIs > 1 => cap }.toList.sortBy(_.toInt).foreach { cap =>
          problems += problem(
            DiagCode.B005,
            d.span,
            s"${d.typeName} satisfies ${symbols(cap).name} at two instantiations, which the backend does not " +
              "support yet: a type's bodies and tables are kept per capability"
          )
        }
    }

  /** The body of `member` for the satisfying type `head`: by the member's identity, so that a body
    * written for a member that a child capability restates serves both (`spec/type_system.md` Rule 6.2.c).
    */
  private def bodyOf(head: Type, member: SymbolId): Option[Body] = satisfactionBodies.get((head, unit.identity(member)))

  /** The type `satisfies` bodies of a value of type `t` are keyed by: its data type at no arguments, or a scalar
    * type or `String`, whose program's bodies replace the compiler's.
    */
  protected def satisfier(t: Type): Option[Type] =
    dataOf(t).map((d, _) => Type.TypeRef(d, Nil)).orElse(Option.when(builtInType(t))(t))

  /** A scalar type or `String`: a type whose members the compiler provides. */
  private def builtInType(t: Type): Boolean = Scalars.scalar(t).isDefined || isByteBuffer(t)

  /** Whether `t` has a `satisfies` body for `member` that is the prelude's exactly when `fromPrelude`
    * and that the compiler does not provide in its place on a scalar (`Tables.builtIn`).
    */
  protected def hasBody(t: Type, member: SymbolId, fromPrelude: Boolean): Boolean =
    satisfier(t).exists(s => bodyOf(s, member).exists(_.prelude == fromPrelude)) &&
      (!fromPrelude || !builtIn(t, member))

  /** A call of `member`'s body on a value of type `t` that does not go through a generated member
    * ([[member]]): on a scalar type, of a static member, or for a member with several type parameters of its own, which
    * the call's argument and result types fix. Returns the function and its hidden arguments.
    */
  protected def directBody(
      t: Type,
      member: SymbolId,
      argTypes: List[Type],
      result: Type
  ): Option[(String, List[Atom])] =
    val own = symbols.typeParamsOf(member)
    if dataOf(t).isDefined && own.sizeIs <= 1 && symbols(member).kind == SymKind.Method then None
    else
      val rs = own.map(ownTypeArgs(member, argTypes, result).getOrElse(_, Type.UnitType))
      val args = dataOf(t).fold(Nil)(_._2)
      satisfier(t).flatMap(satisfactionBody(_, member, args, rs)).map(_ -> bodyHidden(args ++ rs))

  /** The static member `method` of `t` with a body, the program's (`u8.parse`, `D.make`) or the prelude's
    * (`Raster`'s `tabulate`).
    */
  protected def ownStatic(t: Type, method: String): Option[SymbolId] =
    val members = Members.statics(unit.typing.get, t, method)
    members.find(hasBody(t, _, fromPrelude = false)).orElse(members.find(hasBody(t, _, fromPrelude = true)))

  /** The program's own `eq`, `lt` or `le` on scalar `t`, which `==`, `<` and `<=` run there (Rule S4.9.f). */
  protected def ownScalar(t: Type, name: String): Option[List[Atom] => Rhs] =
    comparisons.get(name).flatMap(ownMember(t, _, name))
      .map((f, ws) => args => Rhs.Call(f, ws ++ args, runtime = false))

  private val comparisons = Map("eq" -> "Eq", "lt" -> "StrictPartialOrd", "le" -> "PartialOrd")

  /** The program's body of the prelude's member `cap.name` on a scalar or `String` `t`, which replaces the compiler's
    * on every path (owner's decision of 2026-12-01, evening, item 12), with its hidden arguments; a member without
    * type parameters of its own, as `show` and the comparisons are.
    */
  private def ownMember(t: Type, cap: String, name: String) =
    for
      c <- symbols.prelude.get(cap)
      m <- symbols.membersOf(c).find(_.name == name) if hasBody(t, m.id, fromPrelude = false)
      r <- directBody(t, m.id, Nil, Type.UnitType)
    yield r

  /** `op` on two scalars of type `t`: by [[ownScalar]], else the compiler's. */
  protected def scalarTest(t: Type, name: String, op: PrimOp, args: List[Atom]): Rhs =
    ownScalar(t, name).fold(Rhs.Prim(op, args))(_(args))

  private def isPreludeData(t: Type, name: String): Boolean =
    t match
      case Type.TypeRef(id, Nil) => symbols.prelude.get(name).contains(id)
      case _                     => false

  /** Whether `t` is the built-in `String`, which `==` compares in the runtime. */
  protected def isStringType(t: Type): Boolean = isPreludeData(t, "String")

  /** Whether `t` is `Array of u8`, what `Bytes` selects (Rule S3.7.a): an array cell laid out as `fx_string`. */
  protected def isBytesType(t: Type): Boolean = t == bytesType

  /** Whether `t` is a byte buffer (`String` or `Array of u8`), an `fx_string` cell. */
  protected def isByteBuffer(t: Type): Boolean = isStringType(t) || isBytesType(t)

  /** `l == r` on boxed values of type `t`: the runtime's string comparison for `String`, the body of
    * the program's `t satisfies Eq` for a data type, else its derived `eq` ([[derivedEq]]).
    */
  protected def equality(t: Type, l: Atom, r: Atom): Option[Rhs] =
    if isByteBuffer(t) then Some(Rhs.Call("fx_str_eq", List(l, r), runtime = true))
    else bodyOrDerived(t, "Eq", "eq", derivedEq).map((f, ws) => Rhs.Call(f, ws ++ List(l, r), runtime = false))

  /** The derived member `gen` builds for data type `t` (Rule 7.4), with the hidden arguments to call
    * it with: none at known arguments; else those of the type parameters `t` mentions, whose tables
    * reach a field of a parameter's type.
    */
  protected def derived(t: Type, gen: (SymbolId, List[Type]) => String): Option[(String, List[Atom.Var])] =
    dataOf(t).map((data, args) => gen(data, args) -> typeParamsIn(t).flatMap(hiddenOf))

  /** `v` of type `t` shown (Rule 7.4, [[derivedShow]]): by the program's `show` where it replaces the compiler's on a
    * scalar or `String`, else a scalar by the runtime, `()` as `"()"`, a `String` as it is, a data type by its
    * `satisfies Show` body or else its derived `show`; anything else is a problem (`B005`).
    */
  private[backend] def showValue(t: Type, v: Atom)(k: K): Expr =
    val s = fresh("s", CType.Boxed)
    def call(f: String, a: Atom) = Expr.Let(s, Rhs.Call(f, List(a), runtime = true), k(s))
    def body(f: String, ws: List[Atom]) = Expr.Let(s, Rhs.Call(f, ws :+ v, runtime = false), k(s))
    (ownMember(t, "Show", "show"), Scalars.formatter(v.tpe, t == Type.PrimType("char"))) match
      case (Some((f, ws)), _)                => body(f, ws)
      case (_, Some((f, to))) if to == v.tpe => call(f, v)
      case (_, Some((f, to)))                =>
        val w = fresh("w", to)
        Expr.Let(w, Rhs.Prim(PrimOp.Widen, List(v)), call(f, w))
      case _ if v.tpe == CType.Unit => k(Atom.StrC("()"))
      case _ if isStringType(t)     => k(v)
      case _                        =>
        bodyOrDerived(t, "Show", "show", derivedShow) match
          case Some((f, ws)) => body(f, ws)
          case None          =>
            boundTable(t, "Show", "show").map(callEntry(_, List(v), CType.Boxed)(k)).getOrElse {
              report(s"`show` on ${symbols.render(t)}")
              k(Atom.StrC(""))
            }

  /** The function of member `cap.name` for data type `t`, with its hidden arguments: the program's
    * or the prelude's `satisfies` body (`ParseError`'s `show`), else the member `gen` derives.
    */
  private def bodyOrDerived(t: Type, cap: String, name: String, gen: (SymbolId, List[Type]) => String) =
    bodyOf(t, cap, name).orElse(derived(t, gen))

  /** The program's or the prelude's `satisfies` body of member `cap.name` for data type `t`, with its hidden arguments. */
  private def bodyOf(t: Type, cap: String, name: String): Option[(String, List[Atom])] =
    val m = symbols.preludeMember(cap, name)
    m.filter(m => List(false, true).exists(hasBody(t, m.id, _))).flatMap(m =>
      dataOf(t).map((data, args) => member(data, args, None)(dataBody(m.id)(data, _, _)))
    )

  /** Whether `a` is a scalar, which a primitive operation compares; an immediate data value is
    * compared by its type's `eq` or `compare`, not by its bits (Rule CM3.5).
    */
  private def scalar(a: Atom): Boolean = !a.tpe.counted && !a.tpe.immediate

  /** Whether `a` and `b` of type `t` are equal: units always, scalars by a comparison, else by
    * [[equality]]; a type it cannot compare is a problem (`B005`).
    */
  private[backend] def equalValues(t: Type, a: Atom, b: Atom)(k: K): Expr =
    val r = fresh("eq", CType.Bool)
    if a.tpe == CType.Unit then k(Atom.BoolC(true))
    else if scalar(a) then Expr.Let(r, scalarTest(t, "eq", PrimOp.Eq, List(a, b)), k(r))
    else
      equality(t, a, b) match
        case Some(rhs) => Expr.Let(r, rhs, k(r))
        case None      =>
          boundTable(t, "Eq", "eq").map(callEntry(_, List(a, b), CType.Bool)(k)).getOrElse {
            report(s"`==` on ${symbols.render(t)}")
            k(Atom.BoolC(false))
          }

  /** A call on `args` of the entry a [[boundTable]] finds, its result of Core type `rt`. */
  private def callEntry(entry: (Atom, Int), args: List[Atom], rt: CType)(k: K): Expr =
    val (table, i) = entry
    val r = fresh("r", rt)
    Expr.Let(r, Rhs.CallTable(table, i, args), k(r))

  /** The table of type parameter `t`'s bound set that holds the prelude capability `cap`'s
    * `member` (its own, or one whose capability extends `cap`), and the member's index in it; `None`
    * if `t` is not a type parameter or has none. The bound set includes what a table built at run time
    * assumes for its parameters (`Tables.assumed`).
    */
  private def boundTable(t: Type, cap: String, member: String): Option[(Atom, Int)] =
    for
      c <- symbols.prelude.get(cap) if isTypeParam(t)
      holder <- boundCaps(t).find(Tables.reached(symbols, _).contains(c))
    yield (tableOf(t, holder), Tables.members(symbols, holder).indexOf(member))

  /** The `satisfies` body of `member` for data type `d` at `args` and own type argument `r` (a generator for `member`). */
  protected def dataBody(member: SymbolId, proved: Boolean = false)(d: SymbolId, args: List[Type], r: Type): String =
    satisfactionBody(Type.TypeRef(d, Nil), member, args, List(r), proved).get

  /** The `compare` of values of data type `t` and its hidden arguments: the program's `satisfies
    * Ord` body, else the derived one ([[derivedCompare]]). Its result is the prelude's `Order` (P6 D17).
    */
  protected def compareOf(t: Type): Option[(String, List[Atom.Var])] =
    val compare = symbols.preludeMember("Ord", "compare").map(_.id)
    dataOf(t).flatMap((data, args) =>
      compare.filter(hasBody(t, _, fromPrelude = false)) match
        case Some(c) => satisfactionBody(Type.TypeRef(data, Nil), c, args, Nil).map(_ -> bodyHidden(args))
        case None    => derived(t, derivedCompare)
    )

  /** `l op r` for a comparison operator `op` on values of data type `t` by its written body of `lt`
    * (`StrictPartialOrd`'s) or `le` (`PartialOrd`'s), else by its `compare` ([[comparison]]): `>` and `>=` are `lt` and
    * `le` with the operands swapped.
    */
  protected def ordered(t: Type, op: Trees.BinOperator, l: Atom, r: Atom): Option[Rhs] =
    import Trees.BinOperator.*
    val chosen = op match
      case Lt => Some(("StrictPartialOrd", "lt", l, r))
      case Le => Some(("PartialOrd", "le", l, r))
      case Gt => Some(("StrictPartialOrd", "lt", r, l))
      case Ge => Some(("PartialOrd", "le", r, l))
      case _  => None
    for
      (cap, entry, a, b) <- chosen
      (f, ws) <- bodyOf(t, cap, entry).orElse(unwritten(t, entry))
    yield Rhs.Call(f, ws ++ List(a, b), runtime = false)

  /** `lt` or `le` (`entry`) of data type `t` that writes no body for it: `le` derived from a written `lt`
    * ([[derivedLe]]), else read from `compare` ([[comparison]]).
    */
  protected def unwritten(t: Type, entry: String): Option[(String, List[Atom.Var])] =
    (if entry == "le" then derivedLe(t) else None).orElse(comparison(t, entry))

  /** The `le` of data type `t` that writes `lt` and no `le` (`spec/stdlib.md` §4.8): `a == b || a < b`, the equality
    * first, with the hidden arguments to call it with.
    */
  protected def derivedLe(t: Type): Option[(String, List[Atom.Var])] =
    val lt = symbols.preludeMember("StrictPartialOrd", "lt").map(_.id)
    for
      (data, args) <- dataOf(t)
      m <- lt.filter(hasBody(t, _, fromPrelude = false))
      f <- satisfactionBody(Type.TypeRef(data, Nil), m, args, Nil)
    yield
      val ws = bodyHidden(args)
      relation(t, "le[lt]", ws) { (a, b) =>
        val (less, le) = (fresh("lt", CType.Bool), fresh("le", CType.Bool))
        val strict = Expr.Let(less, Rhs.Call(f, ws ++ List(a, b), runtime = false), Expr.Ret(less))
        equalValues(t, a, b)(eq => Expr.Let(le, Rhs.If(eq, Expr.Ret(Atom.BoolC(true)), strict), Expr.Ret(le)))
      } -> ws

  /** The function `T.<kind>[<ws>]` of `ws` and two values `a`, `b` of data type `t` to `bool`, with the body `body`. */
  private def relation(t: Type, kind: String, ws: List[Atom.Var])(body: (Atom.Var, Atom.Var) => Expr): String =
    val name = s"${symbols.render(t)}.$kind[${ws.map(_.name).mkString(", ")}]"
    instance(name) {
      val (a, b) = (fresh("a", ctype(t, Span.NoSpan)), fresh("b", ctype(t, Span.NoSpan)))
      Fn(name, ws ++ List(a, b), CType.Bool, body(a, b))
    }

  /** `lt` or `le` (`op`) on values of data type `t` (`StrictPartialOrd`'s and `PartialOrd`'s members, which a satisfaction of `Ord` takes from
    * `compare`, `spec/stdlib.md` §4.8) by its `compare` ([[compareOf]]), read as `Less` for `lt` and as not `Greater` for `le`; with
    * the hidden arguments to call it with, which its name lists.
    */
  protected def comparison(t: Type, op: String): Option[(String, List[Atom.Var])] =
    compareOf(t).map { (f, ws) =>
      relation(t, s"$op[compare]", ws) { (a, b) =>
        val got = fresh("order", orderType)
        val (res, holds) = (fresh("holds", CType.Bool), (v: String) => v == "Less" || (op == "le" && v == "Equal"))
        val cases = orderVariants.zipWithIndex.map((v, tag) => tag -> Expr.Ret(Atom.BoolC(holds(v))))
        val body = Expr.Let(res, Rhs.Switch(got, cases), Expr.Ret(res))
        Expr.Let(got, Rhs.Call(f, ws ++ List(a, b), runtime = false), body)
      } -> ws
    }

  /** `k` given the `Order` that compares `a` with `b`, values of type `t`: units are equal; scalars
    * are compared (`Less` iff less, `Equal` iff equal, else `Greater`; a float has no order, `spec/stdlib.md`
    * §4.9), strings the same way by [[stringOrder]], and a type
    * parameter's values through its table's `lt` and `le`; a data type's by its `compare`; any
    * other type is a problem (`B005`).
    */
  private[backend] def compareValues(t: Type, a: Atom, b: Atom)(k: K): Expr =
    def returned(v: String): Expr = order(v)(Expr.Ret(_))
    def choose(test: Rhs, yes: Expr, no: Expr)(k: K): Expr =
      val (flag, c) = (fresh("cmp", CType.Bool), fresh("order", orderType))
      Expr.Let(flag, test, Expr.Let(c, Rhs.If(flag, yes, no), k(c)))
    def byTests(lt: Rhs, le: Rhs): Expr =
      choose(lt, returned("Less"), choose(le, returned("Equal"), returned("Greater"))(Expr.Ret(_)))(k)
    if a.tpe == CType.Unit then order("Equal")(k)
    else if scalar(a) then
      byTests(
        scalarTest(t, "lt", PrimOp.Lt, List(a, b)),
        scalarTest(t, "le", PrimOp.Le, List(a, b))
      )
    else if isByteBuffer(t) then
      stringOrder(a, b)(c => byTests(Rhs.Prim(PrimOp.Lt, List(c, zeroOrder)), Rhs.Prim(PrimOp.Le, List(c, zeroOrder))))
    else
      (boundTable(t, "StrictPartialOrd", "lt"), boundTable(t, "PartialOrd", "le")) match
        case (Some((tb, lt)), Some((_, le))) =>
          byTests(Rhs.CallTable(tb, lt, List(a, b)), Rhs.CallTable(tb, le, List(a, b)))
        case _ =>
          compareOf(t) match
            case Some((f, ws)) =>
              val c = fresh("order", orderType)
              Expr.Let(c, Rhs.Call(f, ws ++ List(a, b), runtime = false), k(c))
            case None =>
              report(s"`compare` on ${symbols.render(t)}")
              order("Equal")(k)

  /** `k` given the order of strings `a` and `b` (`fx_str_cmp`): negative, zero
    * or positive as `a` is before, equal to or after `b`, bytewise, a prefix before the longer string.
    */
  protected def stringOrder(a: Atom, b: Atom)(k: Atom.Var => Expr): Expr =
    val c = fresh("cmp", zeroOrder.tpe)
    Expr.Let(c, Rhs.Call("fx_str_cmp", List(a, b), runtime = true), k(c))

  /** Zero as the type of [[stringOrder]]'s result. */
  protected val zeroOrder: Atom = Atom.IntC(0, CType.Int(32, signed = true))

  private lazy val seqCap: SymbolId = symbols.prelude("Sequencing")
  private lazy val optCap: SymbolId = symbols.prelude("Optional")
  private lazy val u8Type: Type = Type.PrimType("u8")
  private lazy val u64Type: Type = Type.PrimType("u64")
  private lazy val u64Core: CType = CType.Int(64, signed = false)
  protected lazy val bytesType: Type = Type.TypeRef(symbols.prelude("Array"), List(Type.PrimType("u8")))
  private lazy val listU8Type: Type = Type.TypeRef(symbols.prelude("List"), List(u8Type))

  /** The `Optional` of `u8` as the representation chooses it, else the prelude's `Maybe`. */
  protected lazy val optionalU8Type: Type =
    val bound = Type.IsBound(List(Type.CapRef(optCap, List(u8Type))))
    val picked = represent(bound)
    if dataOf(picked).isDefined then picked else Type.TypeRef(symbols.prelude("Maybe"), List(u8Type))

  /** The witness a value of `t` passes in its slot, when it is one. */
  private def slotWitness(t: Type, span: Span): List[Atom.Var] =
    ctype(t, span) match
      case _: CType.Slot => List(witnessVar(t))
      case _             => Nil

  /** The `Sequencing` table of `t`, static for a known type and a hidden table parameter for a type
    * parameter, with the hidden witness when a value of `t` is a slot.
    */
  private def sequencingAccess(t: Type, span: Span): Option[SeqAccess] =
    if isTypeParam(t) then
      val holder = boundCaps(t)
        .find(c => Tables.reached(symbols, c).contains(seqCap) && Tables.members(symbols, c).contains("head"))
        .getOrElse(seqCap)
      val tableVar = tableOf(t, holder)
      Some(SeqAccess(tableVar, holder, (tableVar :: slotWitness(t, span)).distinctBy(_.name)))
    else
      table(t, seqCap).toOption.map(tb => SeqAccess(tb, seqCap, Nil))

  /** [[SeqAccess]] for a type parameter `t` whose table is `table`, held by capability `holder`. */
  private[backend] def sequencingAccessAt(
      t: Type,
      holder: SymbolId,
      table: Atom,
      span: Span
  ): SeqAccess =
    val tableParam = table match
      case v: Atom.Var => List(v)
      case _           => Nil
    SeqAccess(table, holder, (tableParam ++ slotWitness(t, span)).distinctBy(_.name))

  /** One entry of a `Sequencing` table on `args`, its result bound to a fresh variable; a check's
    * position is passed for a positioned entry (`length`).
    */
  private def seqEntry(access: SeqAccess, member: String, args: List[Atom], rt: CType, rtType: Type, span: Span)(
      k: Atom.Var => Expr
  ): Expr =
    val idx = Tables.members(symbols, access.holder).indexOf(member)
    if idx < 0 then
      report(s"`Sequencing.$member` is not in the table of `${symbols(access.holder).name}`")
      k(Atom.Var("seq.missing", rt))
    else
      val at = Option.when(positioned(access.holder, member))(Atom.StrC(position(span)))
      val v = typed(fresh(s"seq.$member", rt), rtType, span)
      Expr.Let(v, Rhs.CallTable(access.table, idx, args ++ at), k(v))

  /** A row of an optional `u8`: `onSome` receives the byte, `onNone` runs for none. */
  private def optionalU8(opt: Atom.Var, span: Span, out: CType)(onSome: Atom => Expr, onNone: Expr): Expr =
    val ot = optionalU8Type
    dataOf(ot) match
      case Some((data, args)) =>
        val someTag = capVariant(optCap, "some", ot).getOrElse(0)
        val noneTag = capVariant(optCap, "none", ot).getOrElse(1)
        val someSlot = symbols.variantsOf(data).toList.lift(someTag).flatMap { v =>
          Layout.fieldsOf(ctype(ot, span), fieldTypes(data, args, v.id).map(ctype(_, span))).headOption
        }.getOrElse(0)
        val b = typed(fresh("byte", ctype(u8Type, span)), u8Type, span)
        val some = Expr.Let(b, Rhs.Field(opt, someSlot), onSome(b))
        val res = fresh("optres", out)
        Expr.Let(res, Rhs.Switch(opt, List(someTag -> some, noneTag -> onNone)), Expr.Ret(res))
      case None =>
        report(s"`${symbols.render(ot)}` is not a data type")
        onNone

  /** `Bytes.cons(h, tail)` where the tail's typer type is `tailType`. */
  private[backend] def bytesCons(h: Atom, tail: Atom, tailType: Type, span: Span)(k: Atom => Expr): Expr =
    inBuffer(tail, tailType, span) { b =>
      val r = typed(fresh("bytes", CType.Boxed), bytesType, span)
      Expr.Let(r, Rhs.Call("fx_bytes_cons", List(h, b), runtime = true), k(r))
    }

  /** `v`, of typer type `t`, as the flat buffer the runtime reads: a buffer is itself, and any other
    * `Sequencing of u8` is converted through its own table, so a list or custom sequence is never read as one.
    */
  private[backend] def inBuffer(v: Atom, t: Type, span: Span)(k: Atom => Expr): Expr =
    if isBytesType(t) then k(v) else sequenceConvertTo(t, v, bytesType, span)(k)

  /** [[sequenceConvert]] to the `Sequencing` table of a known concrete `targetType`. */
  private[backend] def sequenceConvertTo(
      srcType: Type,
      src: Atom,
      targetType: Type,
      span: Span
  )(k: Atom => Expr): Expr =
    sequencingAccess(targetType, span) match
      case Some(target) => sequenceConvert(srcType, src, targetType, target, span)(k)
      case None         =>
        report(s"no `Sequencing` table for `${symbols.render(targetType)}`")
        k(src)

  /** A flat `Bytes` buffer holding the elements of a value of `targetType`, the elements of `src`
    * (of `srcType`) in order. Both types' `Sequencing` operations are called through their tables,
    * and `target` is built with its `empty` and `cons` entries, so the result has the target's own
    * representation.
    */
  private[backend] def sequenceConvert(
      srcType: Type,
      src: Atom,
      targetType: Type,
      target: SeqAccess,
      span: Span
  )(k: Atom => Expr): Expr =
    sequencingAccess(srcType, span) match
      case None =>
        report(s"no `Sequencing` table for `${symbols.render(srcType)}`")
        k(src)
      case Some(source) =>
        val srcC = ctype(srcType, span)
        val tgtC = ctype(targetType, span)
        val listC = ctype(listU8Type, span)
        val optType = optionalU8Type
        val optC = ctype(optType, span)
        val hidden = (source.params ++ target.params).distinctBy(_.name)
        val base = s"bytes.seq.${ids.next()}"
        val collectName = s"$base.collect"
        val buildName = s"$base.build"
        val convertName = s"$base.convert"
        val listData = symbols.prelude("List")
        val listCons = symbols.variantsOf(listData).indexWhere(_.name == "Cons")
        val listNil = symbols.variantsOf(listData).indexWhere(_.name == "Nil")
        val zeroU = Atom.IntC(0, u64Core)
        val oneU = Atom.IntC(1, u64Core)

        /** Collect the source's bytes into a reversed prelude `List of u8`. */
        val collectParams = source.params ++ List(
          typed(fresh("src", srcC), srcType, span),
          typed(fresh("mark", listC), listU8Type, span),
          typed(fresh("rem", u64Core), u64Type, span)
        )
        val List(srcV, markV, remV) = collectParams.takeRight(3): @unchecked
        val collectBody =
          val cond = fresh("done", CType.Bool)
          val out = fresh("res", listC)
          val some = (byte: Atom) =>
            seqEntry(source, "tail", List(srcV), srcC, srcType, span) { tailV =>
              val nextMark = typed(fresh("mark", listC), listU8Type, span)
              val rem2 = fresh("rem", u64Core)
              val rec = fresh("rec", listC)
              Expr.Let(
                nextMark,
                Rhs.Con(listCons, List(byte, markV)),
                Expr.Let(
                  rem2,
                  Rhs.Prim(PrimOp.Sub, List(remV, oneU)),
                  Expr.Let(
                    rec,
                    Rhs.Call(collectName, source.params ++ List(tailV, nextMark, rem2), runtime = false),
                    Expr.Ret(rec)
                  )
                )
              )
            }
          val next =
            seqEntry(source, "head", List(srcV), optC, optType, span) { optV =>
              optionalU8(optV, span, listC)(some, Expr.Ret(markV))
            }
          Expr.Let(
            cond,
            Rhs.Prim(PrimOp.Eq, List(remV, zeroU)),
            Expr.Let(out, Rhs.If(cond, Expr.Ret(markV), next), Expr.Ret(out))
          )
        instance(collectName)(Fn(collectName, collectParams, listC, collectBody))

        /** Build a `targetType` by prepending the reversed list's bytes to `target.empty`. */
        val emptyIdx = Tables.members(symbols, target.holder).indexOf("empty")
        val consIdx = Tables.members(symbols, target.holder).indexOf("cons")
        val buildParams = target.params ++ List(
          typed(fresh("rev", listC), listU8Type, span),
          typed(fresh("acc", tgtC), targetType, span),
          typed(fresh("rem", u64Core), u64Type, span)
        )
        val List(revV, accV, remBV) = buildParams.takeRight(3): @unchecked
        val buildBody =
          val cond = fresh("done", CType.Bool)
          val out = fresh("res", tgtC)
          val byteV = typed(fresh("byte", ctype(u8Type, span)), u8Type, span)
          val restV = typed(fresh("rest", listC), listU8Type, span)
          val acc2 = typed(fresh("acc", tgtC), targetType, span)
          val rem2 = fresh("rem", u64Core)
          val rec = fresh("rec", tgtC)
          val step =
            Expr.Let(
              byteV,
              Rhs.Field(revV, 0),
              Expr.Let(
                restV,
                Rhs.Field(revV, 1),
                Expr.Let(
                  acc2,
                  if consIdx >= 0 then Rhs.CallTable(target.table, consIdx, List(byteV, accV))
                  else {
                    report(s"`Sequencing.cons` is not in the table of `${symbols(target.holder).name}`"); Rhs.Move(accV)
                  },
                  Expr.Let(
                    rem2,
                    Rhs.Prim(PrimOp.Sub, List(remBV, oneU)),
                    Expr.Let(
                      rec,
                      Rhs.Call(buildName, target.params ++ List(restV, acc2, rem2), runtime = false),
                      Expr.Ret(rec)
                    )
                  )
                )
              )
            )
          Expr.Let(
            cond,
            Rhs.Prim(PrimOp.Eq, List(remBV, zeroU)),
            Expr.Let(out, Rhs.If(cond, Expr.Ret(accV), step), Expr.Ret(out))
          )
        instance(buildName)(Fn(buildName, buildParams, tgtC, buildBody))

        val convertParams = hidden ++ List(typed(fresh("src", srcC), srcType, span))
        val outerSrc = convertParams.last
        val convertBody =
          seqEntry(source, "length", List(outerSrc), u64Core, u64Type, span) { lenV =>
            val nil = typed(fresh("nil", listC), listU8Type, span)
            val rev = typed(fresh("rev", listC), listU8Type, span)
            val acc = typed(fresh("acc", tgtC), targetType, span)
            val out = typed(fresh("out", tgtC), targetType, span)
            val accExpr =
              if emptyIdx >= 0 then Rhs.CallTable(target.table, emptyIdx, Nil)
              else {
                report(s"`Sequencing.empty` is not in the table of `${symbols(target.holder).name}`");
                Rhs.Move(outerSrc)
              }
            Expr.Let(
              nil,
              Rhs.Con(listNil, Nil),
              Expr.Let(
                rev,
                Rhs.Call(collectName, source.params ++ List(outerSrc, nil, lenV), runtime = false),
                Expr.Let(
                  acc,
                  accExpr,
                  Expr.Let(
                    out,
                    Rhs.Call(buildName, target.params ++ List(rev, acc, lenV), runtime = false),
                    Expr.Ret(out)
                  )
                )
              )
            )
          }
        instance(convertName)(Fn(convertName, convertParams, tgtC, convertBody))

        val result = typed(fresh("seqconv", tgtC), targetType, span)
        val hiddenArgs = hidden.map(p => Atom.Var(p.name, p.ctype))
        Expr.Let(result, Rhs.Call(convertName, hiddenArgs :+ src, runtime = false), k(result))

  /** A default body's scope beside `sigma`: the capability's parameters at the arguments the satisfaction gives them,
    * and the capability's own bound, the `Self` the body was typed with, as the satisfying type `at`; a capability
    * without parameters, its `Part` as `at`'s last argument.
    */
  private def defaultScope(b: Body, sigma: Map[SymbolId, Type], at: Type): (Map[SymbolId, Type], Map[Type, Type]) =
    if !b.default then (Map.empty, Map.empty)
    else
      val params = symbols.typeParamsOf(b.cap)
      val self = fixed.typer.Declarations.defaultSelf(b.cap, params)
      val part = at match
        case Type.TypeRef(_, args) if params.isEmpty => args.lastOption.map(Type.PartType -> _)
        case _                                       => None
      (params.zip(b.capArgs.map(_.substituted(sigma))).toMap, Map(self -> at) ++ part)

  /** Call `m` of the prelude's default body of `member` on an array of type `t`, the body lowered in the place of
    * the call: `self` and its parameters stand for `as`, and what it checks reports the call's position. The rest of
    * the caller, `k`, is the program's code again.
    */
  protected def bodyInPlace(m: Trees.MethodCall, t: Type, member: SymbolId, as: List[Atom.Var], sc: Scope)(k: K): Expr =
    val (outer, at) = (inPrelude.value, calledAt.value)
    val (data, args) = (symbols.prelude("Array"), arrayElement(t).toList)
    val b = bodyOf(Type.TypeRef(data, Nil), member).get
    val sigma = symbols.typeParamsOf(data).zip(args).toMap
    val (caps, bounds) = defaultScope(b, sigma, t)
    val env = ("self" :: b.fn.params.map(_.name)).zip(as).toMap
    val scope = Scope(env, sigma ++ caps, sc.bounds ++ bounds, sc.generic)
    inPrelude.withValue(true)(calledAt.withValue(at.orElse(Some(m.span)))(expr(b.fn.body.get, scope)(r =>
      inPrelude.withValue(outer)(calledAt.withValue(at)(k(r)))
    )))

  /** The function of the `satisfies` body that defines capability member `member` for satisfying
    * type `head` (a data type at no arguments, or a scalar type), built at the data type's
    * arguments `args` and at `types`, one per type parameter of the member's own: it takes the
    * witnesses and tables of the type parameters these mention ([[bodyHidden]]), `self`, then the
    * member's parameters. The
    * parameters of the member's capability are the arguments the declaration writes, through the `extends` clauses
    * where the member is inherited. `proved`: the version without the test the call proves ([[ReadVersions.provedAt]]).
    */
  protected def satisfactionBody(
      head: Type,
      member: SymbolId,
      args: List[Type],
      types: List[Type],
      proved: Boolean = false
  ): Option[String] =
    bodyOf(head, member).map { b =>
      /** The member the body was written for: `member` or one that restates it, with its own type parameters in turn. */
      val m = symbols(b.member)
      require(types.size >= symbols.typeParamsOf(b.member).size, s"${m.name} needs a type per own type parameter")
      val rs = symbols.typeParamsOf(b.member).zip(types)
      val (data, ownIds) = head match
        case Type.TypeRef(d, _) => (Some(d), symbols.typeParamsOf(d))
        case _                  => (None, Nil)
      val at = data.fold(head)(Type.TypeRef(_, args))
      val static = if m.kind == SymKind.StaticMethod then "Self." else ""
      val released = data.map(d => Cleanups.releasePrefix + symbols(d).name).filter(roots.contains)
      val exported = Imports.exportName(symbols, symbols.render(head), symbols(unit.identity(member)))
      val atOwn = args == ownIds.map(Type.TypeRef(_, Nil)) && rs.forall((p, t) => t == Type.TypeRef(p, Nil))
      val name =
        if released.isDefined && args == ownIds.map(Type.TypeRef(_, Nil)) &&
          symbols.preludeMember("Resource", "release").exists(_.id == unit.identity(member))
        then released.get
        else if atOwn && !proved && roots.contains(exported) then exported
        else
          s"${symbols.render(at)} satisfies ${symbols(b.cap).name}: $static${b.fn.name}" +
            rs.map((_, t) => s"[${shown(t)}]").mkString + (if proved then "!0" else "")
      val fn = b.fn
      instance(name) {
        val own = ownIds.map(Type.TypeRef(_, Nil))
        val self = data.fold(head)(Type.TypeRef(_, own))
        val typing = unit.typing.get
        val (capArgs, part) = Members.argumentsAt(typing, Some(Type.CapRef(b.cap, b.capArgs)), m.owner, own)
        val mapping = Members.Subst.of(symbols.typeParamsOf(m.owner), capArgs)
        val sub = Members.Subst(mapping, Set(m.owner), Some(self), part)
        val (declared, ret) = TypeOps.signature(Members.instantiate(typing, m.info, sub)._2)
        val receiver = Option.when(m.kind == SymKind.Method)(Param("self", fn.span, self))
        val named = if b.from.isDefined then declared.map(Param("arg", fn.span, _))
        else fn.params.zip(declared).map((p, t) => Param(p.name, p.span, t))
        val params = receiver.toList ++ named
        val sigma = ownIds.zip(args).toMap ++ rs
        val (caps, bounds) = defaultScope(b, sigma, at)
        val scope = Scope(Map.empty, sigma ++ caps, bounds)

        /** A `release` body takes the evidence of its satisfaction's row (resource ownership, item 52). */
        val evidence = evidenceSlots(releaseRowOf(b.member, at), scope).map(slot => slot.key -> evidenceVar(slot))
        val sig = Signature(bodyHidden(args ++ rs.map(_._2)) ++ evidence.map(_._2), params, ret)
        def callee(pkg: String): Rhs.Call =
          if atOwn then Rhs.Call(s"$pkg::$exported", sig.hidden, runtime = true)
          else
            val (ps, ts) = (own ++ rs.map((p, _) => Type.TypeRef(p, Nil)), args ++ rs.map(_._2))
            Rhs.Call(
              satisfactionBody(head, member, own, ps.drop(own.size)).get,
              hiddenAt(bodyHidden(ps), ps, ts),
              false
            )
        b.from.fold(inPrelude.withValue(b.prelude)(
          provedAt(fn, proved)(code(name, sig, fn, scope.copy(evidence = evidence.toMap)))
        ))(pkg => forward(name, sig, scope, callee(pkg)))
      }
    }

  /** Function `name`, which calls `callee` on its hidden arguments and its own parameters. */
  private[backend] def forward(name: String, sig: Signature, scope: Scope, callee: Rhs.Call): Fn =
    val vars = sig.params.map { p =>
      val t = concrete(p.tpe, scope.sigma, scope.bounds)
      typed(fresh(p.name, ctype(t, p.span)), t, p.span)
    }
    val result = fresh("r", ctype(concrete(sig.ret, scope.sigma, scope.bounds), Span.NoSpan))
    val call = callee.copy(args = callee.args ++ vars)
    Fn(name, sig.hidden ++ vars, result.ctype, Expr.Let(result, call, Expr.Ret(result)))

  /** Lower the body that the package exports as `root` ([[Imports.exportName]]). */
  private[backend] def memberRoot(root: String): Unit =
    satisfactionBodies.keys.find((self, m) =>
      root == Imports.exportName(symbols, symbols.render(self), symbols(m))
    ) match
      case Some((self, m)) =>
        val own = satisfier(self).flatMap(dataOf).fold(Nil)((d, _) => ownParams(d))
        val _ = satisfactionBody(self, m, own, symbols.typeParamsOf(m).map(Type.TypeRef(_, Nil)))
      case None => report(s"missing exported member `$root`")

private[backend] object Satisfied:

  /** Whether `d` is a satisfaction of the packed array, whose other members the compiler provides ([[Arrays]]). */
  def packed(d: fixed.ast.Tree): Boolean =
    d match
      case s: Trees.SatisfiesDecl => s.typeName == "Array"
      case _                      => false
