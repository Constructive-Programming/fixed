package fixed.backend

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.typer.{Imports, MemberTables, Members, Merges, ReadEntry, Stdlib, TyperPhase}
import fixed.util.{DiagCode, Span}

/** The method bodies of `satisfies` declarations (`spec/type_system.md` §8.3), lowered as functions
  * of their own: a call of the member on a data or scalar type that has one, and the member's entry in that
  * type's capability table, run the body. The program's bodies take the place of what the compiler
  * would generate; the prelude's fill only members it generates nothing for, since a generated
  * `fold`, `size` or `find` on a list computes what the prelude's body computes, in a loop.
  * Since prelude bodies are lowered in the prelude's scope, the trait also holds which top-level
  * scope the code being lowered runs in, for all of `Lower`.
  */
/** How a sequence type reaches its `Sequencing` table, and the hidden parameters of that access. */
final private[backend] case class SeqAccess(table: Atom, holder: SymbolId)

private[backend] trait Satisfied extends Generated:
  this: Lower =>

  /** The types a call with argument types `args` and result type `result` gives `member`'s own type parameters. */
  protected def ownTypeArgs(member: SymbolId, args: List[Type], result: Type): Map[SymbolId, Type] =
    val (declared, ret) = TypeOps.signature(symbols(member).info)
    val own = symbols.typeParamsOf(member).toSet
    (declared.zip(args) :+ (ret -> result)).foldLeft(Map.empty[SymbolId, Type])((acc, dc) =>
      TypeOps.solve(own, dc._1, dc._2, acc)
    )

  /** The type such a call gives each of them, in order; `()` where nothing fixes it. */
  protected def ownTypes(member: SymbolId, args: List[Type], result: Type): List[Type] =
    symbols.typeParamsOf(member).map(ownTypeArgs(member, args, result).getOrElse(_, Type.UnitType))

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
  protected case class Body(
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
      self <- visible.get(typeName).flatMap(symbols.dataType)
        .orElse(Some(Type.PrimType(typeName)).filter(Scalars.scalar(_).isDefined)).toList
      cap <- visible.get(capName).flatMap(symbols.capability).toList
      capArgs = symbols.satisfactionsOf(self).collectFirst { case Type.CapRef(`cap`, as, _) => as }
      case fn: Trees.FnLike <- methods if fn.body.isDefined
      entry <- typing.members.definedBy(cap, MemberTables.kindOf(fn), fn.name).take(1)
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
      m <- MemberTables.defined(symbols, cap, fn)
    yield m.id -> (fn, prelude)).toMap

  /** For each satisfaction, the default of each member its capability reaches, at the arguments that capability has
    * there; a written body of the same member, in any block of the type, replaces it.
    */
  private def defaultBodies: Map[(Type, SymbolId), Body] =
    val own =
      for
        typing <- unit.typing.toList
        case d: Trees.SatisfiesDecl <- TyperPhase.preludeSatisfactions ++ unitItems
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
  protected def bodyOf(head: Type, member: SymbolId): Option[Body] =
    satisfactionBodies.get((head, unit.identity(member)))

  /** The type `satisfies` bodies of a value of type `t` are keyed by: its data type at no arguments, or a scalar
    * type or `String`, whose program's bodies replace the compiler's.
    */
  protected def satisfier(t: Type): Option[Type] =
    instanceOf(t).map((d, _) => Type.TypeRef(d, Nil)).orElse(Option.when(builtInType(t))(t))

  /** The data type that `t` is, or `Array`, and its arguments: an `Array of u8` too, which is no data type to
    * [[dataOf]].
    */
  protected def instanceOf(t: Type): Option[(SymbolId, List[Type])] =
    dataOf(t).orElse(arrayElement(t).map(e => symbols.prelude("Array") -> List(e)))

  /** A scalar type or `String`: a type whose members the compiler provides. */
  private def builtInType(t: Type): Boolean = Scalars.scalar(t).isDefined || isByteBuffer(t)

  /** Whether `t` has a `satisfies` body for `member` that is the prelude's exactly when `fromPrelude`
    * and that the compiler does not provide in its place on a scalar (`Tables.builtIn`).
    */
  protected def hasBody(t: Type, member: SymbolId, fromPrelude: Boolean): Boolean =
    satisfier(t).exists(s => bodyOf(s, member).exists(_.prelude == fromPrelude)) &&
      (!fromPrelude || !builtIn(t, member))

  /** Whether `t` has a `satisfies` body for `member`, the program's or the prelude's. */
  private def written(t: Type, member: SymbolId): Boolean = List(false, true).exists(hasBody(t, member, _))

  /** A call of `member`'s body on a value of type `t` that does not go through a generated member
    * ([[member]]): on a scalar type, of a static member, or for a member with several type parameters of its own, which
    * the call's argument and result types fix. Returns the function and its hidden arguments.
    */
  protected def directBody(
      t: Type,
      member: SymbolId,
      argTypes: List[Type],
      result: Type,
      reads: List[(ReadEntry, Int)] = Nil
  ): Option[(String, List[Atom])] =
    val own = symbols.typeParamsOf(member)
    if instanceOf(t).isDefined && own.sizeIs <= 1 && symbols(member).kind == SymKind.Method then None
    else
      val args = instanceOf(t).fold(Nil)(_._2)

      /** In generic code the body at the data type's own parameters, which a table's entry calls too. */
      val generic = instanceOf(t).filter(_ => args.exists(typeParamsIn(_).nonEmpty)).map((d, _) => d -> ownParams(d))
      val (at, params) = generic.fold((t, args))((d, ps) => (Type.TypeRef(d, ps), ps))
      val rs =
        if sequencingCons(member) then List(at)
        else ownTypes(member, argTypes, result)
      val others = rs.flatMap(typeParamsIn).distinct.filterNot(params.contains)
      satisfier(t).flatMap(satisfactionBody(_, member, params, rs, reads))
        .map(_ -> hiddenAt(bodyHidden(params ++ rs), params ++ others, args ++ others))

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

  /** The body of the prelude's member `cap.name` on a scalar or `String` `t`, with its hidden arguments: the program's,
    * which replaces the built-in one on every path (owner's decision of 2026-12-01, evening, item 12), else the
    * prelude's where the compiler has none; a member without
    * type parameters of its own, as `show` and the comparisons are.
    */
  private def ownMember(t: Type, cap: String, name: String) =
    for
      c <- symbols.prelude.get(cap)
      m <- symbols.membersOf(c).find(_.name == name) if written(t, m.id)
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
    instanceOf(t).map((data, args) =>
      gen(data, args) -> typeParamsIn(t).flatMap(hiddenOf)
    )

  /** `v` of type `t` shown (Rule 7.4, [[derivedShow]]): a scalar by its `show`, the program's or the
    * prelude's, `()` as `"()"`, a `String` as it is, a data type by its
    * `satisfies Show` body or else the derived `show` that `gen` makes; anything else is a problem (`B005`).
    */
  private[backend] def showValue(t: Type, v: Atom, gen: (SymbolId, List[Type]) => String = derivedShow)(k: K): Expr =
    val s = typed(fresh("s", CType.Boxed), Type.TypeRef(symbols.prelude("String"), Nil), Span.NoSpan)
    def body(f: String, ws: List[Atom]) = Expr.Let(s, Rhs.Call(f, ws :+ v, runtime = false), k(s))
    ownMember(t, "Show", "show") match
      case Some((f, ws))            => body(f, ws)
      case _ if v.tpe == CType.Unit => k(Atom.StrC("()"))
      case _ if isStringType(t)     => k(v)
      case _                        =>
        bodyOrDerived(t, "Show", "show", gen) match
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
  protected def bodyOf(t: Type, cap: String, name: String): Option[(String, List[Atom])] =
    val m = symbols.preludeMember(cap, name)
    m.filter(m => written(t, m.id)).flatMap(m =>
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
  protected def dataBody(
      member: SymbolId,
      reads: List[(ReadEntry, Int)] = Nil
  )(d: SymbolId, args: List[Type], r: Type): String =
    satisfactionBody(Type.TypeRef(d, Nil), member, args, List(r), reads).get

  /** The `compare` of values of data type `t` and its hidden arguments: the `satisfies
    * Ord` body of the program or the prelude, else the derived one ([[derivedCompare]]). Its result is the prelude's `Order` (P6 D17).
    */
  protected def compareOf(t: Type): Option[(String, List[Atom.Var])] =
    val compare = symbols.preludeMember("Ord", "compare").map(_.id)
    dataOf(t).flatMap((data, args) =>
      compare.filter(written(t, _)) match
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
      m <- lt.filter(written(t, _))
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
        val got = freshOrder()
        val (res, holds) = (fresh("holds", CType.Bool), (v: String) => v == "Less" || (op == "le" && v == "Equal"))
        val cases = orderVariants.zipWithIndex.map((v, tag) => tag -> Expr.Ret(Atom.BoolC(holds(v))))
        val body = Expr.Let(res, Rhs.Switch(got, cases), Expr.Ret(res))
        Expr.Let(got, Rhs.Call(f, ws ++ List(a, b), runtime = false), body)
      } -> ws
    }

  /** A new variable for a value of the prelude's `Order`. */
  private def freshOrder(): Atom.Var =
    typed(fresh("order", orderType), Type.TypeRef(symbols.prelude("Order"), Nil), Span.NoSpan)

  /** `k` given the `Order` that compares `a` with `b`, values of type `t`: units are equal; scalars
    * are compared (`Less` iff less, `Equal` iff equal, else `Greater`; a float has no order, `spec/stdlib.md`
    * §4.9), strings the same way by [[stringOrder]], and a type
    * parameter's values through its table's `lt` and `le`; a data type's by its `compare`; any
    * other type is a problem (`B005`).
    */
  private[backend] def compareValues(t: Type, a: Atom, b: Atom)(k: K): Expr =
    def returned(v: String): Expr = order(v)(Expr.Ret(_))
    def choose(test: Rhs, yes: Expr, no: Expr)(k: K): Expr =
      val (flag, c) = (fresh("cmp", CType.Bool), freshOrder())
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
              val c = freshOrder()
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
  protected lazy val bytesType: Type = Type.TypeRef(symbols.prelude("Array"), List(Type.PrimType("u8")))

  /** The `Sequencing` table of `t` and the capability whose table it is, if `t` has one. */
  private def sequencingAccess(t: Type): Option[SeqAccess] =
    val holder =
      if isTypeParam(t) then boundCaps(t).find(c => Tables.reached(symbols, c).contains(seqCap)).getOrElse(seqCap)
      else seqCap
    tableAtom(t, holder).toOption.map(SeqAccess(_, holder))

  /** The entry of `member` in a `Sequencing` table on `args`. */
  private def seqEntry(access: SeqAccess, member: String, args: List[Atom]): Rhs =
    Rhs.CallTable(access.table, Tables.members(symbols, access.holder).indexOf(member), args)

  /** Whether `member` is `Sequencing.cons`, whose tail its caller gives in the form of the type it adds to. */
  protected def sequencingCons(member: SymbolId): Boolean =
    symbols(unit.identity(member)).owner == seqCap && symbols(member).name == "cons"

  /** `v`, a `Sequencing of elem` of type `from`, as a value of type `to`: itself where that is its type, else its
    * elements in a new one, so that no value is read as one of another type. One loop takes the elements out of `v` and
    * counts them, a second puts them into the result from the last on: into an array made once, else with `cons`.
    */
  private[backend] def sequenceAs(from: Type, v: Atom, to: Type, elem: Type, span: Span)(k: Atom => Expr): Expr =
    if sameCapabilityType(from, to) then k(v)
    else
      (sequencingAccess(from), sequencingAccess(to)) match
        case (Some(source), Some(target)) =>
          val r = local("seqconv", to, span)
          val hidden = bodyHidden(List(from, to, elem))
          val put = sequencePut(hidden, target, to, elem, span)
          val take = sequenceTake(hidden, source, from, put, to, elem, span)
          val nil = local("nil", listOf(elem), span)
          val start = Rhs.Call(take, hidden ++ List(v, nil, Atom.IntC(0, count)), runtime = false)
          Expr.Let(nil, Rhs.Con(listTag("Nil"), Nil), Expr.Let(r, start, k(r)))
        case (source, _) =>
          report(s"no `Sequencing` table for `${symbols.render(if source.isEmpty then from else to)}`")
          k(v)

  private val count: CType = CType.Int(64, signed = false)
  private def local(name: String, t: Type, span: Span): Atom.Var = typed(fresh(name, ctype(t, span)), t, span)
  private def listOf(elem: Type): Type = Type.TypeRef(symbols.prelude("List"), List(elem))
  private def listTag(variant: String): Int =
    symbols.variantsOf(symbols.prelude("List")).indexWhere(_.name == variant)

  /** The fields of variant `tag` of `v`, of data type `t`, bound to variables. */
  private def fieldsIn(v: Atom.Var, t: Type, tag: Int, span: Span)(k: List[Atom.Var] => Expr): Expr =
    val (data, args) = dataOf(t).get
    val types = fieldTypes(data, args, symbols.variantsOf(data).toList(tag).id)
    val fields = types.map(f => local("part", f, span))
    val places = Layout.fieldsOf(ctype(t, span), fields.map(_.ctype), tag, flat)
    fields.zip(places).foldRight(k(fields))((f, body) => Expr.Let(f._1, Layout.read(v, f._2), body))

  /** The loop that puts `elements`, the last first, before those of a value of type `to` ([[sequenceAs]]). */
  private def sequencePut(hidden: List[Atom.Var], target: SeqAccess, to: Type, elem: Type, span: Span): Put =
    val toC = ctype(to, span)
    val array = arrayElement(to).flatMap(_ => arrayAccess(to, span))
    val name = s"sequence.${ids.next()}.put"
    instance(name) {
      val elements = local("elements", listOf(elem), span)
      val (acc, more, n, left) =
        (local("acc", to, span), local("acc", to, span), fresh("n", count), fresh("n", count))
      def again(rest: Atom, a: Atom) =
        result(Rhs.Call(name, hidden ++ List(rest, a, left), runtime = false), toC)
      val step = fieldsIn(elements, listOf(elem), listTag("Cons"), span) { fields =>
        val (h, rest) = (fields.head, fields.last)
        val added = array.fold(Expr.Let(more, seqEntry(target, "cons", List(h, acc)), again(rest, more)))(access =>
          Expr.Let(fresh("put", CType.Unit), access.call("put", List(acc, left, h)), again(rest, acc))
        )
        Expr.Let(left, Rhs.Prim(PrimOp.Exact(PrimOp.Sub), List(n, Atom.IntC(1, count))), added)
      }
      val body = Rhs.Switch(elements, List(listTag("Cons") -> step, listTag("Nil") -> Expr.Ret(acc)))
      Fn(name, hidden ++ List(elements, acc, n), toC, result(body, toC))
    }
    def empty(n: Atom)(k: Atom => Expr): Expr =
      val none = local("empty", to, span)
      array.fold(Expr.Let(none, seqEntry(target, "empty", Nil), k(none)))(
        _.sized(w => Expr.Let(none, Rhs.Call("fx_array_new", List(n, w), runtime = true), k(none)))
      )
    Put(name, empty)

  /** The loop of [[sequencePut]], and what it starts with for a number of elements. */
  private case class Put(name: String, empty: Atom => (Atom => Expr) => Expr)

  /** The loop that takes the elements out of a value of type `from` and then calls `put` ([[sequenceAs]]). */
  private def sequenceTake(
      hidden: List[Atom.Var],
      source: SeqAccess,
      from: Type,
      put: Put,
      to: Type,
      elem: Type,
      span: Span
  ): String =
    val toC = ctype(to, span)
    val name = s"${put.name}.take"
    instance(name) {
      val picked = represent(Type.IsBound(List(Type.CapRef(optCap, List(elem)))))
      val optional = if dataOf(picked).isDefined then picked else Type.TypeRef(symbols.prelude("Maybe"), List(elem))
      val some = capVariant(optCap, "some", optional).getOrElse(0)
      val none = capVariant(optCap, "none", optional).getOrElse(1)
      val (rest, tail) =
        (local("rest", from, span), local("rest", from, span))
      val (taken, more) =
        (local("taken", listOf(elem), span), local("taken", listOf(elem), span))
      val (n, next) = (fresh("n", count), fresh("n", count))
      val head = local("head", optional, span)
      val step = fieldsIn(head, optional, some, span)(h =>
        List(
          tail -> seqEntry(source, "tail", List(rest)),
          more -> Rhs.Con(listTag("Cons"), h :+ taken),
          next -> Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(n, Atom.IntC(1, count)))
        ).foldRight(result(Rhs.Call(name, hidden ++ List(tail, more, next), runtime = false), toC))((l, b) =>
          Expr.Let(l._1, l._2, b)
        )
      )
      val done = put.empty(n)(e => result(Rhs.Call(put.name, hidden ++ List(taken, e, n), runtime = false), toC))
      val body = result(Rhs.Switch(head, List(some -> step, none -> done)), toC)
      Fn(name, hidden ++ List(rest, taken, n), toC, Expr.Let(head, seqEntry(source, "head", List(rest)), body))
    }
    name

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
    * where the member is inherited. `reads`: what the call proves of the tests in the body ([[ReadVersions.grants]]).
    */
  protected def satisfactionBody(
      head: Type,
      member: SymbolId,
      args: List[Type],
      types: List[Type],
      reads: List[(ReadEntry, Int)] = Nil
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
      val atOwn = args == ownIds.map(Type.TypeRef(_, Nil)) && rs.map(_._2) == openTypes(member, at)
      val (name, entries) = versionFor(
        if released.isDefined && args == ownIds.map(Type.TypeRef(_, Nil)) &&
          symbols.preludeMember("Resource", "release").exists(_.id == unit.identity(member))
        then released.get
        else if atOwn && roots.contains(exported) then exported
        else
          s"${symbols.render(at)} satisfies ${symbols(b.cap).name}: $static${b.fn.name}" +
            rs.map((_, t) => s"[${shown(t)}]").mkString
        ,
        reads
      )
      val fn = b.fn
      if effectRow(m.info).effects.isEmpty then pureCode += name
      lawful(at, unit.identity(member)).foreach(monoids(_) = name)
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

        /** A `release` body takes the evidence of its satisfaction's row (resource ownership, item 52), another one that
          * of its member's own type parameters, but not of that of a `cons`: its tail is a value of the satisfying type.
          */
        def fixedByCaller(p: SymbolId) = TypeOps.rowVariable(symbols, p) || sequencingCons(member)
        val evidence = evidenceSlots(releaseRowOf(b.member, at), scope).map(slot => slot.key -> evidenceVar(slot)) ++
          cleanupParams(name, rs.map((p, t) => if fixedByCaller(p) then Type.UnitType else t))
        val sig = Signature(bodyHidden(args ++ rs.map(_._2)) ++ evidence.map(_._2), params, ret)
        val held = scope.copy(evidence = evidence.toMap)

        /** The package's body itself where the type parameters stay: a table's entry has [[Generated.R]] for its only one,
          * whose version may have this name.
          */
        def callee(pkg: String)(k: Rhs.Call => Expr): Expr =
          if atOwn || args == own && types == List(Generated.R) then
            k(Rhs.Call(s"$pkg::$exported", sig.hidden, runtime = true))
          else
            val open = openTypes(member, self)
            val generic = satisfactionBody(head, member, own, open).get
            val (ps, ts) = (own ++ open).zip(args ++ rs.map(_._2)).filter((p, _) => isTypeParam(p)).unzip
            memberEvidence(generic, rs.map(_._2), held, fn.span)(evs =>
              k(Rhs.Call(generic, hiddenAt(bodyHidden(own ++ open), ps, ts) ++ evs, false))
            )
        b.from.fold(inPrelude.withValue(b.prelude)(granting(entries)(code(name, sig, fn, held))))(pkg =>
          forward(name, sig, scope)(callee(pkg))
        )
      }
    }

  /** `t` with the member of `Monoid` that `member` is, where the laws of `Monoid` hold of `t` for more than its `==`:
    * they hold of every type that satisfies it (`spec/stdlib.md` Rule S4.18.b), and equal values of `t` are one value
    * where it is `Substitutive`.
    */
  private def lawful(t: Type, member: SymbolId): Option[(Type, String)] =
    List("zero", "combine").find(m => symbols.preludeMember("Monoid", m).exists(_.id == member)).map(t -> _)
      .filter(_ => unit.typing.exists(fixed.typer.Merges.structural(_, t).isEmpty))

  /** Function `name`, which calls the function that `callee` gives, with its hidden arguments, on its own parameters. */
  private[backend] def forward(name: String, sig: Signature, scope: Scope)(callee: (Rhs.Call => Expr) => Expr): Fn =
    val vars = sig.params.map { p =>
      val t = concrete(p.tpe, scope.sigma, scope.bounds)
      typed(fresh(p.name, ctype(t, p.span)), t, p.span)
    }
    val result = fresh("r", ctype(concrete(sig.ret, scope.sigma, scope.bounds), Span.NoSpan))
    val body = callee(f => Expr.Let(result, f.copy(args = f.args ++ vars), Expr.Ret(result)))
    Fn(name, sig.hidden ++ vars, result.ctype, body)

  /** What `member`'s own type parameters are in code for all types, on a satisfying type `at`: themselves, but for the
    * tail of a `cons`, which is an `at` ([[sequencingCons]]).
    */
  private def openTypes(member: SymbolId, at: Type): List[Type] =
    if sequencingCons(member) then List(at) else symbols.typeParamsOf(member).map(Type.TypeRef(_, Nil)).toList

  /** Lower the body that the package exports as `root` ([[Imports.exportName]]). */
  private[backend] def memberRoot(root: String): Unit =
    satisfactionBodies.keys.find((self, m) =>
      root == Imports.exportName(symbols, symbols.render(self), symbols(m))
    ) match
      case Some((self, m)) =>
        val own = satisfier(self).flatMap(instanceOf).fold(Nil)((d, _) => ownParams(d))
        val at = satisfier(self).flatMap(instanceOf).fold(self)((d, _) => Type.TypeRef(d, own))
        val _ = satisfactionBody(self, m, own, openTypes(m, at))
      case None => report(s"missing exported member `$root`")
