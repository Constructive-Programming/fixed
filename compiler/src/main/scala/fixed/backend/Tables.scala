package fixed.backend

import fixed.core.{SymKind, SymbolId, SymbolTable, Type, render}
import fixed.prover.VarType
import fixed.typer.Members
import fixed.util.Span

/** Capability tables (`spec/compilation_model.md` Rule CM4.2) for the (type, capability) pairs code
  * asks for, built on demand. A table has one entry per member of the capability, in the canonical
  * order of [[Tables.members]]. Each entry is an adapter function (Rule CM4.6): it takes the table,
  * then the witnesses of the member's own type parameters (Rule CM4.3), then its arguments, all
  * owned, then the position where [[positioned]]; only the table calls it, so it has the slot convention.
  *
  * Primitive types and `String` have compiler-provided entries. Their members' arguments are scalars
  * or are consumed by the runtime function the entry calls, so no entry has a borrowed value to drop.
  * A scalar's other members are the program's `satisfies` bodies.
  * A data type's entries call members generated once, polymorphic in its own type parameters, and
  * pass them the static witnesses of the instance's arguments: the adapter is per instance, the
  * member's body is shared. A member a `satisfies` body defines calls that body ([[Satisfied]]):
  * the program's before anything generated, the prelude's where nothing is. An adapter reaches its
  * member through an ordinary call, so where the member only reads an argument, reference counting drops it in the adapter. An auto-flat-struct's
  * entries are its constructor and a field reader per field, which drops the struct it receives.
  *
  * A member of the language the backend does not build yet ([[Tables.unbuilt]]) gets a null entry;
  * no lowering asks for one. Any other member a type does not define makes the table an error. The
  * hidden entries `lt` and `le` stand in for `compare` (`docs/plans/phase-4.1-baseline-specialiser.md`
  * §2, "plan §2" below); a data type builds them from the `compare`, the program's or the derived one
  * ([[Satisfied.compareOf]]), `String` from the runtime's order of strings ([[Satisfied.stringOrder]]),
  * a scalar from a comparison.
  */
private[backend] trait Tables extends Satisfied:
  this: Lower =>

  /** A sum capability's `fold` on the data type representing it: callbacks follow the capability's
    * constructor requirements; the data's derived fold takes them in variant order. For each
    * variant, the index of the argument that handles it.
    */
  protected def mappedFold(cap: SymbolId, recvType: Type, arity: Int): Option[List[Int]] =
    dataOf(recvType).flatMap { (data, _) =>
      val ctors = symbols.membersOf(cap).filter(_.kind == SymKind.StaticMethod).map(_.name).toList
      val variants = symbols.variantsOf(data).map(_.name).toList
      val variantOf = ctors.map(c => symbols.constructorsOf(cap, c).find(_._1 == data).map(_._2))
      Option.when(ctors.size == arity && variantOf.forall(_.isDefined) && variantOf.flatten.toSet == variants.toSet)(
        variants.map(v => variantOf.indexOf(Some(v)))
      )
    }

  /** The table of capability `cap` at type `t`, or why there is none. */
  def table(t: Type, cap: SymbolId): Either[String, Atom.StaticTable] =
    if typeParamsIn(t).nonEmpty then Left(s"no static table at `${symbols.render(t)}`, which has type parameters")
    else entries(t, cap)

  /** The table of `cap` at `t` with an entry per member, or why there is none. */
  private def entries(t: Type, cap: SymbolId): Either[String, Atom.StaticTable] =
    val known = Scalars.scalar(t).isDefined || dataOf(t).isDefined || isByteBuffer(t) || productFields(t).isDefined
    val name = symbols(cap).name
    Option.when(known)(ctype(t, Span.NoSpan)) match
      case Some(c) =>
        val members = Tables.members(symbols, cap)
        val built = members.map(entry(t, c, cap, _))
        val missing = members.zip(built).collect { case (m, None) => m }
        missing.find(m => !foreign.value.exists(_(m))) match
          case Some(m) => Left(s"`${symbols.render(t)}` does not define `$name.$m`")
          case None    => Right(Atom.StaticTable(s"${symbols.render(t)}:$name", built.map(e => (e.getOrElse(""), ""))))
      case None => Left(s"no table of `$name` at `${symbols.render(t)}`")

  /** Whether the table being built is for a function of another package, and the members it may then lack, whose entries
    * are null ([[Callees.checkEntries]]). Only such a table has an array's own members ([[Arrays.arrayFunction]]): a
    * function of the program is compiled at the array type instead, where a read or a write is in its place.
    */
  private[backend] val foreign = scala.util.DynamicVariable(Option.empty[Set[String]])

  /** The number of entries and the captured hidden variables of the run-time table being built. */
  private val capturing = scala.util.DynamicVariable((0, List.empty[Atom.Var]))

  /** The capability a data type's own parameters have while its run-time table is built: the
    * derived `show`, `eq` and `compare` reach a field of a parameter's type through its table of it. */
  private val assumed = scala.util.DynamicVariable(Map.empty[Type, SymbolId])

  /** The table of `cap` at `t`, a data type whose arguments mention type parameters, built at run
    * time from the hidden arguments of its own parameters ([[Atom.DynTable]]): their witnesses and
    * tables, the table of `cap` itself where it is `Show`, `Eq`, `PartialOrd` or `Ord`, which the derived member needs.
    * A type that grows under polymorphic recursion has no static table to enumerate. The entries
    * are built once, at the data type's own parameters; a member they call that needs a hidden
    * parameter the table does not hold makes it an error.
    */
  private def dynamicTable(t: Type, cap: SymbolId): Either[String, Atom.DynTable] =
    dataOf(t).toRight(s"no table at `${symbols.render(t)}`, which has type parameters").flatMap { (data, args) =>
      val own = ownParams(data)
      val derivedCap = Option.when(fixed.typer.Satisfaction.fromFields(symbols.preludeName(cap)))(cap)
      assumed.withValue(derivedCap.fold(Map.empty)(c => own.map(_ -> c).toMap)) {
        val layout = own.flatMap(hiddenOf)
        val tooMany = s"a table at `${symbols.render(t)}` holds more than ${Tables.maxCaptures} witnesses and tables"
        for
          captures <- hiddenArgs(own.zip(args))
          _ <- Either.cond(captures.size <= Tables.maxCaptures, (), tooMany)
          table <-
            capturing.withValue((Tables.members(symbols, cap).size, layout))(entries(Type.TypeRef(data, own), cap))
          entryFns = table.entries.map(_._1).filter(_.nonEmpty)
          _ <- (entryFns ++ entryFns.flatMap(e => Core.callees(functionNamed(e).body))).distinct.map(functionNamed)
            .collectFirst {
              case f if (freeWitnessed(f.body) -- f.params).nonEmpty =>
                s"`${f.name}` needs ${(freeWitnessed(f.body) -- f.params).map(_.name).mkString(", ")}, which it does not take"
            }.toLeft(())
        yield Atom.DynTable(table, captures)
      }
    }

  /** The entries of the table of `cap` at `t`: static, or built at run time where `t` mentions type parameters. */
  protected def layoutOf(t: Type, cap: SymbolId): Option[Atom.StaticTable] =
    if typeParamsIn(t).nonEmpty then dynamicTable(t, cap).toOption.map(_.layout) else table(t, cap).toOption

  /** The bounds of type parameter `p` (declared, or implicit for an anonymously bound parameter type), aliases
    * expanded, in the order written.
    */
  protected def boundRefs(p: Type): List[Type] =
    val bounds = p match
      case Type.TypeRef(id, _) if symbols(id).kind == fixed.core.SymKind.TypeParam => symbols(id).info
      case _ => implicitBounds.getOrElse(p, Type.IsBound(Nil))
    match
      case Type.IsBound(bs) => bs
      case c                => List(c)
    Members.expandAliases(symbols, bounds)

  /** The capabilities of type parameter `p`'s bound set that get a table (Rule CM4.3): aliases
    * expanded, in the order written; a capability without members has none, and neither has one
    * that another capability of the set extends, whose table already holds its members.
    */
  protected def boundCaps(p: Type): List[SymbolId] =
    val caps =
      (boundRefs(p).collect { case Type.CapRef(c, _, _) => c } ++
        assumed.value.get(p)).distinct
    val tabled = caps.filter(Tables.members(symbols, _).nonEmpty)
    tabled.filterNot(c => tabled.exists(d => d != c && Tables.reached(symbols, d).contains(c)))

  /** Whether `N.fromI64` on type parameter `p` is `Numeric`'s: `p` is bounded by the prelude's
    * `Numeric` and by no other capability that declares a `fromI64` of its own.
    */
  protected def numericParam(p: Type): Boolean =
    val (numeric, others) = boundCaps(p).partition(Tables.reached(symbols, _).contains(symbols.prelude("Numeric")))
    numeric.nonEmpty && !others.exists(Tables.members(symbols, _).contains("fromI64"))

  /** The table parameter of type parameter `p` for capability `cap`. */
  protected def tableOf(p: Type, cap: SymbolId): Atom.Var =
    Atom.Var(s"t.${witnessVar(p).name.stripPrefix("w.")}.${symbols(cap).name}", CType.Table)

  /** The hidden parameters of type parameter `p`: its witness, then a table per capability of its
    * bound set (Rule CM4.3).
    */
  private[backend] def hiddenOf(p: Type): List[Atom.Var] =
    if isRow(p) then Nil else witnessVar(p) :: boundCaps(p).map(tableOf(p, _))

  /** The members of the table that each of [[hiddenOf]] is, in order: none for the witness. */
  private[backend] def hiddenMembers(p: Type): List[List[String]] =
    hiddenOf(p).zip(Nil :: boundCaps(p).map(Tables.members(symbols, _))).map(_._2)

  /** The hidden parameters of a `satisfies` body at `types`: the witness and the tables of the
    * declared bounds (not those [[assumed]] adds) of each type parameter they mention.
    */
  private[backend] def bodyHidden(types: List[Type]): List[Atom.Var] =
    assumed.withValue(Map.empty)(types.flatMap(typeParamsIn).distinct.flatMap(hiddenOf))

  /** Each hidden parameter of type parameter `p` with its argument at type `a`, built when asked for. */
  private def hiddenFor(p: Type, a: Type): List[(Atom.Var, () => Either[String, Atom])] =
    if isRow(p) then Nil
    else
      (witnessVar(p) -> (() => Right(witnessAtom(a)))) :: boundCaps(p).map(c =>
        tableOf(p, c) -> (() => foreign.withValue(uncalledEntries.get(p))(tableAtom(a, c)))
      )

  /** The arguments for hidden parameters `params` of a function built at `own`, called at `args`. */
  private[backend] def hiddenAt(params: List[Atom.Var], own: List[Type], args: List[Type]): List[Atom] =
    hiddenTried(params, own, args).map(_.fold(why => { report(why); Atom.UnitC }, identity))

  /** [[hiddenAt]], each argument or why there is no such table. */
  private def hiddenTried(params: List[Atom.Var], own: List[Type], args: List[Type]) =
    val at = own.zip(args).flatMap(hiddenFor).toMap
    params.map(p => at(p)())

  /** Whether the types `args` have every table that `f`, built at `own`, takes. */
  protected def tabled(f: String, own: List[Type], args: List[Type]): Boolean =
    hiddenParams(f).forall(hiddenTried(_, own, args).forall(_.isRight))

  /** [[hiddenAt]] for `f`; a generated member still being built takes only witnesses. */
  private[backend] def hiddenArgsOf(f: String, own: List[Type], args: List[Type]) =
    hiddenParams(f).fold(args.map(witnessAtom))(hiddenAt(_, own, args))

  /** The hidden arguments of a call that instantiates each type parameter of `params` at its type:
    * per parameter in the order of [[hiddenOf]], the witness of its type and its tables; or why a
    * table cannot be had.
    */
  protected def hiddenArgs(params: List[(Type, Type)]): Either[String, List[Atom]] =
    val (whys, args) = params.flatMap(hiddenFor).map(_._2()).partitionMap(identity)
    whys.headOption.toLeft(args)

  /** The table of capability `cap` at type `t` where the code being lowered runs: the table
    * parameter of a type parameter whose bound set has `cap`, the static table of a known type,
    * else a table built at run time.
    */
  protected def tableAtom(t: Type, cap: SymbolId): Either[String, Atom] =
    if isTypeParam(t) then
      Either.cond(
        boundCaps(t).contains(cap),
        tableOf(t, cap),
        s"no table of `${symbols(cap).name}` for `${symbols.render(t)}`, whose bound set has none of its own"
      )
    else if typeParamsIn(t).nonEmpty then dynamicTable(t, cap)
    else table(t, cap)

  /** The entry of `member`: its adapter, `""` for a null entry, `None` if `t` does not define it.
    * Compiler-provided and null entries are for members of the prelude's capabilities (and the
    * hidden `lt` and `le`), not for a program's capability that declares a member of the same name.
    * A scalar's other entries are the program's `satisfies` bodies ([[builtIn]]).
    */
  private def entry(t: Type, c: CType, cap: SymbolId, member: String): Option[String] =
    val capName = declared(cap, member).map(d => symbols.preludeName(d.owner)).getOrElse("")
    val preludeMember = declared(cap, member).forall(d => symbols.preludeName(d.owner).nonEmpty)
    val array = arrayElement(t).filter(_ => preludeMember && foreign.value.isDefined).flatMap { e =>
      val own = ownParams(symbols.prelude("Array"))
      arrayFunction(own, member).map(adapter(entryName(t, cap, member), _, List(e), own))
    }
    val built = array.orElse((dataOf(t), productFields(t)) match
      case (Some(of), _)             => dataEntry(t, of, cap, member)
      case (_, Some((ctor, fields))) => productEntry(ctor, fields, member, entryName(t, cap, member))
      case _ if preludeMember        =>
        bodyEntry(t, cap, member, fromPrelude = false)
          .orElse(primitive(if isBytesType(t) then "Bytes" else symbols.render(t), c, capName, member))
          .orElse(bodyEntry(t, cap, member, fromPrelude = true))
      case _ => bodyEntry(t, cap, member, fromPrelude = false))
    built.map(e => if positioned(cap, member) then withPosition(e) else e)
      .orElse(Option.when(preludeMember && Tables.unbuilt(member))(""))

  /** The name of the entry of `cap`'s `member` in the table at `t`. */
  private def entryName(t: Type, cap: SymbolId, member: String): String =
    s"${symbols.render(t)}:${symbols(cap).name}.$member"

  /** The entry over the `satisfies` body of `member` for `t` (keyed by its [[satisfier]]), the
    * program's or the prelude's as `fromPrelude` says; for a data type, built at its own parameters.
    * It is built at [[memberTypes]], and the entry takes the hidden parameters of each.
    */
  private def bodyEntry(t: Type, cap: SymbolId, member: String, fromPrelude: Boolean): Option[String] =
    val (own, args) = dataOf(t) match
      case Some((data, args)) => (ownParams(data), args)
      case None               => (Nil, Nil)
    for
      d <- declared(cap, member) if hasBody(t, d.id, fromPrelude)
      head <- satisfier(t)
      g <- satisfactionBody(head, d.id, own, memberTypes(d.id))
    yield adapter(entryName(t, cap, member), g, args, own)

  /** The types that a table entry of `member` is built at, one for each type parameter of the member's own: the
    * parameters themselves, or for a single one that has no table [[Generated.R]].
    */
  private[backend] def memberTypes(member: SymbolId): List[Type] =
    symbols.typeParamsOf(member).map(Type.TypeRef(_, Nil)) match
      case List(p) if boundCaps(p).isEmpty => List(Generated.R)
      case ps                              => ps

  /** The declaration of `member` in `cap` or the nearest capability its `extends` chain reaches. */
  protected def declared(cap: SymbolId, member: String): Option[fixed.core.Denotation] =
    Tables.reached(symbols, cap).flatMap(symbols.membersOf).find(_.name == member)

  /** Whether the entry `member` of a table of `c` is the member of that name of `cap`: the same
    * member, or one that restates it (`spec/type_system.md` Rule 6.2).
    */
  protected def declares(c: SymbolId, cap: SymbolId, member: String): Boolean =
    (declared(c, member), declared(cap, member)) match
      case (Some(entry), Some(wanted)) => unit.identity(entry.id) == unit.identity(wanted.id)
      case (entry, _)                  => entry.isEmpty

  /** The entry of `member` in the table of `cap` at `t`, `of` its data type and arguments: an adapter or a constructor. */
  private def dataEntry(t: Type, of: (SymbolId, List[Type]), cap: SymbolId, member: String): Option[String] =
    val (data, args) = of
    val own = ownParams(data)
    val name = entryName(t, cap, member)
    val list = listShaped(data)
    val decl = declared(cap, member)
    val r = decl.flatMap(d =>
      typeParamsIn(d.info).collectFirst { case Type.TypeRef(p, _) if symbols(p).owner == d.id => Generated.R }
    )
    val arity = decl.map(_.info).collect { case Type.ArrowType(lhs, _, _) => Members.params(lhs).size }.getOrElse(0)

    /** The entry over a `satisfies` body: the program's before a generated member, the prelude's after,
      * but before a derived `show`, `eq` or `compare` (`ParseError`'s `show`).
      */
    def body(fromPrelude: Boolean) = bodyEntry(t, cap, member, fromPrelude)
    body(fromPrelude = false).orElse((decl.map(d => symbols.preludeName(d.owner)), member, r) match
      case (_, ctor, _) if decl.exists(_.kind == SymKind.StaticMethod) =>
        capVariant(cap, ctor, t).map(tag =>
          constructor(
            name,
            tag,
            fieldTypes(data, args, symbols.variantsOf(data).toList(tag).id),
            ctype(t, Span.NoSpan)
          )
        ).orElse(impossibleConstructor(cap, ctor, t).map { message =>
          val params = decl.toList.flatMap(_.info match
            case Type.ArrowType(lhs, _, _) => Members.params(lhs)
            case _                         => Nil)
          val capArgs = symbols.satisfactionsOf(Type.TypeRef(data, args)).collectFirst {
            case Type.CapRef(`cap`, as, _) if as.size == args.size => as
          }.getOrElse(args)
          val outer = symbols.typeParamsOf(cap).zip(capArgs).toMap
          panickingEntry(name, params.map(_.substituted(outer)), ctype(t, Span.NoSpan), message)
        })
      case (_, "fold", Some(r)) if mappedFold(cap, t, arity).isDefined =>
        mappedFold(cap, t, arity).map(order =>
          adapter(
            name,
            derivedFold(data, own, r, Span.NoSpan, fixed.typer.Paras.Form.Fold, callbackMayCapture),
            args,
            own,
            order
          )
        )
      case (Some("Folding"), "fold", Some(r)) if list =>
        Some(adapter(name, foldLeft(data, own, r, Span.NoSpan), args, own))
      case (Some("Folding"), "find", _) if list =>
        /** ponytail: the result is fixed to the prelude's `Maybe` and its `Optional` mapping; `spec/type_system.md` Rule 5.1.2
          * lets the signature pick it.
          */
        val maybe = symbols.prelude.get("Maybe").map(Type.TypeRef(_, own.lastOption.toList))
        maybe.map(m =>
          adapter(name, find(Type.TypeRef(data, own), symbols.prelude("Optional"), m, Span.NoSpan), args, own)
        )
      case (Some("Sized"), "size", _) if list =>
        Some(adapter(name, listSize(data, own, Type.PrimType("u64"), Span.NoSpan), args, own))
      case (Some("Functor"), "map", Some(b)) =>
        body(fromPrelude = true)
          .orElse(Some(adapter(name, derivedMap(data, own, b, Span.NoSpan, callbackMayCapture), args, own)))

      /** The derived `clone` shares the receiver: values are immutable (`spec/stdlib.md` §4.11). */
      case (Some("Clone"), "clone", _) =>
        Some(instance(name) {
          val self: Atom.Var = Atom.Var("self", ctype(t, Span.NoSpan))
          Fn(name, List(table, self), self.ctype, Expr.Ret(self))
        })
      case (Some("StrictPartialOrd"), "lt", _) | (Some("PartialOrd"), "le", _) =>
        body(fromPrelude = true).orElse(unwritten(t, member).map((g, _) => adapter(name, g, args, own)))
      case (Some(c), m, _) if derivers.contains((c, m)) =>
        body(fromPrelude = true).orElse(derived(t, derivers((c, m))).map(_._1).map(adapter(name, _, args, own)))
      case _ => body(fromPrelude = true))

  /** A capability-table callback is arbitrary and may capture: keep holes only where no clause can capture. */
  private def callbackMayCapture: Boolean = unit.packageName.nonEmpty || anyCapturingClause

  /** The derived members of Rule 7.4 by prelude capability and member name. */
  private lazy val derivers: Map[(String, String), (SymbolId, List[Type]) => String] =
    Map(
      ("Show", "show") -> derivedShow,
      ("Eq", "eq") -> derivedEq,
      ("Ord", "compare") -> derivedCompare
    )

  /** An auto-flat-struct's entry `name` (`spec/type_system.md` §6.6): its constructor `ctor` builds
    * the struct from `fields`, and a member named like a field reads it.
    */
  private def productEntry(ctor: String, fields: List[(String, Type)], member: String, name: String): Option[String] =
    if member == ctor then Some(constructor(name, 0, fields.map(_._2), CType.Boxed))
    else
      Option(fields.indexWhere(_._1 == member)).filter(_ >= 0).map { i =>
        instance(name) {
          val self: Atom.Var = Atom.Var("self", CType.Boxed)
          val types = fields.map((_, t) => ctype(t, Span.NoSpan))
          val r: Atom.Var = Atom.Var("r", types(i))
          val read = Layout.read(self, Layout.placed(types, flat)(i))
          Fn(name, List(table, self), r.ctype, Expr.Let(r, read, Expr.Ret(r)))
        }
      }

  /** An entry over generated member `g`, built at the data type's own parameters `own`. It takes
    * the table, the member's own witnesses, its evidence, the receiver, then `g`'s callbacks in the capability's
    * order, where `variantOrder(v)` is the capability position of `g`'s callback `v` (identity if
    * empty). `g` gets the static witness and tables of each of `args` for its parameter in `own`.
    */
  private def adapter(
      name: String,
      g: String,
      args: List[Type],
      own: List[Type],
      variantOrder: List[Int] = Nil
  ): String =
    instance(name) {
      val fn = functionNamed(g)
      val (ws, params) = fn.params.splitAt(hiddenParams(g).fold(0)(_.size))
      val moved = own.zip(args).filter((p, a) => p != a)
      val movedHidden = ws.filter(w => moved.exists((p, _) => hiddenOf(p).contains(w)))
      val fixedAt = movedHidden.zip(hiddenAt(movedHidden, moved.map(_._1), moved.map(_._2)))
      val fixed = fixedAt.toMap
      val (entries, captured) = capturing.value
      val (leading, callbacks) = params.splitAt(cleanupCount(g) + 1)
      val inCapOrder =
        if variantOrder.isEmpty then callbacks
        else callbacks.indices.map(i => callbacks(variantOrder.indexOf(i))).toList
      val result: Atom.Var = Atom.Var("r", fn.ret)
      val call = Rhs.Call(g, ws ++ params, runtime = false)
      val entryParams = table :: ws.filterNot(w => fixed.contains(w) || captured.contains(w)) ++ leading ++ inCapOrder

      /** The fixed witnesses are bound by name, so that the layout witnesses computed from them are too ([[Accessors]]). */
      val bound = fixedAt.foldRight(Expr.Let(result, call, Expr.Ret(result)))((wa, body) =>
        Expr.Let(wa._1, Rhs.Move(wa._2), body)
      )
      val layouts = openDeps((result :: entryParams).flatMap(Core.witnessOf).toSet)
      val loaded =
        captured.zipWithIndex.filter((v, _) => (ws.contains(v) || layouts(v)) && !fixed.contains(v)).foldRight(bound) {
          case ((v, i), body) => Expr.Let(v, Rhs.Field(table, Layout.captured(entries, i)), body)
        }
      Fn(name, entryParams, fn.ret, loaded)
    }

  /** A constructor requirement mapped to variant `tag`, whose fields have types `fields`: the
    * variant built from the arguments, a value of Core type `rt`.
    */
  private def constructor(name: String, tag: Int, fields: List[Type], rt: CType): String =
    entryFunction(name, fields, rt)((_, vs) => Rhs.Con(tag, vs))

  /** An `impossible as ctor` entry (`spec/type_system.md` Rule 8.2): panics at the call. */
  private def panickingEntry(name: String, params: List[Type], rt: CType, message: String): String =
    entryFunction(name, params, rt)((_, _) => Rhs.Panic(message))

  /** An entry function taking the table and `params`, returning `rt` after `make`. */
  private def entryFunction(name: String, params: List[Type], rt: CType)(
      make: (Atom.Var, List[Atom.Var]) => Rhs
  ): String =
    instance(name) {
      val vs = params.zipWithIndex.map((pt, i) => Atom.Var(s"a$i", ctype(pt, Span.NoSpan)): Atom.Var)
      val result: Atom.Var = Atom.Var("r", rt)
      Fn(name, table :: vs, rt, Expr.Let(result, make(result, vs), Expr.Ret(result)))
    }

  private def table: Atom.Var = Atom.Var("table", CType.Table)

  /** `op` on `params`; a check without a position of its own reports the entry's ([[Tables.at]]). */
  private def located(op: PrimOp, params: List[Atom.Var]): Rhs =
    op match
      case PrimOp.Checked(_, "", _, _) | PrimOp.Saturating(PrimOp.Div, "") => Rhs.Prim(op, params :+ Tables.at)
      case _                                                               => Rhs.Prim(op, params)

  /** Whether every entry of `cap`'s `member` takes the calling operation's position last (Rule
    * CM4.6): a prelude member whose declared row has an arithmetic effect. The declaration decides,
    * never a satisfier, so every table of it has one convention; a `satisfies` body's entry ignores it.
    */
  private[backend] def positioned(cap: SymbolId, member: String): Boolean =
    declared(cap, member).exists(d =>
      symbols.preludeName(d.owner).nonEmpty &&
        (d.info match
          case Type.ArrowType(_, _, fx) => fx.effects.exists(e => Tables.arithmeticEffects(symbols.preludeName(e.sym)))
          case _                        => false)
    )

  /** Entry `name` with the position parameter appended, once. */
  private def withPosition(name: String): String =
    val f = functionNamed(name)
    if !f.params.contains(Tables.at) then fns(name) = f.copy(params = f.params :+ Tables.at)
    name

  /** A compiler-provided entry of the primitive type or `String` named `t`, of Core type `c`. */
  private def primitive(t: String, c: CType, cap: String, member: String): Option[String] =
    primitiveBody(t, c, cap, member).map((params, rt, e) =>
      instance(s"$t.$member")(Fn(s"$t.$member", table :: params, rt, e))
    )

  /** Whether the compiler provides member `member` of a prelude capability on scalar type `t`: a
    * program's `satisfies` body for it is not used, so that `==`, `show` and the table entry agree.
    * `compare` is not: a program's `satisfies Ord` body on a scalar defines it, as before the
    * compiler provided one (whether a program may do so is open).
    */
  protected def builtIn(t: Type, member: SymbolId): Boolean =
    val cap = symbols.preludeName(symbols(member).owner)
    Scalars.scalar(t).exists(c =>
      cap.nonEmpty && symbols(member).name != "compare" &&
        primitiveBody(symbols.render(t), c, cap, symbols(member).name).isDefined
    )

  /** The parameters, result type and body of [[primitive]]'s entry, if the compiler provides one. */
  private def primitiveBody(t: String, c: CType, cap: String, member: String): Option[(List[Atom.Var], CType, Expr)] =
    val self: Atom.Var = Atom.Var("self", c)
    val other: Atom.Var = Atom.Var("other", c)
    val dist: Atom.Var = Atom.Var("distance", Instructions.u64)
    val numeric = t != "char" && (c match { case CType.Int(_, _) | CType.Float(_) => true; case _ => false })
    def of(params: List[Atom.Var], rhs: Rhs, rt: CType) =
      val res: Atom.Var = Atom.Var("r", rt)
      (params, rt, Expr.Let(res, rhs, Expr.Ret(res)))
    val binary = (op: PrimOp, rt: CType) => of(List(self, other), located(op, List(self, other)), rt)
    val runtime = (f: String, as: List[Atom.Var]) => of(as, Rhs.Call(f, as, runtime = true), CType.Boxed)

    /** On an integer type, every check, at the position the caller passes ([[Tables.at]]). */
    def entry(op: PrimOp) = c match
      case _: CType.Int => PrimOp.Checked(op, "", true, op == PrimOp.Div || op == PrimOp.Rem)
      case _            => op
    val bitEntry: Option[(List[Atom.Var], CType, Expr)] = (cap, member, c) match
      case ("Bits", "not", _: CType.Int) => Some(of(List(self), Rhs.Prim(PrimOp.BitNot, List(self)), c))
      case (k, name, _: CType.Int) if Tables.bitBinary.contains((k, name)) =>
        Some(binary(Tables.bitBinary((k, name)), c))
      case (k, name, CType.Int(_, signed))
          if Tables.bitDistance.contains((k, name)) && (k != "SignedBits" || signed) =>
        Some(of(List(self, dist), Rhs.Prim(Tables.bitDistance((k, name)), List(self, dist)), c))
      case ("BitSize", "bitSize", CType.Int(bits, _)) =>
        Some(of(List(self), Rhs.Move(Atom.IntC(bits, Instructions.u64)), Instructions.u64))
      case (k, name, _: CType.Int) if Tables.bitCount.contains((k, name)) =>
        Some(of(List(self), Rhs.Prim(Tables.bitCount((k, name)), List(self)), Instructions.u64))
      case ("BitComposition", "bitIndex", _: CType.Int) =>
        val res: Atom.Var = Atom.Var("r", CType.Bool)
        Some((
          List(self, dist),
          CType.Bool,
          Tables.bitIndexExpr(self, dist, c, (n, ct) => Atom.Var(n, ct))(rhs => Expr.Let(res, rhs, Expr.Ret(res)))
        ))
      case _ => None
    bitEntry.orElse((member, c) match
      case ("fromI64", CType.Int(64, true)) =>
        val n: Atom.Var = Atom.Var("n", c)
        Some((List(n), c, Expr.Ret(n)))
      case ("fromI64", _) if numeric =>
        val n: Atom.Var = Atom.Var("n", CType.Int(64, signed = true))
        Some(of(List(n), located(entry(PrimOp.Convert), List(n)), c))
      case ("negate", _) if numeric => Some(of(List(self), located(entry(PrimOp.Neg), List(self)), c))
      case (name, _) if numeric && Arith.unchecked(name, c, "").isDefined =>
        val params = if name.endsWith("Negate") then List(self) else List(self, other)
        Arith.unchecked(name, c, "").map(op => of(params, located(op, params), c))
      case (op, _) if numeric && Tables.arithmetic.contains(op) => Some(binary(entry(Tables.arithmetic(op)), c))
      case ("eq", CType.Boxed)                                  =>
        Some(of(List(self, other), Rhs.Call("fx_str_eq", List(self, other), runtime = true), CType.Bool))
      case ("eq", _)                               => Some(binary(PrimOp.Eq, CType.Bool))
      case (name, _) if Tables.ieee.contains(name) => Some(binary(Tables.ieee(name), CType.Bool))
      case ("isNaN", _: CType.Float) => Some(of(List(self), Rhs.Prim(PrimOp.Ne, List(self, self)), CType.Bool))
      case (name, _: CType.Float) if Tables.floatUnary.contains(name) =>
        Some(of(List(self), Rhs.Prim(Tables.floatUnary(name), List(self)), c))
      case (name, _: CType.Float) if Tables.truncations.contains(name) =>
        val checked = located(PrimOp.Checked(PrimOp.Truncate, "", true, false), List(self))
        Some(of(List(self), checked, Tables.truncations(name)))
      case ("toF64" | "toF32", _) if numeric =>
        Some(of(List(self), Rhs.Prim(PrimOp.ToFloat, List(self)), CType.Float(if member == "toF64" then 64 else 32)))
      case (name, _: CType.Int) if Tables.conversion(name, c, "").isDefined =>
        Tables.conversion(name, c, "").map((op, to) => of(List(self), located(op, List(self)), to))
      case ("pi", _: CType.Float)                            => Some(of(Nil, Rhs.Move(Atom.FloatC(Tables.pi, c)), c))
      case ("lt", _) if numeric || t == "char"               => Some(binary(PrimOp.Lt, CType.Bool))
      case ("le", _) if numeric || t == "char"               => Some(binary(PrimOp.Le, CType.Bool))
      case ("lt" | "le", _) if t == "String" || t == "Bytes" =>
        val op = if member == "lt" then PrimOp.Lt else PrimOp.Le
        Some((
          List(self, other),
          CType.Bool,
          stringOrder(self, other)(c => of(Nil, Rhs.Prim(op, List(c, zeroOrder)), CType.Bool)._3)
        ))
      case ("compare", _) if numeric || t == "char" || t == "String" || t == "Bytes" =>
        val at =
          if t == "String" then Type.TypeRef(symbols.prelude(t), Nil)
          else if t == "Bytes" then bytesType
          else Type.PrimType(t)
        Some((List(self, other), orderType, compareValues(at, self, other)(Expr.Ret(_))))
      case ("concat", CType.Boxed)               => Some(runtime("fx_str_concat", List(self, other)))
      case ("size", CType.Boxed) if t == "Bytes" =>
        Some(of(List(self), Rhs.Call("fx_array_len", List(self), runtime = true), CType.Int(64, signed = false)))
      case ("tail", CType.Boxed) if t == "Bytes" =>
        Some(of(List(self), byteTail(self), CType.Boxed))
      case ("head", CType.Boxed) if t == "Bytes" =>
        val maybe = optionalU8Type
        val mt = ctype(maybe, Span.NoSpan)
        val opt = symbols.prelude("Optional")
        val out = fresh("out", mt)
        val tags = (capVariant(opt, "some", maybe).getOrElse(0), capVariant(opt, "none", maybe).getOrElse(1))
        val (u64, u8) = (CType.Int(64, signed = false), CType.Int(8, signed = false))
        val body =
          tested(self, Atom.IntC(0, u64), oneByte, u8, tags, mt)(rhs => Expr.Let(out, rhs, Expr.Ret(out)))
        Some((List(self), mt, body))
      case ("empty", CType.Boxed) if t == "Bytes" =>
        Some(of(Nil, Rhs.Call("fx_bytes_empty", Nil, runtime = true), CType.Boxed))
      case ("cons", CType.Boxed) if t == "Bytes" =>
        /** Entries receive the tail converted to this table's own type (`Lower.tableCall`,
          * `Methods.bytesCons`), so `other` is a flat buffer, not a list or another sequence.
          */
        val h: Atom.Var = Atom.Var("h", CType.Int(8, signed = false))
        Some(of(List(h, other), Rhs.Call("fx_bytes_cons", List(h, other), runtime = true), CType.Boxed))
      case ("show", CType.Boxed) => Some((List(self), c, Expr.Ret(self)))
      case ("clone", _)          => Some((List(self), c, Expr.Ret(self)))
      case _                     => None)

object Tables:

  /** Same-width binary bit operations on integers (`Bits`). */
  private[backend] val bitBinary: Map[(String, String), PrimOp] = Map(
    ("Bits", "and") -> PrimOp.BitAnd,
    ("Bits", "or") -> PrimOp.BitOr,
    ("Bits", "xor") -> PrimOp.BitXor
  )

  /** Bit operations taking a `u64` distance and returning `Self` (`Bits`, `SignedBits`, `BitRotation`). */
  private[backend] val bitDistance: Map[(String, String), PrimOp] = Map(
    ("Bits", "shiftLeft") -> PrimOp.Shl,
    ("Bits", "shiftRightLogical") -> PrimOp.LShr,
    ("SignedBits", "shiftRightArithmetic") -> PrimOp.AShr,
    ("BitRotation", "rotateLeft") -> PrimOp.Rotl,
    ("BitRotation", "rotateRight") -> PrimOp.Rotr
  )

  /** Unary bit counts returning `u64` (`BitComposition`). */
  private[backend] val bitCount: Map[(String, String), PrimOp] = Map(
    ("BitComposition", "countOnes") -> PrimOp.Ctpop,
    ("BitComposition", "leadingZeros") -> PrimOp.Ctlz,
    ("BitComposition", "trailingZeros") -> PrimOp.Cttz
  )

  /** `self.bitIndex(dist)` on an integer of Core type `c`: `(self.shiftRightLogical(dist) & 1) != 0`. */
  private[backend] def bitIndexExpr(
      self: Atom,
      dist: Atom,
      c: CType,
      fresh: (String, CType) => Atom.Var
  )(finish: Rhs => Expr): Expr =
    val shifted = fresh("bsh", c)
    val masked = fresh("bmask", c)
    Expr.Let(
      shifted,
      Rhs.Prim(PrimOp.LShr, List(self, dist)),
      Expr.Let(
        masked,
        Rhs.Prim(PrimOp.BitAnd, List(shifted, Atom.IntC(1, c))),
        finish(Rhs.Prim(PrimOp.Ne, List(masked, Atom.IntC(0, c))))
      )
    )

  private val arithmetic =
    Map("add" -> PrimOp.Add, "sub" -> PrimOp.Sub, "mul" -> PrimOp.Mul, "div" -> PrimOp.Div, "rem" -> PrimOp.Rem)

  /** A table entry's position parameter (Rule CM4.6): where a check of the entry that fails reports. */
  private[backend] val at: Atom.Var = Atom.Var("at", CType.Position)

  private val arithmeticEffects = Set("Overflow", "DivideByZero")

  /** `Float`'s members of one operand that are one float operation (`spec/stdlib.md` Rules S4.9.h, S4.9.i). */
  private[backend] val floatUnary: Map[String, PrimOp] = Map(
    "sqrt" -> PrimOp.Sqrt,
    "abs" -> PrimOp.Abs,
    "sin" -> PrimOp.Sin,
    "cos" -> PrimOp.Cos,
    "exp" -> PrimOp.Exp,
    "log" -> PrimOp.Log,
    "floor" -> PrimOp.Floor
  )

  /** `Float`'s truncations, each with the integer type it gives (Rule S4.9.j). */
  private val truncations: Map[String, CType] = Map(
    "truncateToI64" -> CType.Int(64, signed = true),
    "truncateToU64" -> CType.Int(64, signed = false),
    "truncateToU8" -> CType.Int(8, signed = false)
  )

  /** `ToInteger`'s `member` on an integer of type `from` (Rule S4.9.l): its operation, checked at `at` where the type
    * it gives does not have every value of `from`, and that type.
    */
  private def conversion(member: String, from: CType, at: String): Option[(PrimOp, CType)] =
    def signed(t: VarType) = t.lo < 0
    VarType.target(member).zip(Some(from).collect { case CType.Int(n, s) => s"${if s then "i" else "u"}$n" }).map {
      (to, name) =>
        val all = VarType.integer(name).exists(to.holds)
        val op = if all then PrimOp.Convert else PrimOp.Checked(PrimOp.Convert, at, true, false)
        op -> CType.Int(to.spelling.drop(1).toInt, signed(to))
    }

  /** The operation of a scalar's member of one operand in `Float`, `ToFloat` or `ToInteger`, on type `t`, checked at
    * `at`: the float operations above, the conversions (Rules S4.9.j, S4.9.l) and the truncations, whose range is
    * checked (`Overflow`).
    */
  private[backend] def scalarUnary(cap: String, member: String, t: CType, at: String): Option[PrimOp] =
    (cap, member) match
      case ("Float", name) if floatUnary.contains(name)  => floatUnary.get(name)
      case ("Float", name) if truncations.contains(name) => Some(PrimOp.Checked(PrimOp.Truncate, at, true, false))
      case ("ToFloat", "toF64" | "toF32")                => Some(PrimOp.ToFloat)
      case ("ToInteger", name)                           => conversion(name, t, at).map(_._1)
      case _                                             => None

  /** `Float`'s comparisons: the IEEE ones, `fcmp oeq`, `olt`, `ole` (`spec/stdlib.md` Rule S4.9.f). */
  private[backend] val ieee = Map("ieeeEq" -> PrimOp.Eq, "ieeeLt" -> PrimOp.Lt, "ieeeLe" -> PrimOp.Le)

  /** The (capability, member) pairs that are one binary primitive operation on a scalar. */
  private[backend] val scalarBinary: Map[(String, String), PrimOp] =
    arithmetic.map((name, op) => ("Numeric", name) -> op) + (("Eq", "eq") -> PrimOp.Eq) ++ ieee.map(("Float", _) -> _)

  /** The most witnesses and tables a table built at run time holds (`fx_table` in the runtime). */
  private val maxCaptures = 64

  /** Members of the language the backend builds no entry for yet where no `satisfies` body defines
    * them and nothing derives them (`find` only for list-shaped data).
    */
  private val unbuilt = Set("foldRight", "head", "tail", "find")

  /** `pi` (`spec/stdlib.md` Rule S4.9.h): the nearest `f64`, which an `f32` constant rounds to the nearest `f32`. */
  private[backend] val pi: BigDecimal = BigDecimal(math.Pi)

  /** The canonical, frozen member order of capability `cap`'s tables: its own members in
    * declaration order, then those of each capability its `extends` chain reaches, depth first in
    * the order written (`spec/type_system.md` §6.2), each name once, at its first occurrence. `StrictPartialOrd`'s `lt`
    * and `PartialOrd`'s `le`, the comparison operators, mean in a table of `Ord` what `compare` means through `Order`: `lt(a, b)` is
    * `a.compare(b)` being `Order.Less`, `le(a, b)` its not being `Order.Greater` (plan §2).
    */
  def members(symbols: SymbolTable, cap: SymbolId): List[String] =
    val caps = reached(symbols, cap)
    val declared = caps.flatMap(symbols.membersOf).filter(m => Set(SymKind.Method, SymKind.StaticMethod)(m.kind))
    declared.map(_.name).distinct

  /** `cap` and the capabilities its `extends` chain reaches, depth first in the order written. */
  def reached(symbols: SymbolTable, cap: SymbolId): List[SymbolId] = reachedWith(symbols, cap).map(_._1)

  /** [[reached]], each with the arguments its `extends` clause wrote, in terms of `cap`'s parameters. */
  def reachedWith(symbols: SymbolTable, cap: SymbolId): List[(SymbolId, Option[List[Type]])] =
    fixed.typer.MemberTables.reached(symbols, cap, None, scala.collection.immutable.BitSet.empty)
