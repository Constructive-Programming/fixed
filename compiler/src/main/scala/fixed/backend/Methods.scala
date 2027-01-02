package fixed.backend

import fixed.ast.Trees
import fixed.core.*
import fixed.source.Span
import fixed.typer.{Members, Resolution, Unfolding}

/** Calls with a receiver or a qualifier. `x.m(…)` ([[method]]) is a static member of an integer
  * type (`u64.max`, `u64.parse(s)`), a field read, a capability's table entry, a `satisfies` body,
  * a generated member, a scalar primitive or a runtime function; `Q.m(…)` ([[static]]) is a constructor, a capability constructor, an
  * effect operation ([[Handlers]]) or a `std.io` call.
  */
private[backend] trait Methods:
  this: Lower =>

  private[backend] def method(m: Trees.MethodCall, sc: Scope)(k: K): Expr =
    val recvType = typeOf(m.receiver, sc)
    (m.receiver, unit.resolutionOf(m)) match
      case (Trees.Ident(p, _), _)
          if !sc.env.contains(p) && !globals.contains(p) && fixed.typer.Satisfaction.primitives(p) =>
        primStatic(p, m, sc)(k)
      case (_, None) if productField(recvType, m.method).isDefined => fieldRead(recvType, m, sc)(k)
      case _ => memberCall(m, sc)(resolved(m, recvType, _))(heapClone(m, recvType, sc)(k))

  /** `k`, behind `fx_clone` where `m` is a `clone` of a data cell, derived or written, at a type the
    * code knows: its result is a heap cell (`spec/memory_management.md` Rule MM5.5.a). The call is a
    * use that is not a read, so neither [[ScalarReplace]] nor [[Frames]] removes the cell or places
    * it on a frame, [[Memory]] gives the receiver an unbounded escape and [[Versions]] takes the
    * result as shared; the receiver, built here or passed in, is a heap or static cell, which the
    * result shares. A type parameter's `clone` goes through its table, whose arguments escape anyway.
    */
  private def heapClone(m: Trees.MethodCall, recvType: Type, sc: Scope)(k: K): K =
    val clone = unit.resolutionOf(m).exists {
      case Resolution.CapMember(cap, member) => symbols.preludeName(cap) == "Clone" && symbols(member).name == "clone"
      case _                                 => false
    }
    if clone && dataOf(recvType).isDefined && !isByteBuffer(recvType) && ctype(recvType, m.span).boxed then
      r => bind(Rhs.Call(Methods.cloneCell, List(r), runtime = true), m, sc)(k)
    else k

  /** Whether `t` is codata with one observation, whose value is the function of that observation (Rule CM3.10). */
  private[backend] def observed(t: Type): Boolean = t match
    case Type.TypeRef(d, _) if fixed.typer.Codata.is(symbols, d) =>
      symbols.variantsOf(d).forall(v => symbols.fieldsOf(v.id).size == 1)
    case _ => false

  private[backend] def isCodata(t: Type): Boolean = shape(t).fold(t match
    case Type.TypeRef(d, _) => fixed.typer.Codata.is(symbols, d)
    case _                  => false)(_.codata)

  /** Whether values of type `t` are codata or have some in them. */
  private[backend] def codata(t: Type): Boolean = shape(t).fold(names(t)(_ => false))(_.mentions)

  /** Whether `t` names codata, or a type that `other` holds of. */
  private def names(t: Type)(other: SymbolId => Boolean): Boolean =
    t.any { case fixed.core.TypeF.TypeRefF(d, as) =>
      as.contains(true) || fixed.typer.Codata.is(symbols, d) || other(d)
    }

  /** Whether a value of type `t` may have codata in it at any depth, as a `Step` whose `rest` is a stream; `seen` are the
    * data types it is in.
    */
  private[backend] def carries(t: Type, seen: Set[SymbolId] = Set.empty): Boolean =
    shape(t).fold(names(t)(d =>
      !seen(d) && symbols(d).kind == SymKind.Data &&
        symbols.variantsOf(d).exists(v => symbols.fieldsOf(v.id).exists(f => carries(f.info, seen + d)))
    ))(_.carries)

  /** Whether function `id`, at type arguments `at`, takes or gives codata: its clones are what fusion reads (Rule
    * 7.7.d).
    */
  private[backend] def streams(id: SymbolId, at: List[Type]): Boolean = codata(symbols(id).info) || at.exists(codata)

  /** Observation `index` of codata value `r` of type `of`: its function, called with the evidence of its row. */
  private def observation(r: Atom, of: Type, variant: SymbolId, index: Int, m: Trees.MethodCall, sc: Scope)(k: K)
      : Expr =
    val delayed = dataOf(of).toList.flatMap((d, args) => fieldTypes(d, args, variant))
    delayed.lift(index).fold(unsupported(m.span, s"observation `${m.method}` of ${symbols.render(of)}", k)) { t =>
      val row = effectRow(t)
      val at = Layout.fieldsOf(ctype(of, m.span), delayed.map(ctype(_, m.span)), 0, flat)
      val f = typed(fresh("observe", ctype(t, m.span)), t, m.span)
      if rowMayCaptureNamed(row, sc) then markYieldClosure(f)
      Expr.Let(
        f,
        if observed(of) then Rhs.Move(r) else Layout.read(r, at(index)),
        withCleanupEvidence(row, sc, m.span)(scc =>
          bind(Rhs.CallClosure(f, evidenceArgs(cleanupRow(row), scc, m.span)), m, sc)(k)
        )
      )
    }

  /** The operation of `m`, member `name` of `cap` without arguments, on a scalar of type `t` ([[Tables.scalarUnary]]). */
  private def scalarUnary(cap: String, name: String, t: Type, m: Trees.MethodCall): Option[PrimOp] =
    Scalars.scalar(t).flatMap(Tables.scalarUnary(cap, name, _, position(m.span)))

  /** `m` by the typer's resolution of it: none, a nested `fn` or an arithmetic one is unsupported. A derived `show`
    * joins its text by the built-in `concat`, whatever the program's `String` has in its place.
    */
  private def resolved(m: Trees.MethodCall, recvType: Type, sc: Scope)(k: K): Expr =
    val args = m.args.getOrElse(Nil)
    lazy val listLike = dataOf(recvType).exists((d, _) => listShaped(d))

    /** Whether the receiver is a scalar, a `String`/`Bytes` or a data value, whose `show` and `compare` the backend builds. */
    lazy val known = Scalars.scalar(recvType).isDefined || isByteBuffer(recvType) || dataOf(recvType).isDefined
    def withArg(arg: fixed.ast.Tree)(f: (Atom, Atom) => Expr) = expr(m.receiver, sc)(r => expr(arg, sc)(f(r, _)))
    unit.resolutionOf(m) match
      case Some(Resolution.Field(variant, index)) =>
        dataOf(recvType) match
          case Some((data, dargs)) =>
            val types = fieldTypes(data, dargs, variant).map(ctype(_, m.span))
            val at =
              Layout.fieldsOf(
                ctype(recvType, m.span),
                types,
                symbols.variantsOf(data).indexWhere(_.id == variant),
                flat
              )
            expr(m.receiver, sc)(r => bind(Layout.read(r, at(index)), m, sc)(k))
          case None => unsupported(m.span, s"field `${m.method}` of ${symbols.render(recvType)}", k)
      case Some(Resolution.Observe(variant, index)) =>
        expr(m.receiver, sc)(r => observation(r, recvType, variant, index, m, sc)(k))
      case Some(Resolution.DerivedFold(_, form)) => derivedFoldCall(recvType, m, sc, form)(k)
      case Some(Resolution.CapMember(_, member)) if openRelease(member, m.receiver) =>
        releaseByCleanup(m, sc)(k)
      case Some(Resolution.CapMember(_, member)) if isImportedRelease(member, recvType) =>
        expr(m.receiver, sc)(rv => cleanupValue(rv, recvType, sc, m.span)(k(Atom.UnitC)))
      case Some(Resolution.CapMember(_, member)) if isTypeParam(recvType) =>
        tableMethod(m, member, sc)(k)
      case Some(Resolution.CapMember(_, member))
          if hasBody(recvType, member, fromPrelude = false) &&
            !(sc.fields.nonEmpty && symbols(member).name == "concat") =>
        bodyCall(m, member, sc)(k)
      case Some(Resolution.CapMember(cap, member)) =>
        /** The member by its own name, whatever name the call uses (a block renames it, Rule 6.2.f). */
        (symbols.preludeName(cap), symbols(member).name, args) match
          case (_, "at", List(i)) if arrayElement(recvType).isDefined && !inRange(m, sc) =>
            expr(m.receiver, sc)(r =>
              expr(i, sc)(iv => named(r)(rv => named(iv)(at => bodyInPlace(m, recvType, member, List(rv, at), sc)(k))))
            )
          case (c, name, _)
              if arrayElement(recvType).isDefined &&
                Arrays.positional(c) =>
            arrayMember(m, recvType, name, sc)(k)
              .getOrElse(noMember(m, s"$c.$name", recvType, sc, k))
          case ("Concat", "concat", List(arg)) if isByteBuffer(recvType) =>
            withArg(arg)((r, a) => bind(Rhs.Call("fx_str_concat", List(r, a), runtime = true), m, sc)(k))
          case ("Show", "show", Nil) if known =>
            val gen = if sc.fields.nonEmpty then derivedShowTo else derivedShow
            expr(m.receiver, sc)(r => showValue(recvType, r, gen)(k))
          case ("Clone", "clone", Nil) if known       => expr(m.receiver, sc)(k)
          case ("Ord", "compare", List(arg)) if known =>
            withArg(arg)((r, a) => compareValues(recvType, r, a)(k))
          case ("Eq", "eq", List(arg)) if dataOf(recvType).isDefined || isByteBuffer(recvType) =>
            expr(m.receiver, sc)(r =>
              expr(arg, sc)(a =>
                equality(
                  recvType,
                  r,
                  a
                ).fold(unsupported(m.span, s"`eq` on ${symbols.render(recvType)}", k))(bind(_, m, sc)(k))
              )
            )
          case ("Numeric", name, _) if Scalars.scalar(recvType).flatMap(Arith.unchecked(name, _, "")).isDefined =>
            val op = Scalars.scalar(recvType).flatMap(Arith.unchecked(name, _, position(m.span))).get
            expr(m.receiver, sc)(r => all(args, sc)(as => bind(Rhs.Prim(op, r :: as), m, sc)(k)))
          case ("Float", "isNaN", Nil) | ("Numeric", "negate", Nil) if Scalars.scalar(recvType).isDefined =>
            /** `isNaN` is `x != x` unordered (`fcmp une`, `spec/stdlib.md` Rule S4.9.f). */
            def unary(r: Atom) = symbols(member).name match
              case "isNaN" => Rhs.Prim(PrimOp.Ne, List(r, r))
              case _       => Rhs.Prim(checked(PrimOp.Neg, m, List(r), sc), List(r))
            expr(m.receiver, sc)(r => bind(unary(r), m, sc)(k))
          case (c @ ("Float" | "ToFloat" | "ToInteger"), name, Nil)
              if scalarUnary(c, name, recvType, m).isDefined =>
            val op = scalarUnary(c, name, recvType, m).get match
              case PrimOp.Checked(PrimOp.Truncate, _, _, _) if bounded(m) => belowSign(PrimOp.Truncate, m, sc)
              case PrimOp.Checked(op, _, _, _) if inRange(m, sc)          => op
              case PrimOp.ToFloat                                         => belowSign(PrimOp.ToFloat, m, sc)
              case op                                                     => op
            primCall(m, op, Nil, sc)(k)
          case (c, name, List(arg)) if Scalars.scalar(recvType).isDefined && Tables.scalarBinary.contains((c, name)) =>
            val op = Tables.scalarBinary((c, name))
            expr(m.receiver, sc)(r =>
              expr(arg, sc)(a => bind(Rhs.Prim(checked(op, m, List(r, a), sc), List(r, a)), m, sc)(k))
            )
          case _ if bitMethod(m, recvType, member, args, sc)(k).isDefined =>
            bitMethod(m, recvType, member, args, sc)(k).get
          case ("Folding", "fold", List(_, _)) if listLike =>
            generatedCall(recvType, m, sc, Some(typeOf(m, sc)))(foldLeft(_, _, _, m.span))(k)
          case (_, "fold", _) if inPrelude.value && foldsInPlace(recvType, args) =>
            mappedFold(cap, recvType, args.size).fold(noMember(m, "fold", recvType, sc, k))(foldInPlace(m, _, sc)(k))
          case (_, "fold", _) if mappedFold(cap, recvType, args.size).isDefined =>
            derivedFoldCall(recvType, m, sc, fixed.typer.Paras.Form.Fold, mappedFold(cap, recvType, args.size))(k)
          case ("Functor", "map", List(arg))
              if dataOf(recvType).isDefined && !hasBody(recvType, member, fromPrelude = true) =>
            val newElem = dataOf(typeOf(m, sc)).flatMap(_._2.lastOption).getOrElse(Type.UnitType)
            val noHoles = rowMayCapture(arg, sc)
            generatedCall(recvType, m, sc, Some(newElem))(derivedMap(_, _, _, m.span, noHoles))(k)
          case ("Sized", "size", Nil) if listLike =>
            generatedCall(recvType, m, sc)((d, a, _) => listSize(d, a, typeOf(m, sc), m.span))(k)
          case ("Sized", "size", Nil) if isBytesType(recvType) =>
            expr(m.receiver, sc)(r => bind(Rhs.Call("fx_array_len", List(r), runtime = true), m, sc)(k))
          case ("Folding", "find", List(_)) if listLike =>
            capOf(m) match
              case Some(opt) =>
                val dargs = dataOf(recvType).fold(Nil)(_._2)
                generatedCall(recvType, m, sc)((d, a, _) =>
                  find(Type.TypeRef(d, a), opt, fixed.typer.Members.replaced(typeOf(m, sc), dargs.zip(a).toMap), m.span)
                )(k)
              case None =>
                unsupported(m.span, s"`find` returning ${symbols.render(unit.typeOf(m).getOrElse(Type.NeverType))}", k)
          case (_, name, Nil) if productField(recvType, name).isDefined => fieldRead(recvType, m, sc)(k)
          case _ if hasBody(recvType, member, fromPrelude = true)       => bodyCall(m, member, sc)(k)
          case (c, name, _)                                             =>
            noMember(m, s"$c.$name", recvType, sc, k)
      case None | Some(
            _: Resolution.NestedFn | _: Resolution.Arith | Resolution.UnprovedUnfold | _: Resolution.Intrinsic
          ) =>
        unsupported(m.span, s"member `${m.method}`", k)

  private def primCall(m: Trees.MethodCall, op: PrimOp, extra: List[fixed.ast.Tree], sc: Scope)(k: K): Expr =
    all(m.receiver :: extra, sc)(as => bind(Rhs.Prim(op, as), m, sc)(k))

  /** Lower a built-in integer bit operation (`Bits`, `SignedBits`, `BitSize`, `BitComposition`, `BitRotation`),
    * matched by the prelude capability that declared `member` and a built-in integer receiver type.
    */
  private def bitMethod(
      m: Trees.MethodCall,
      recvType: Type,
      member: SymbolId,
      args: List[fixed.ast.Tree],
      sc: Scope
  )(k: K): Option[Expr] =
    Scalars.scalar(recvType).collect { case c: CType.Int => c }.flatMap { c =>
      val key = (symbols.preludeName(symbols(member).owner), symbols(member).name)
      (key, args) match
        case (("Bits", "not"), Nil)        => Some(primCall(m, PrimOp.BitNot, Nil, sc)(k))
        case (("BitSize", "bitSize"), Nil) =>
          Some(expr(m.receiver, sc)(_ => bind(Rhs.Move(Atom.IntC(c.bits, Instructions.u64)), m, sc)(k)))
        case (k0, Nil) if Tables.bitCount.contains(k0)   => Some(primCall(m, Tables.bitCount(k0), Nil, sc)(k))
        case (("BitComposition", "bitIndex"), List(arg)) =>
          Some(expr(m.receiver, sc)(r =>
            expr(arg, sc)(a => Tables.bitIndexExpr(r, a, c, fresh)(bind(_, m, sc)(k)))
          ))
        case (k0, List(arg)) =>
          Tables.bitBinary
            .get(k0)
            .orElse(Tables.bitDistance.get(k0).filter(_ => k0._1 != "SignedBits" || c.signed))
            .map(primCall(m, _, List(arg), sc)(k))
        case _ => None
    }

  /** `m`, an explicit `release` on `T is Resource of E` with an open `E` ([[openRelease]]), by the function's
    * `Cleanup of T` evidence at `T`'s type here: the baseline version's closure and a clone's are the same evidence,
    * built by the caller with its own handlers for the satisfaction's row.
    */
  private def releaseByCleanup(m: Trees.MethodCall, sc: Scope)(k: K): Expr =
    val t = typeOf(m.receiver, sc)
    cleanupKey(t).flatMap(sc.evidence.get) match
      case Some(ev) => expr(m.receiver, sc)(r => bind(Rhs.CallClosure(ev, List(r)), m, sc)(k))
      case None     => unsupported(m.span, s"`release` of ${symbols.render(t)} without its `Cleanup` evidence", k)

  /** `m`, resolved to capability member `member`, on a receiver whose type is a type parameter, through the
    * table of its bound set that holds the member: the hidden arguments of the member's own type
    * parameters, solved from the argument and result types, then the receiver and the arguments
    * (Rule CM4.3). A member type parameter the types do not solve is `B005`.
    */
  private def tableMethod(m: Trees.MethodCall, member: SymbolId, sc: Scope)(k: K): Expr =
    val (recvType, args) = (typeOf(m.receiver, sc), m.args.getOrElse(Nil))
    val d = symbols(member)
    val own = symbols.typeParamsOf(member)
    val solved = ownTypeArgs(member, args.map(typeOf(_, sc)), typeOf(m, sc))
    own.find(q => !TypeOps.rowVariable(symbols, q) && !solved.contains(q)) match
      case Some(q) => unsupported(m.span, s"`${m.method}` whose `${symbols(q).name}` the call does not determine", k)
      case None    =>
        hiddenArgs(memberTypes(member).zip(own.map(q => solved.getOrElse(q, Type.UnitType)))) match
          case Left(why)     => unsupported(m.span, why, k)
          case Right(hidden) =>
            /** A `release` entry takes the evidence of its row after them, as the body it adapts does, and another one the
              * evidence of the member's own type parameters.
              */
            val released = evidenceArgs(tableReleaseRow(member, recvType), sc, m.span)
            val cleaned = own.zip(memberTypes(member)).collect {
              case (q, p) if !TypeOps.rowVariable(symbols, q) && needsCleanup(p) => solved(q)
            }
            cleanupsOf(cleaned, sc, m.span)(evs =>
              expr(m.receiver, sc)(r =>
                all(args, sc)(as =>
                  tableCall(TableCall(recvType, d.owner, d.name, hidden ++ released ++ evs ++ (r :: as)), m, sc)(k)
                )
              )
            )

  /** `m`, a call of capability `member`, through its receiver type's `satisfies` body. */
  private def bodyCall(m: Trees.MethodCall, member: SymbolId, sc: Scope)(k: K): Expr =
    val recvType = typeOf(m.receiver, sc)
    val args = m.args.getOrElse(Nil)
    val argTypes = args.map(typeOf(_, sc))
    val own = ownTypes(member, argTypes, typeOf(m, sc))
    val reads = grants(member, recvType, m, sc)

    /** A `release` body's evidence ([[releaseRowOf]]), its `Cleanup of X` built here; nothing for another member. */
    val row = releaseRowOf(member, recvType)
    withCleanupEvidence(row, sc, m.span) { scc =>
      val evs = evidenceArgs(row, scc, m.span)
      directBody(recvType, member, argTypes, typeOf(m, sc), reads) match
        case Some((f, ws)) =>
          memberEvidence(f, own, sc, m.span)(cleaned =>
            expr(m.receiver, sc)(rv =>
              all(args, sc)(as => bind(Rhs.Call(f, ws ++ evs ++ cleaned ++ (rv :: as), runtime = false), m, sc)(k))
            )
          )
        case None =>
          generatedCall(
            recvType,
            m,
            sc,
            own.headOption,
            evidence = evs,
            param = memberTypes(member).headOption.getOrElse(Generated.R)
          )(dataBody(member, reads))(k)
    }

  /** `a` as a variable. */
  private def named(a: Atom)(k: Atom.Var => Expr): Expr = a match
    case v: Atom.Var => k(v)
    case _           =>
      val v = fresh("arg", a.tpe)
      Expr.Let(v, Rhs.Move(a), k(v))

  /** Whether a `fold` of a value of type `t` with `args` is a `match`: every function is written in the call, and no
    * variant of `t` holds a `t`.
    */
  private def foldsInPlace(t: Type, args: List[fixed.ast.Tree]): Boolean =
    args.collect { case l: Trees.LambdaExpr => l }.size == args.size && dataOf(t).exists((d, _) =>
      symbols.variantsOf(d).forall(v => symbols.fieldsOf(v.id).forall(f => !mentions(f.info, d)))
    )

  private def mentions(t: Type, data: SymbolId): Boolean =
    t.any { case TypeF.TypeRefF(`data`, _) | TypeF.SelfTypeF(_) => true }

  /** `fold` `m` as a `match`: variant `v` runs the body of argument `order(v)` with its parameters the fields. No
    * function is built, and an abort in a body is one of this function ([[Aborts]]).
    */
  private def foldInPlace(m: Trees.MethodCall, order: List[Int], sc: Scope)(k: K): Expr =
    val (data, dargs) = dataOf(typeOf(m.receiver, sc)).get
    val handlers = m.args.getOrElse(Nil).collect { case l: Trees.LambdaExpr => l }
    expr(m.receiver, sc)(r =>
      named(r) { v =>
        val cases = perVariant(data, dargs, v, m.span) { (tag, loaded) =>
          val l = handlers(order(tag))
          tail(l.body, l.params.map(_.name).zip(loaded.map(_._2)).foldLeft(sc)((s, p) => s.bind(p._1, p._2)))
        }
        bind(Rhs.Switch(v, cases), m, sc)(k)
      }
    )

  private def fieldRead(recvType: Type, m: Trees.MethodCall, sc: Scope)(k: K): Expr =
    expr(m.receiver, sc)(r => bind(Layout.read(r, productField(recvType, m.method).get), m, sc)(k))

  /** Where field `name` is of an auto-flat-struct or single-variant data value. */
  private def productField(t: Type, name: String): Option[Layout.Place] =
    t match
      case Type.CapRef(_, _, _) =>
        productFields(t).flatMap((_, fs) =>
          fs.map(_._1).zip(Layout.placed(fs.map((_, f) => ctype(represent(f), Span.NoSpan)), flat)).toMap.get(name)
        )
      case _ =>
        dataOf(t).flatMap { (data, args) =>
          symbols.variantsOf(data).toList match
            case List(v) =>
              val names = symbols.fieldsOf(v.id).map(_.name).toList
              val types = fieldTypes(data, args, v.id)
              val at = Layout.fieldsOf(ctype(t, Span.NoSpan), types.map(ctype(_, Span.NoSpan)), 0, flat)
              Option(names.indexOf(name)).filter(_ >= 0).map(at)
            case _ => None
        }

  /** A static member of a numeric type: `u64.max`, `i8.min` (`Limits`), the constant;
    * `u64.parse(text)`, `f64.parse(text)` (`Parseable`), the prelude's code.
    */
  private def primStatic(p: String, m: Trees.MemberCall, sc: Scope)(k: K): Expr =
    ownStaticCall(Type.PrimType(p), m, sc)(k).getOrElse(builtInStatic(p, m, sc)(k))

  /** `at`, a call of a static member of `t`, by the program's body of it, if it has one. */
  private def ownStaticCall(t: Type, at: Trees.MemberCall, sc: Scope)(k: K): Option[Expr] =
    val args = at.args.getOrElse(Nil)
    ownStatic(t, at.method).map { m =>
      val argTypes = args.map(typeOf(_, sc))
      directBody(t, m, argTypes, typeOf(at, sc), grants(m, t, at, sc)) match
        case Some((f, ws)) =>
          staticMember(f, ws, ownTypes(m, argTypes, typeOf(at, sc)), at, sc, Some(t -> m))(k)
        case _ => unsupported(at.span, s"`${symbols.render(t)}.${at.method}`", k)
    }

  /** Call `at` of version `f` of a static member, at witnesses `ws` and with the evidence it takes for `types`; `of` is
    * the type whose capability member it is, if it is one.
    */
  private def staticMember(
      f: String,
      ws: List[Atom],
      types: List[Type],
      at: Trees.MemberCall,
      sc: Scope,
      of: Option[(Type, SymbolId)] = None
  )(k: K): Expr =
    val args = at.args.getOrElse(Nil)
    def call(evs: List[Atom])(as: List[Atom]) = bind(Rhs.Call(f, ws ++ evs ++ as, runtime = false), at, sc)(k)
    memberEvidence(f, types, sc, at.span)(evs =>
      all(args, sc)(as =>
        of.fold(call(evs)(as))((t, m) => consTail(t, Some(m), args.map(typeOf(_, sc)), as, at.span)(call(evs)))
      )
    )

  /** `s`, a static member of capability `cap`, through the table of `t`'s bound set. */
  private def tableStatic(on: (Type, SymbolId), s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    val call = (as: List[Atom]) => TableCall(on._1, on._2, s.method, as)
    all(s.args.getOrElse(Nil), sc)(as => tableCall(call(as), s, sc)(k))

  /** `s`, a call of a static member of `t`, the type its qualifier names (`Self`, a type parameter, a data type): through
    * the table of a type parameter, by the variant a capability's constructor maps to on a data type (`Self.no` in a
    * default body), else by the program's body or, on a scalar, the compiler's.
    */
  private def staticOn(t: Type, s: Trees.StaticCall, sc: Scope)(k: K): Option[Expr] =
    t match
      case _ if isTypeParam(t) =>
        unit.resolutionOf(s).collect { case Resolution.CapMember(cap, _) => tableStatic(t -> cap, s, sc)(k) }
      case Type.PrimType(p) if Set("parse", "max", "min", "pi")(s.method) => Some(primStatic(p, s, sc)(k))
      case _                                                              =>
        val cap = unit.resolutionOf(s).collect { case Resolution.CapMember(cap, _) => cap }
        cap.flatMap(capVariant(_, s.method, t)) match
          case Some(tag) =>
            val (args, member) = (s.args.getOrElse(Nil), cap.flatMap(declared(_, s.method)).map(_.id))
            if !member.exists(sequencingCons) then Some(construct(tag, s, sc)(k))
            else
              Some(all(args, sc)(as =>
                consTail(t, member, args.map(typeOf(_, sc)), as, s.span)(own => bind(Rhs.Con(tag, own), s, sc)(k))
              ))
          case None => ownStaticCall(t, s, sc)(k)

  private def builtInStatic(p: String, m: Trees.MemberCall, sc: Scope)(k: K): Expr =
    (fixed.prover.VarType.named(p), m.method, m.args.getOrElse(Nil)) match
      case (Some(r), "max" | "min", Nil) =>
        val v = if m.method == "max" then r.hi else r.lo
        bind(Rhs.Move(Atom.IntC(v, ctype(typeOf(m, sc), m.span))), m, sc)(k)
      case (_, "pi", Nil) if p == "f32" || p == "f64" =>
        val c = ctype(Type.PrimType(p), m.span)
        bind(Rhs.Move(Atom.FloatC(Tables.pi, c)), m, sc)(k)
      case _ => unsupported(m.span, s"`$p.${m.method}`", k)

  /** Call the member `gen` generates for the receiver's data type ([[member]]), whose own type
    * argument is `r` if it has one, for its parameter `param`: its witnesses, the receiver, then the arguments, in the order
    * `order` gives (the argument handling each variant) if any.
    */
  private def derivedFoldCall(
      recvType: Type,
      m: Trees.MethodCall,
      sc: Scope,
      form: fixed.typer.Paras.Form,
      order: Option[List[Int]] = None
  )(k: K): Expr =
    val noHoles = m.args.getOrElse(Nil).exists(a => rowMayCapture(rowOf(a), sc))
    generatedCall(recvType, m, sc, Some(typeOf(m, sc)), order)(derivedFold(_, _, _, m.span, form, noHoles))(k)

  private def generatedCall(
      recvType: Type,
      m: Trees.MethodCall,
      sc: Scope,
      r: Option[Type] = None,
      order: Option[List[Int]] = None,
      evidence: List[Atom] = Nil,
      param: Type = Generated.R
  )(gen: (SymbolId, List[Type], Type) => String)(k: K): Expr =
    instanceOf(recvType) match
      case Some((data, dargs)) =>
        val (f, ws) = member(data, dargs, r, param = param)(gen(data, _, _))
        memberEvidence(f, r.toList, sc, m.span)(cleaned =>
          expr(m.receiver, sc)(rv =>
            all(m.args.getOrElse(Nil), sc) { as =>
              val inOrder = rv :: order.fold(as)(_.map(as(_)))
              bind(Rhs.Call(f, ws ++ evidence ++ cleaned ++ inOrder, runtime = false), m, sc)(k)
            }
          )
        )
      case None => unsupported(m.span, s"`${m.method}` on ${symbols.render(recvType)}", k)

  /** Data constructors, derived `unfold`, capability constructors resolved by the typer (through the
    * table of a type parameter when the value is one, Rule CM4.5), `std.io`'s `Console`, and a
    * qualified call of an instance member (`Stack.push(x, v)`), as the member call it stands for.
    */
  private[backend] def static(s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    unit.qualified(s).fold(memberCall(s, sc)(unqualified(s, _))(k))(method(_, sc)(k))

  /** [[static]], where `s` is not a qualified call of an instance member. */
  private def unqualified(s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    val args = s.args.getOrElse(Nil)
    lazy val result = typeOf(s, sc)
    val owner = globals.get(s.qualifier).map(id => Members.aliasOwner(symbols, id, s.method).getOrElse(id))
    val resolved = unit.typing.flatMap(_.constructors.find(_._1 eq s)).map((_, d, v) => (d, v))
    val decodeId = Atom.IntC(BigInt(symbols.prelude("Decode").toInt), CType.Int(64, signed = true))
    (owner.exists(symbols.stdIo("Console").contains), s.method, args) match
      case (true, "printLine", List(arg)) =>
        expr(arg, sc)(a => bind(Rhs.Call("fx_print_line", List(a), runtime = true), s, sc)(k))
      case (true, "writeByte", List(arg)) =>
        expr(arg, sc)(a => bind(Rhs.Call("fx_write_byte", List(a), runtime = true), s, sc)(k))
      case (true, "readLine", Nil) =>
        bind(Rhs.Call("fx_read_line", List(decodeId), runtime = true), s, sc)(k)
      case (true, "readBytes", Nil) =>
        bind(Rhs.Call("fx_read_bytes", Nil, runtime = true), s, sc)(k)
      case (true, "readAll", Nil) =>
        bind(Rhs.Call("fx_read_all", Nil, runtime = true), s, sc)(k)
      case (false, "readFile", List(path)) if owner.exists(symbols.stdIo("FileSystem").contains) =>
        expr(path, sc)(p => bind(Rhs.Call("fx_read_file", List(p), runtime = true), s, sc)(k))
      case (false, "writeFile", List(path, content)) if owner.exists(symbols.stdIo("FileSystem").contains) =>
        all(List(path, content), sc)(as => bind(Rhs.Call("fx_write_file", as, runtime = true), s, sc)(k))
      case (false, "fromUtf8", List(arg)) if owner.exists(symbols.prelude.get("String").contains) =>
        expr(arg, sc)(a =>
          sequenceAs(typeOf(arg, sc), a, bytesType, Type.PrimType("u8"), s.span)(b =>
            val made =
              if inRange(s, sc) then Rhs.Move(b) else Rhs.Call("fx_str_from_utf8", List(decodeId, b), runtime = true)
            bind(made, s, sc)(k)
          )
        )
      case _ =>
        owner.filter(symbols(_).kind == SymKind.Data).map(d => d -> s.method).orElse(resolved) match
          case Some((_, Unfolding.skip | Unfolding.done)) if args.exists(typeOf(_, sc) == Type.NeverType) =>
            expr(args.head, sc)(k)
          case Some((data, Unfolding.skip))                      => construct(skipTag(data), s, sc)(k)
          case Some((data, Unfolding.done))                      => construct(doneTag(data), s, sc)(k)
          case Some((data, m)) if Unfolding.layered(m).isDefined =>
            val how = Unfolding.layered(m).getOrElse(sys.error(s"no unfold `$m`"))
            val seed = args.lift(how.step - 1).fold(Type.UnitType)(typeOf(_, sc))
            val of = dataOf(result).fold(Nil)(_._2)
            val noHoles = args.lift(how.step).exists(rowMayCapture(_, sc))
            val (f, ws) = member(data, of, Some(seed))((dargs, sd) =>
              derivedUnfold(data, dargs, sd, how, s.span, noHoles)
            )
            val unproved = !how.bounded && unit.resolutionOf(s).contains(Resolution.UnprovedUnfold)
            if unproved then diverging += f
            staticMember(f, ws, of :+ seed, s, sc) { v =>
              if unproved then
                v match
                  case vr: Atom.Var => unprovedUnfolds += vr.name
                  case _            => ()
              k(v)
            }
          case Some((data, variant)) if hasVariant(data, variant) =>
            val tag = symbols.variantsOf(data).indexWhere(_.name == variant)
            construct(tag, s, sc)(k)
          case _ =>
            /** By the capability's name (`Optional.some(x)`), a constructor or the table of the expected type instead. */
            val byType = owner.forall(symbols(_).kind != SymKind.Cap)
            val written =
              unit.typing.flatMap(_.staticSelf(s)).filter(_ => byType).flatMap(t => staticOn(typeAt(t, sc), s, sc)(k))
            written.getOrElse(owner.map(symbols(_)) match
              case Some(cap) if cap.kind == SymKind.Cap && isTypeParam(result) =>
                tableStatic(result -> cap.id, s, sc)(k)
              case Some(cap) if cap.kind == SymKind.Cap && capVariant(cap.id, s.method, result).isDefined =>
                construct(capVariant(cap.id, s.method, result).getOrElse(0), s, sc)(k)
              case Some(cap) if cap.kind == SymKind.Cap && impossibleConstructor(cap.id, s.method, result).isDefined =>
                panic(impossibleConstructor(cap.id, s.method, result).getOrElse(""), s, sc)(k)
              case Some(cap) if represent.constructor(cap.id).exists(_.name == s.method) =>
                construct(0, s, sc)(k)
              case Some(effect) if effect.kind == SymKind.Effect => operation(s, effect.id, sc)(k)

              /** `Updating.tabulate(…)` at a bound whose representation is the built-in array, or `C.tabulate(…)` where
                * type parameter `C` is one: a generated loop.
                */
              case by
                  if by.forall(o => o.kind == SymKind.Cap || o.kind == SymKind.TypeParam) &&
                    arrayElement(result).isDefined && s.method == "tabulate" =>
                arrayTabulate(s, result, sc)(k)

              /** `Updating.tabulate(…)` at a bound whose representation is a data type: that type's body. */
              case Some(cap) if cap.kind == SymKind.Cap && instanceOf(result).isDefined && !byType =>
                staticOn(result, s, sc)(k).getOrElse(noStatic(s, k))

              /** `N.fromI64(n)`, `N is Numeric`: a new scalar (a `u64` is unsigned), a conversion, or its table. */
              case None if s.method == "fromI64" && unit.typeOf(s).exists(numericParam) =>
                expr(args.head, sc)(n =>
                  ctype(result, s.span) match
                    case CType.Int(64, true) => bind(Rhs.Move(n), s, sc)(k)
                    case _: CType.Int   => bind(Rhs.Prim(checked(PrimOp.Convert, s, List(n), sc), List(n)), s, sc)(k)
                    case _: CType.Float => bind(Rhs.Prim(PrimOp.Convert, List(n)), s, sc)(k)
                    case _ => tableCall(TableCall(result, symbols.prelude("FromInteger"), "fromI64", List(n)), s, sc)(k)
                )
              case _ => noStatic(s, k))

  /** A receiver whose bound no type stands for is lowered first: the function that gives it reports the value that does not
    * fit there ([[Places.fits]]), which says what to write.
    */
  private def noMember(m: Trees.MethodCall, member: String, recvType: Type, sc: Scope, k: K): Expr =
    def missing = unsupported(m.span, s"member $member on ${symbols.render(recvType)}", k)
    if recvType.unresolved then expr(m.receiver, sc)(_ => missing) else missing

  private def noStatic(s: Trees.StaticCall, k: K): Expr = unsupported(s.span, s"`${s.qualifier}.${s.method}`", k)

  /** Variant `tag` built from the arguments of `s`, filling in trailing field defaults where omitted (Rule 8.1.a). */
  private def construct(tag: Int, s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    /** In a step of an `unfold`, a field of the type itself has the seed of that part. */
    def part(field: Type, data: SymbolId) = field match
      case Type.TypeRef(`data`, _) => true
      case _                       => false
    val fields = s.args.toList.flatten
    val (defaults, defaultScope) = dataOf(typeOf(s, sc)) match
      case Some((data, of)) =>
        val expected = symbols.variantsOf(data).toList.lift(tag).map(v => symbols.fieldsOf(v.id).size).getOrElse(0)
        if fields.size >= expected then (Nil, sc)
        else
          val ds = unit.items.collectFirst { case d: Trees.DataDecl if d.name == symbols(data).name => d }
            .flatMap(_.variants.lift(tag))
            .map(_.fields.drop(fields.size).flatMap(_.default))
            .getOrElse(Nil)
          val params = symbols.typeParamsOf(data).zip(of).toMap
          (ds, sc.copy(sigma = sc.sigma ++ params))
      case None => (Nil, sc)
    for
      (data, of) <- dataOf(typeOf(s, sc)).toList
      params = symbols.ownArguments(data).zip(of).toMap
      variant <- symbols.variantsOf(data).toList.lift(tag).toList
      (arg, field) <- fields.zip(symbols.fieldsOf(variant.id)) if !part(field.info, data)
    do fits(typeOf(arg, sc), fixed.typer.Members.replaced(field.info, params), sc, arg.span)
    all(fields, sc)(as =>
      all(defaults, defaultScope)(ds =>
        val full = as ++ ds
        bind(if observed(typeOf(s, sc)) then Rhs.Move(full.head) else Rhs.Con(tag, full), s, sc)(k)
      )
    )

  private def hasVariant(data: SymbolId, name: String): Boolean = symbols.variantsOf(data).exists(_.name == name)

private[backend] object Methods:
  /** The runtime's `clone` of a cell: the cell itself, which a checked build tests is not a frame cell. */
  val cloneCell = "fx_clone"
