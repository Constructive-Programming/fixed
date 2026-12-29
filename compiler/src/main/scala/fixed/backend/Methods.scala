package fixed.backend

import fixed.ast.Trees
import fixed.core.*
import fixed.typer.{Members, Resolution, Unfolding}
import fixed.util.Span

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
      case Some(Resolution.DerivedFold(_, para)) => derivedFoldCall(recvType, m, sc, para)(k)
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
                (Arrays.positional(c) || (name == "length" && !isBytesType(recvType))) =>
            arrayMember(m, recvType, name, sc)(k)
              .getOrElse(noMember(m, s"$c.$name", recvType, k))
          case ("Text", trim @ ("trim" | "trimAscii"), Nil) =>
            val f = if trim == "trim" then "fx_str_trim" else "fx_str_trim_ascii"
            expr(m.receiver, sc)(r => bind(Rhs.Call(f, List(r), runtime = true), m, sc)(k))
          case ("Concat", "concat", List(arg)) =>
            expr(m.receiver, sc)(r =>
              expr(arg, sc)(a => bind(Rhs.Call("fx_str_concat", List(r, a), runtime = true), m, sc)(k))
            )
          case ("Decimal", name, _) if dataOf(recvType).exists((d, _) => isDecimal(d)) => decimalMember(m, name, sc)(k)
          case ("Show", "show", Nil) if known         => expr(m.receiver, sc)(r => showValue(recvType, r)(k))
          case ("Clone", "clone", Nil) if known       => expr(m.receiver, sc)(k)
          case ("Ord", "compare", List(arg)) if known =>
            expr(m.receiver, sc)(r => expr(arg, sc)(a => compareValues(recvType, r, a)(k)))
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
            mappedFold(cap, recvType, args.size).fold(noMember(m, "fold", recvType, k))(foldInPlace(m, _, sc)(k))
          case (_, "fold", _) if mappedFold(cap, recvType, args.size).isDefined =>
            derivedFoldCall(recvType, m, sc, para = false, mappedFold(cap, recvType, args.size))(k)
          case ("Functor", "map", List(arg)) if dataOf(recvType).isDefined =>
            val newElem = dataOf(typeOf(m, sc)).flatMap(_._2.lastOption).getOrElse(Type.UnitType)
            val noHoles = rowMayCapture(arg, sc)
            generatedCall(recvType, m, sc, Some(newElem))(derivedMap(_, _, _, m.span, noHoles))(k)
          case ("Sequencing", "length", Nil) if listLike =>
            generatedCall(recvType, m, sc)((d, a, _) => length(d, a, typeOf(m, sc), m.span))(k)
          case ("Sequencing", op @ ("length" | "tail"), Nil) if isBytesType(recvType) =>
            val rtFn = if op == "length" then "fx_bytes_len" else "fx_bytes_tail"
            expr(m.receiver, sc)(r => bind(Rhs.Call(rtFn, List(r), runtime = true), m, sc)(k))
          case ("Sequencing", "head", Nil) if isBytesType(recvType) =>
            val result = typeOf(m, sc)
            val optCap = capOf(m).orElse(symbols.prelude.get("Optional"))
            (dataOf(result), optCap) match
              case (Some(_), Some(cap)) =>
                val rt = ctype(result, m.span)
                expr(m.receiver, sc)(r =>
                  bytesHead(
                    r,
                    rt,
                    capVariant(cap, "some", result).getOrElse(0),
                    capVariant(cap, "none", result).getOrElse(1),
                    bind(_, m, sc)(k)
                  )
                )
              case _ => unsupported(m.span, "`head` on Bytes with this result", k)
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
            noMember(m, s"$c.$name", recvType, k)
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
            /** A `release` entry takes the evidence of its row after them, as the body it adapts does. */
            val evs = evidenceArgs(tableReleaseRow(member, recvType), sc, m.span)
            expr(m.receiver, sc)(r =>
              all(args, sc)(as => tableCall(TableCall(recvType, d.owner, d.name, hidden ++ evs ++ (r :: as)), m, sc)(k))
            )

  /** `m`, a call of capability `member`, through its receiver type's `satisfies` body. */
  private def bodyCall(m: Trees.MethodCall, member: SymbolId, sc: Scope)(k: K): Expr =
    val recvType = typeOf(m.receiver, sc)
    val args = m.args.getOrElse(Nil)
    val argTypes = args.map(typeOf(_, sc))

    /** A `release` body's evidence ([[releaseRowOf]]), its `Cleanup of X` built here; nothing for another member. */
    val row = releaseRowOf(member, recvType)
    withCleanupEvidence(row, sc, m.span) { scc =>
      val evs = evidenceArgs(row, scc, m.span)
      directBody(recvType, member, argTypes, typeOf(m, sc)) match
        case Some((f, ws)) =>
          expr(m.receiver, sc)(rv =>
            all(args, sc)(as => bind(Rhs.Call(f, ws ++ evs ++ (rv :: as), runtime = false), m, sc)(k))
          )
        case None =>
          generatedCall(
            recvType,
            m,
            sc,
            ownTypeArg(member, argTypes, typeOf(m, sc)),
            evidence = evs
          )(dataBody(member, proved = isRaster(recvType) && inRange(m, sc)))(k)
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
    * `u64.parse(text)`, `f64.parse(text)` (`Parseable`), the runtime parses.
    */
  private def primStatic(p: String, m: Trees.MemberCall, sc: Scope)(k: K): Expr =
    ownStaticCall(Type.PrimType(p), m, sc)(k).getOrElse(builtInStatic(p, m, sc)(k))

  /** `at`, a call of a static member of `t`, by the program's body of it, if it has one. */
  private def ownStaticCall(t: Type, at: Trees.MemberCall, sc: Scope)(k: K): Option[Expr] =
    val args = at.args.getOrElse(Nil)
    ownStatic(t, at.method).map { m =>
      directBody(t, m, args.map(typeOf(_, sc)), typeOf(at, sc)) match
        case Some((f, ws)) =>
          all(args, sc)(as => bind(Rhs.Call(f, ws ++ as, runtime = false), at, sc)(k))
        case _ => unsupported(at.span, s"`${symbols.render(t)}.${at.method}`", k)
    }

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
            val args = s.args.getOrElse(Nil)
            val sequencingCons = s.method == "cons" && cap.exists(c => symbols.preludeName(c) == "Sequencing")
            Some((sequencingCons, args) match
              case (true, List(h, tail)) =>
                val tailType = typeOf(tail, sc)
                if tailType == t || sameCapabilityType(tailType, t) then construct(tag, s, sc)(k)
                else
                  expr(h, sc)(hv =>
                    expr(tail, sc)(tv =>
                      sequenceConvertTo(tailType, tv, t, s.span)(cv =>
                        bind(Rhs.Con(tag, List(hv, cv)), s, sc)(k)
                      )
                    )
                  )
              case _ => construct(tag, s, sc)(k))
          case None => ownStaticCall(t, s, sc)(k)

  private def builtInStatic(p: String, m: Trees.MemberCall, sc: Scope)(k: K): Expr =
    (fixed.prover.VarType.named(p), m.method, m.args.getOrElse(Nil)) match
      case (Some(r), "max" | "min", Nil) =>
        val v = if m.method == "max" then r.hi else r.lo
        bind(Rhs.Move(Atom.IntC(v, ctype(typeOf(m, sc), m.span))), m, sc)(k)
      case (_, "parse", List(_))                      => parse(ctype(Type.PrimType(p), m.span), m, sc)(k)
      case (_, "pi", Nil) if p == "f32" || p == "f64" =>
        val c = ctype(Type.PrimType(p), m.span)
        bind(Rhs.Move(Atom.FloatC(Tables.pi, c)), m, sc)(k)
      case _ => unsupported(m.span, s"`$p.${m.method}`", k)

  /** The result of `parse`, built with the constructors that `ok` and `err` of its capability (a
    * `Result`) map to on the representing data type, from the runtime's bits and its success flag;
    * the error is the `ParseError` the runtime reports ([[parseError]]).
    */
  private def parse(number: CType, m: Trees.MemberCall, sc: Scope)(k: K): Expr =
    val result = typeOf(m, sc)
    (dataOf(result), capOf(m), number) match
      case (Some(_), Some(cap), CType.Int(_, _) | CType.Float(_)) =>
        val tagOf = (ctor: String) => capVariant(cap, ctor, result).getOrElse(0)
        all(m.args.getOrElse(Nil), sc) { as =>
          val (v, ok) = (fresh("n", number), fresh("ok", CType.Bool))
          val (yes, no) = (fresh("yes", ctype(result, m.span)), fresh("no", ctype(result, m.span)))
          parsed(number, as, v)(
            Expr.Let(
              ok,
              Rhs.Call("fx_parse_ok", Nil, runtime = true),
              bind(
                Rhs.If(
                  ok,
                  Expr.Let(yes, Rhs.Con(tagOf("ok"), List(v)), Expr.Ret(yes)),
                  parseError(e => Expr.Let(no, Rhs.Con(tagOf("err"), List(e)), Expr.Ret(no)))
                ),
                m,
                sc
              )(k)
            )
          )
        }
      case _ => unsupported(m.span, s"`${m.method}` with this result", k)

  /** `k` given the prelude's `ParseError` that the runtime reports for the failed parse (Rule S4.9.e). */
  protected def parseError(k: K): Expr =
    val data = symbols.prelude("ParseError")
    val t = ctype(Type.TypeRef(data, Nil), Span.NoSpan)
    val tag = (v: String) => symbols.variantsOf(data).indexWhere(_.name == v)
    val (range, e) = (fresh("range", CType.Bool), fresh("perr", t))
    val variant = (v: String) => { val x = fresh("perr", t); Expr.Let(x, Rhs.Con(tag(v), Nil), Expr.Ret(x)) }
    Expr.Let(
      range,
      Rhs.Call("fx_parse_out_of_range", Nil, runtime = true),
      Expr.Let(e, Rhs.If(range, variant("OutOfRange"), variant("Invalid")), k(e))
    )

  /** `v`, the number the runtime reads from the text `as`, then `rest`: a float straight from
    * `fx_parse_f32` or `fx_parse_f64`, an integer from `fx_parse_int` as 64 bits, converted.
    */
  private def parsed(number: CType, as: List[Atom], v: Atom.Var)(rest: Expr): Expr =
    number match
      case CType.Int(bits, signed) =>
        val int32 = (n: Int) => Atom.IntC(BigInt(n), CType.Int(32, signed = true))
        val raw = fresh("raw", CType.Int(64, signed = true))
        val flags = List(int32(bits), int32(if signed then 1 else 0))
        Expr.Let(
          raw,
          Rhs.Call("fx_parse_int", as ++ flags, runtime = true),
          Expr.Let(v, Rhs.Prim(PrimOp.Convert, List(raw)), rest)
        )
      case _ =>
        val f = if number == CType.Float(32) then "fx_parse_f32" else "fx_parse_f64"
        Expr.Let(v, Rhs.Call(f, as, runtime = true), rest)

  /** Call the member `gen` generates for the receiver's data type ([[member]]), whose own type
    * argument is `r` if it has one: its witnesses, the receiver, then the arguments, in the order
    * `order` gives (the argument handling each variant) if any.
    */
  private def derivedFoldCall(
      recvType: Type,
      m: Trees.MethodCall,
      sc: Scope,
      para: Boolean,
      order: Option[List[Int]] = None
  )(k: K): Expr =
    val noHoles = m.args.getOrElse(Nil).exists(a => rowMayCapture(rowOf(a), sc))
    generatedCall(recvType, m, sc, Some(typeOf(m, sc)), order)(derivedFold(_, _, _, m.span, para, noHoles))(k)

  private def generatedCall(
      recvType: Type,
      m: Trees.MethodCall,
      sc: Scope,
      r: Option[Type] = None,
      order: Option[List[Int]] = None,
      evidence: List[Atom] = Nil
  )(gen: (SymbolId, List[Type], Type) => String)(k: K): Expr =
    dataOf(recvType) match
      case Some((data, dargs)) =>
        val (f, ws) = member(data, dargs, r)(gen(data, _, _))
        expr(m.receiver, sc)(rv =>
          all(m.args.getOrElse(Nil), sc)(as =>
            bind(Rhs.Call(f, ws ++ evidence ++ (rv :: order.fold(as)(_.map(as(_)))), runtime = false), m, sc)(k)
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
    def sequencingMember(member: String): Boolean =
      s.method == member && unit.resolutionOf(s).exists {
        case Resolution.CapMember(cap, m) => symbols.preludeName(cap) == "Sequencing" && symbols(m).name == member
        case _                            => false
      }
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
      case (false, "fromUtf8", List(arg)) if owner.exists(symbols.prelude.get("String").contains) =>
        expr(arg, sc)(a =>
          inBuffer(a, typeOf(arg, sc), s.span)(b =>
            bind(Rhs.Call("fx_str_from_utf8", List(decodeId, b), runtime = true), s, sc)(k)
          )
        )
      case (false, "empty", Nil)
          if isBytesType(result) && sequencingMember("empty") =>
        bind(Rhs.Call("fx_bytes_empty", Nil, runtime = true), s, sc)(k)
      case (false, "cons", List(h, t))
          if isBytesType(result) && sequencingMember("cons") =>
        val tailType = typeOf(t, sc)
        expr(h, sc)(hv => expr(t, sc)(tv => bytesCons(hv, tv, tailType, s.span)(k)))
      case _ =>
        owner.filter(symbols(_).kind == SymKind.Data).map(d => d -> s.method).orElse(resolved) match
          case Some((_, Unfolding.skip | Unfolding.done)) if args.exists(typeOf(_, sc) == Type.NeverType) =>
            expr(args.head, sc)(k)
          case Some((data, Unfolding.skip))                      => construct(skipTag(data), s, sc)(k)
          case Some((data, Unfolding.done))                      => construct(doneTag(data), s, sc)(k)
          case Some((data, m)) if Unfolding.layered(m).isDefined =>
            val how = Unfolding.layered(m).getOrElse(sys.error(s"no unfold `$m`"))
            val seed = args.lift(how.step - 1).fold(Type.UnitType)(typeOf(_, sc))
            all(args, sc) { as =>
              val noHoles = args.lift(how.step).exists(rowMayCapture(_, sc))
              val (f, ws) = member(data, dataOf(typeOf(s, sc)).fold(Nil)(_._2), Some(seed))((dargs, sd) =>
                derivedUnfold(data, dargs, sd, how, s.span, noHoles)
              )
              val unproved = !how.bounded && unit.resolutionOf(s).contains(Resolution.UnprovedUnfold)
              if unproved then diverging += f
              bind(Rhs.Call(f, ws ++ as, runtime = false), s, sc) { v =>
                if unproved then
                  v match
                    case vr: Atom.Var => unprovedUnfolds += vr.name
                    case _            => ()
                k(v)
              }
            }
          case Some((data, variant)) if hasVariant(data, variant) =>
            val tag = symbols.variantsOf(data).indexWhere(_.name == variant)
            construct(tag, s, sc)(k)
          case _ =>
            /** By the capability's name (`Optional.some(x)`), a constructor or the table of the expected type instead. */
            val byType = owner.forall(symbols(_).kind != SymKind.Cap)
            val written =
              unit.typing.flatMap(_.staticSelf(s)).filter(_ => byType).flatMap(t => staticOn(typeAt(t, sc), s, sc)(k))
            written.orElse(decimalStatic(s, sc)(k)).getOrElse(owner.map(symbols(_)) match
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
              case Some(cap) if cap.kind == SymKind.Cap && dataOf(result).isDefined && !byType =>
                staticOn(result, s, sc)(k).getOrElse(noStatic(s, k))

              /** `N.fromI64(n)`, `N is Numeric`: a new scalar (a `u64` is unsigned), a conversion, or its table. */
              case None if s.method == "fromI64" && unit.typeOf(s).exists(numericParam) =>
                expr(args.head, sc)(n =>
                  ctype(result, s.span) match
                    case CType.Int(64, true) => bind(Rhs.Move(n), s, sc)(k)
                    case _: CType.Int   => bind(Rhs.Prim(checked(PrimOp.Convert, s, List(n), sc), List(n)), s, sc)(k)
                    case _: CType.Float => bind(Rhs.Prim(PrimOp.Convert, List(n)), s, sc)(k)
                    case _ => tableCall(TableCall(result, symbols.prelude("Numeric"), "fromI64", List(n)), s, sc)(k)
                )
              case _ => noStatic(s, k))

  private def noMember(m: Trees.MethodCall, member: String, recvType: Type, k: K): Expr =
    unsupported(m.span, s"member $member on ${symbols.render(recvType)}", k)

  private def noStatic(s: Trees.StaticCall, k: K): Expr = unsupported(s.span, s"`${s.qualifier}.${s.method}`", k)

  /** Variant `tag` built from the arguments of `s`. */
  private def construct(tag: Int, s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    all(s.args.getOrElse(Nil), sc)(as => bind(Rhs.Con(tag, as), s, sc)(k))

  private def hasVariant(data: SymbolId, name: String): Boolean = symbols.variantsOf(data).exists(_.name == name)

  /** Lower `Bytes.head()` into `if fx_bytes_is_empty(r) then noneTag else someTag(fx_bytes_head(r))`. */
  protected def bytesHead(r: Atom, rt: CType, someTag: Int, noneTag: Int, wrap: Rhs => Expr): Expr =
    val (empty, b, yes, no) =
      (fresh("empty", CType.Bool), fresh("byte", CType.Int(8, signed = false)), fresh("some", rt), fresh("none", rt))
    Expr.Let(
      empty,
      Rhs.Call("fx_bytes_is_empty", List(r), runtime = true),
      wrap(
        Rhs.If(
          empty,
          Expr.Let(no, Rhs.Con(noneTag, Nil), Expr.Ret(no)),
          Expr.Let(
            b,
            Rhs.Call("fx_bytes_head", List(r), runtime = true),
            Expr.Let(yes, Rhs.Con(someTag, List(b)), Expr.Ret(yes))
          )
        )
      )
    )

private[backend] object Methods:
  /** The runtime's `clone` of a cell: the cell itself, which a checked build tests is not a frame cell. */
  val cloneCell = "fx_clone"
