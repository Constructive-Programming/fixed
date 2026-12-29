package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, SymKind, SymbolId, Type, render}
import fixed.typer.{Members, ReadEntry, Resources, Satisfaction}

/** Calls to top-level functions and through capability tables ([[Lower]]): the callee a call resolves to, an instance
  * or a clone built at its types, or the baseline version (Rule CM3.1, [[baselineOf]]) with its witnesses and tables;
  * a function used as a value; and the frame that tells polymorphic recursion apart.
  */
private[backend] trait Callees:
  this: Lower =>

  /** A `Sequencing.cons` call's tail, when its table is at a type parameter and the tail's static
    * type is a different `Sequencing` type: convert the tail to the receiver's own type first, so
    * every satisfaction's `cons` receives a tail in its own representation (for `Bytes`, a flat
    * buffer, never a list or other sequence read as one). Returns the tail, its type, and the
    * capability whose table holds the receiver's `Sequencing` members.
    */
  private def convertConsTail(
      call: TableCall,
      tree: Tree,
      sc: Scope,
      args: List[Atom]
  ): Option[(Atom, Type, SymbolId)] =
    val TableCall(on, cap, member, _) = call
    val declaredOwnedBySequencing =
      declared(cap, member).exists(d => symbols.preludeName(d.owner) == "Sequencing")
    val argTypes = tree match
      case s: Trees.StaticCall => s.args.getOrElse(Nil).map(typeOf(_, sc))
      case m: Trees.MethodCall => m.args.getOrElse(Nil).map(typeOf(_, sc))
      case _                   => Nil
    val tailType = argTypes.lift(1)
    val holder = boundCaps(on).find(c =>
      Tables.reached(symbols, c).contains(symbols.prelude("Sequencing")) && declares(c, cap, member)
    )
    Option.when(
      member == "cons" && args.size == 2 && declaredOwnedBySequencing &&
        tailType.exists(t => !sameCapabilityType(t, on)) && holder.isDefined
    )((args(1), tailType.get, holder.get))

  /** Two types with the same runtime representation for a capability value: a type parameter at
    * arguments is still that parameter (`T of u8` and `T` are one slot).
    */
  private[backend] def sameCapabilityType(a: Type, b: Type): Boolean =
    (a, b) match
      case (Type.TypeRef(x, _), Type.TypeRef(y, _))
          if symbols(x).kind == SymKind.TypeParam || symbols(y).kind == SymKind.TypeParam => x == y
      case _ => a == b

  /** `call` through its table; the result is bound as the value of `tree`. A table that holds another
    * member under this name (Optional's `fold` shadows Folding's) does not serve the call ([[declares]]).
    * A member whose entries take a position ([[positioned]]) is passed `tree`'s, last (Rule CM4.6).
    */
  private[backend] def tableCall(call: TableCall, tree: Tree, sc: Scope)(k: K): Expr =
    val TableCall(on, cap, member, args) = call
    val found =
      if isTypeParam(on) then
        boundCaps(on).find(c => Tables.reached(symbols, c).contains(cap) && declares(c, cap, member))
          .map(c => (tableOf(on, c), Tables.members(symbols, c).indexOf(member)))
      else None
    found match
      case Some((table, i)) if i >= 0 =>
        calledEntries(on) += member
        val capturing = declared(cap, member).exists(d =>
          d.info match
            case Type.ArrowType(_, _, fx) => rowMayCapture(fx, sc)
            case _                        => true
        )
        if capturing then markYieldTable(table)
        val at = Option.when(positioned(cap, member))(Atom.StrC(position(tree.span)))
        val converted = convertConsTail(call, tree, sc, args)
        converted.fold(bind(Rhs.CallTable(table, i, args ++ at), tree, sc)(k)) { (tail, srcType, held) =>
          val target = sequencingAccessAt(on, held, table, tree.span)
          sequenceConvert(srcType, tail, on, target, tree.span) { t =>
            bind(Rhs.CallTable(table, i, args.updated(1, t) ++ at), tree, sc)(k)
          }
        }
      case _ =>
        written(on, cap, member) match
          case Some((f, ws)) => bind(Rhs.Call(f, ws ++ args, runtime = false), tree, sc)(k)
          case None          =>
            val what = s"`${symbols(cap).name}.$member` on a value of type ${symbols.render(on)}"
            unsupported(tree.span, s"$what without a bound whose table holds it", k)

  /** The body of `cap`'s `member` that data type `on`'s `satisfies` block writes, with its hidden arguments: `a + b` on
    * a program's type that satisfies `Numeric` runs its `add` (`spec/stdlib.md` §4.9).
    */
  private def written(on: Type, cap: SymbolId, member: String): Option[(String, List[Atom])] =
    for
      m <- symbols.membersOf(cap).find(_.name == member)
      (data, dargs) <- dataOf(on)
      f <- satisfactionBody(Type.TypeRef(data, Nil), m.id, dargs, Nil)
    yield f -> bodyHidden(dargs)

  /** Resolve `name` for the given parameters and result, reporting `why` at `out`'s span, or hand
    * the callee and hidden arguments to `f`.
    */
  private def withCallee(
      name: String,
      ref: Tree,
      argTypes: List[Type],
      resultType: Type,
      out: Tree,
      sc: Scope,
      atCall: Boolean
  )(k: K)(f: (String, List[Atom]) => Expr): Expr =
    val reads = if atCall then grants(name, out, sc) else Nil
    resolveCallee(name, ref, argTypes, resultType, sc, atCall, reads) match
      case Left(why)           => unsupported(out.span, why, k)
      case Right((callee, ws)) => f(callee, ws)

  /** A call of function `ref` at its type, or of the baseline under polymorphic recursion ([[recursionFrame]]). */
  private[backend] def call(name: String, t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val (ref, args) = callParts(t)
    withCallee(name, ref, args.map(typeOf(_, sc)), typeOf(t, sc), t, sc, atCall = true)(k) { (callee, ws) =>
      callEvidenceWith(ref, args, t, sc, genericCallee(callee, ref, sc), callee = decls.get(name).map(_._1))(k)(as =>
        Rhs.Call(callee, ws ++ as, runtime = false)
      )
    }

  /** Callee `callee` of a call through `ref`, if it is a baseline version: it takes the evidence of its own row. */
  private def genericCallee(callee: String, ref: Tree, sc: Scope): Option[GenericCallee] =
    decls.get(callee).map(_._1).filter(_ => baselines(callee) || building.contains(callee)).map { id =>
      val row = inferredRow(effectRow(symbols(id).info), id)
      GenericCallee(row, Scope(Map.empty, Map.empty, Map.empty), solvedAt(id, ref, sc))
    }

  /** A top-level function `name` used as a value at `t`'s arrow type: a closure wrapper over its
    * callee, with its hidden witnesses and tables captured if the instantiation needs any.
    */
  private[backend] def namedValue(name: String, t: Tree, sc: Scope)(k: K): Expr =
    typeOf(t, sc) match
      case Type.ArrowType(lhs, retType, fx) =>
        val argTypes = Members.params(lhs)
        val code = s"fnvalue.${ids.next()}"
        withCallee(name, t, argTypes, retType, t, sc, atCall = false)(k) { (callee, ws) =>
          val entry = Entry(expanded(rowOf(t), sc), sc)
          val innerSc = entry.scope(sc)
          val params = argTypes.map(at => typed(fresh("arg", ctype(at, t.span)), at, t.span))
          val rt = ctype(retType, t.span)
          val r = typed(fresh("r", rt), retType, t.span)

          /** The callee takes evidence for its own row at this instantiation, with the inferred `Cleanup of X`
            * ([[inferredRow]]) the value's arrow type may not carry: missing cleanup evidence is synthesized.
            */
          val calleeRow = decls.get(name).map(_._1).fold(fx) { id =>
            val sigma = solvedAt(id, t, sc)
            inferredRow(effectRow(symbols(id).info), id).map(TypeOps.subst(_, sigma))
          }
          val generic = genericCallee(callee, t, sc)
          val body = withCleanupEvidence(calleeRow, innerSc, t.span) { csc =>
            val evs = generic.fold(evidenceArgs(calleeRow, csc, t.span))(genericEvidenceArgs(_, csc, t.span))
            underHandlers(calleeRow, csc, t.span, value = false)(k1 =>
              Expr.Let(r, Rhs.Call(callee, ws ++ evs ++ params, runtime = false), k1(r))
            )(Expr.Ret(_))
          }
          val disp = decls.get(name).map(_._1).map { id =>
            val at = unit.items.collectFirst { case f: Trees.FnDecl if f.name == symbols(id).name => f.span }
            val loc = at.fold("")(s => " @ " + diagLocation(s))
            symbols(id).name + loc
          }.getOrElse(name)
          closure(
            entry.hidden ++ params,
            entry.read(body),
            rt,
            fx.effects.forall(emptyRowVariable),
            codeName = Some(code),
            diag = Some(disp)
          )(k)
        }
      case _ => unsupported(t.span, s"`$name` as a value", k)

  /** The callee for `name` at the types `argTypes` give its parameters and `resultType` its result,
    * its hidden arguments, after building the instance or clone if needed, in its version for the `reads` the call
    * proves in range ([[ReadVersions]]).
    */
  private def resolveCallee(
      name: String,
      ref: Tree,
      argTypes: List[Type],
      resultType: Type,
      sc: Scope,
      atCall: Boolean,
      reads: List[(ReadEntry, Int)]
  ): Either[String, (String, List[Atom])] =
    val id = decls(name)._1
    val params = symbols.typeParamsOf(id)
    val sigma = solvedAt(id, ref, sc)
    val (declared, ret) = TypeOps.signature(symbols(id).info)
    val bounds = declared.zip(argTypes).collect {
      case (d, actual: Type.CapRef) if TypeOps.anonymous(d)                => d -> actual
      case (d, actual) if TypeOps.anonymous(d) && dataOf(actual).isDefined => d -> actual
    }.toMap
    val typeArgs = params.map(sigma) ++ declared.flatMap(bounds.get)
    if building.contains(name) then recursed += name
    val version = baselineOf(name, params, declared, ret).map(_.flatMap { typeParams =>
      /** A declared type parameter is keyed by itself; an implicit one by the bound it stands for. */
      val actuals = typeParams.map { (key, p) =>
        if key == p then p -> List(TypeOps.subst(p, sigma))
        else
          val at = declared.zip(argTypes).collect { case (`key`, a) => a } ++ Option.when(key == ret)(resultType)
          p -> at.distinct
      }
      actuals.collectFirst { case (p, as) if as.size > 1 => p } match
        case Some(p) => Left(s"positions bounded by `${symbols.render(implicitBounds(p))}` at different types")
        case None    =>
          val pairs = actuals.map((p, as) => p -> as.head)
          checkEntries(pairs).flatMap(_ => hiddenArgs(pairs)).map(ws => (typeParams.map(_._1).zip(pairs.map(_._2)), ws))
    })
    val (inner, deeper) = recursionFrame(params, symbols(id).info, unit.typeOf(ref))
    val callText = if atCall then s"a call of `$name`" else s"`$name` as a value"
    val imported = symbols.ownerPackage(id).isDefined
    version match
      case Some(Left(why)) if imported => Left(s"$callText, whose package cannot be given what it needs ($why)")
      case Some(Left(why)) if typeArgs.exists(typeParamsIn(_).nonEmpty) =>
        Left(s"$callText at a type parameter, which has no baseline version ($why)")
      case Some(Left(why)) if deeper =>
        Left(s"polymorphic recursion of `$name`, which has no baseline version ($why)")
      case _ =>
        /** The callee, its hidden arguments, the bounds to build it at if it is an instance, and its key if a clone. */
        val (built, ws, at, cloneKey) = version match
          case Some(Right((keyed, ws))) =>
            (if deeper || imported then None else specialised(name, keyed.map(_._2), abortiveAtTypeParam(id))) match
              case Some(key) =>
                /** The clone: this function lowered again at the key's types (Rule CM5.1). */
                (s"$name[$key]", Nil, Some(bounds ++ keyed.filter((d, _) => TypeOps.anonymous(d))), Some(key))
              case None => (name, ws, None, None)
          case other =>
            val anonymousArgs = declared.zip(argTypes).collect { case (d, a) if TypeOps.anonymous(d) => a }
            val shown = if typeArgs.isEmpty && other.isDefined then anonymousArgs else typeArgs
            val inst = if shown.isEmpty then name else shown.map(symbols.render(_)).mkString(s"$name[", ",", "]")
            other.foreach(_.left.foreach(instances(inst) = _))
            (inst, Nil, Some(bounds), None)
        val (callee, entries) = versionFor(built, if at.isDefined then reads else Nil)
        cloneKey.foreach(key => typeClones(callee) = (name, key))
        at.foreach(b =>
          frame.withValue(inner)(
            instance(callee)(function(decls(name), Scope(Map.empty, sigma, b), callee, Nil, entries))
          )
        )
        Right((callee, ws))

  /** Each type parameter of function `id` at the type its reference `ref` has here; `()` where that does not fix it. */
  private[backend] def solvedAt(id: SymbolId, ref: Tree, sc: Scope): Map[SymbolId, Type] =
    val params = symbols.typeParamsOf(id)
    val solved =
      TypeOps.solve(params.toSet, symbols(id).info, typeOf(ref, sc), Map.empty, Members.boundsOf(symbols, _), boundArgs)
    params.map(p => p -> solved.get(p).fold(Type.UnitType)(performed(p, _))).toMap

  /** `t`, which type parameter `p` stands for; if `p` is a row, without the variables that the typer leaves for effects
    * still to come: a call that hands on its own `E` has `E` and such a variable, and that is `E`.
    */
  private def performed(p: SymbolId, t: Type): Type =
    def effects(t: Type): List[Type] =
      t match
        case Type.TupleType(es)          => es.flatMap(effects)
        case Type.UnitType               => Nil
        case Type.TypeVar(id) if id >= 0 =>
          zonked(t) match
            case _: Type.TypeVar => Nil
            case solved          => effects(solved)
        case e => List(e)
    if !TypeOps.rowVariable(symbols, p) then t
    else
      effects(t).distinct match
        case Nil     => Type.UnitType
        case List(e) => e
        case es      => Type.TupleType(es)

  /** The arguments of `cap` that each declared satisfaction of `t` that writes them all gives. */
  private def boundArgs(t: Type, cap: SymbolId): List[List[Type]] =
    unit.typing.toList.flatMap(s =>
      Satisfaction.provided(s, t, cap).map((si, as) => as.map(si.unifier.zonk)).filter(_.forall(Members.settled))
    )

  /** The frame for a call of a function with type parameters `params` and signature `info`, whose type in
    * its caller is `written`, and whether the call recurses polymorphically, which would lower an endless chain of
    * clones or instances. [[frame]] holds each type parameter of the enclosing clones and instances as the type
    * it derives from; the result adds each of `params` as the type it derives from, or as itself where its
    * argument mentions no type parameter. The call recurses if one of them, as derived or as written, nests a
    * parameter of `params` (`N of A` calling itself at `List of A`). A chain that passes known types (`f`
    * calling `g(7)`, `g` calling `f([b])`) ends, and is not taken for one.
    */
  private def recursionFrame(
      params: List[SymbolId],
      info: Type,
      written: Option[Type]
  ): (Map[SymbolId, Type], Boolean) =
    val source =
      written.fold(Map.empty[SymbolId, Type])(TypeOps.solve(params.toSet, info, _, Map.empty)).map((p, t) =>
        p -> performed(p, t)
      )
    val own = params.map(Type.TypeRef(_, Nil))
    val types = params.zip(own).map((p, self) =>
      p -> source.get(p).map(TypeOps.subst(_, frame.value)).filter(typeParamsIn(_).nonEmpty).getOrElse(self)
    )
    val nests = (t: Type) => own.exists(q => t != q && t.contains(q))
    (frame.value ++ types, types.exists((_, t) => nests(t)) || source.values.exists(nests))

  /** That no table among the hidden arguments `pairs` has a null entry ([[Tables.unbuilt]])
    * where the callee's code calls one, or why: such a call then goes to an instance.
    */
  private[backend] def checkEntries(pairs: List[(Type, Type)]): Either[String, Unit] =
    pairs.foreach((p, t) => if isTypeParam(t) then calledEntries(t) ++= calledEntries(p))
    val missing =
      for
        (p, t) <- pairs if !isTypeParam(t)
        cap <- boundCaps(p)
        table <- foreign.withValue(uncalledEntries.get(p))(layoutOf(t, cap)).toList
        (m, e) <- Tables.members(symbols, cap).zip(table.entries) if e._1.isEmpty && calledEntries(p)(m)
      yield s"`${symbols.render(t)}` has no `${symbols(cap).name}.$m` the backend builds"
    missing.headOption.toLeft(())

  /** Whether some handler clause of the program picks one of several instances of an effect (Rule E6.1.a), or reads
    * suppressed failures (`Fail.suppressed()`), whose entries tell instances apart too.
    */
  private lazy val instancesPicked: Boolean =
    unit.typing.exists(_.types.existsClause(i => i.picked || i.receives)) ||
      /** Suppressed payloads are released by their instance's tag. */
      ownershipTable.exists(_.resourceFailures)

  /** Whether effect `e` is abortive at an instance that mentions one of the type parameters `own` (`Fail of T`). */
  private def abortiveAtOwn(own: Set[SymbolId])(e: EffectBound): Boolean =
    e.args.exists(a => typeParamsIn(a).exists { case Type.TypeRef(p, _) => own(p); case _ => false }) &&
      symbols.membersOf(e.sym).exists(op => op.kind == SymKind.Operation && Members.abortive(symbols, e.sym, op.name))

  /** Whether the `release` of data type `d` aborts at an instance over `d`'s own type parameters (`RG of T` failing
    * with `Fail of Holder of T`), in a program where instances are told apart: like [[abortiveAtTypeParam]], its
    * version per instance is mandatory in every mode, so that the failures carry their tags.
    */
  private[backend] def releaseAbortsAtParam(d: SymbolId): Boolean =
    val own = symbols.typeParamsOf(d).toSet
    instancesPicked && own.nonEmpty &&
    Resources.releaseRow(symbols, d, ownParams(d)).toList.flatMap(Resources.rowEntries(symbols, _))
      .exists(abortiveAtOwn(own))

  /** Whether function `id`, in a program where a clause picks an effect instance, declares an abortive effect at an
    * instance that mentions its own type parameters (`Fail of T`): then the clone for each call's known types is
    * mandatory in every build mode, so that its failures carry their instance's tag (`Handlers.instanceId`). A failure
    * of a version shared by its instances has no tag, and a clause that picked an instance ends the program on it.
    */
  private def abortiveAtTypeParam(id: SymbolId): Boolean =
    def row(t: Type): List[EffectBound] = t match
      case Type.ArrowType(_, result, fx) => fx.effects ++ row(result)
      case _                             => Nil
    ownershipTable.exists(_.genericReceivers(id)) ||
    instancesPicked && row(symbols(id).info).exists(abortiveAtOwn(symbols.typeParamsOf(id).toSet))

  /** For a polymorphic function `name` with type parameters `params`, declared parameter types
    * `declared` and result type `ret`: its baseline version (Rule CM3.1), built once under its own
    * name, or why it has none; `None` for a monomorphic function. With the version come its type
    * parameters that are not phantom, each keyed by itself, or, for an implicit one, by the
    * anonymous bound it stands for.
    *
    * An implicit type parameter stands for each distinct anonymous bound among `declared` and
    * `ret` (`is Folding of String`): a reserved type variable, substituted for the bound as the
    * instance path substitutes the argument type. One for the result makes the result chosen by
    * the caller (Rule CM4.5): a constructor requirement of its bound becomes a call through the
    * table the caller passes. That holds only if every value the function returns has the
    * result's slot form; where one does not (`Optional.none`, which the typer types apart), the
    * version is built again with the result chosen by `Representation`, as in the callee.
    *
    * The version takes a witness per type parameter, each followed by a table per capability of
    * its bound set, the implicit ones after the declared ones ([[Tables.hiddenOf]], Rule CM4.3),
    * except for a row variable, which stands for no type, and for a phantom type parameter, whose witness and tables the code never uses; a
    * recursive call, made while the version is being built, passes them all ([[building]]). A call
    * whose type arguments have no full table of a bound (an entry the backend does not build) calls
    * an instance.
    *
    * A version that crosses the border of a package takes them all, whatever its code uses, in the order of the type
    * parameters' names, and its result is not the caller's to choose: an importer knows its signature only (Rule CM6.3).
    */
  private[backend] def baselineOf(
      name: String,
      params: List[SymbolId],
      declared: List[Type],
      ret: Type
  ): Option[Either[String, List[(Type, Type)]]] =
    val imported = symbols.ownerPackage(decls(name)._1).isDefined
    val crosses = imported || exported(name)
    val resultImplicit = TypeOps.anonymous(ret) && !declared.contains(ret) && !crosses
    def build(callerChosen: Boolean): Either[String, List[(Type, Type)]] =
      val anonymous = (declared ++ Option.when(callerChosen)(ret)).filter(TypeOps.anonymous).distinct
      val implicits = anonymous.map { d =>
        val p = Type.TypeVar(-2 - implicitBounds.size)
        implicitBounds(p) = d
        d -> p
      }

      /** Those of anonymous bounds, named as written, stay in their order. */
      val byName = (p: SymbolId) => Some(symbols(p).name).filterNot(_.startsWith("is ")).getOrElse("")
      val ordered = (if crosses then params.sortBy(byName) else params).filterNot(TypeOps.rowVariable(symbols, _))
      val all = ordered.map(p => Type.TypeRef(p, Nil)).map(p => p -> p) ++ implicits
      val hidden = all.flatMap((_, p) => hiddenOf(p))
      val before = fns.keySet.toSet
      building(name) = all
      val built = attempt {
        val _ = instance(name)(function(decls(name), Scope(Map.empty, Map.empty, implicits.toMap), name, hidden))
        if callerChosen || (crosses && TypeOps.anonymous(ret)) then
          fns.values.filterNot(f => before(f.name)).find(f => !Core.returnsAs(f.body, f.ret)).foreach { f =>
            report(s"`${f.name}` returns a value whose slot form differs from its result's")
          }
      }
      val _ = building.remove(name)
      built.map { _ =>
        baselines += name
        val f = fns(name)
        val used = openDeps(
          f.body.freeVars ++ (f.params ++ Core.lets(f.body).map(_._1)).flatMap(Core.witnessOf) ++
            Core.witnessOf(Atom.Var("result", f.ret))
        )
        if imported then
          val needs = unit.externalNeeds.getOrElse(name, Nil).toSet
          for ((p, members), i) <- all.flatMap((_, p) => hiddenMembers(p).map(p -> _)).zipWithIndex do
            calledEntries(p) ++= members.zipWithIndex.collect { case (m, e) if needs((i, e)) => m }
          for (_, p) <- all do uncalledEntries(p) = hiddenMembers(p).flatten.toSet -- calledEntries(p)
        val kept = if recursed(name) || crosses then all else all.filter((_, p) => hiddenOf(p).exists(used))
        fns(name) = f.copy(params = kept.flatMap((_, p) => hiddenOf(p)) ++ f.params.drop(hidden.size))
        kept
      }
    def version = if resultImplicit then build(true).orElse(build(false)) else build(false)
    Option.when(TypeOps.polymorphic(
      symbols,
      decls(name)._1
    ))(building.get(name).fold(tried.getOrElseUpdate(name, version))(Right(_)))
