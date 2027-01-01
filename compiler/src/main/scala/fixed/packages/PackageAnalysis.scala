package fixed.packages

import fixed.ast.{ResumptionKind, Tree, Trees}
import fixed.backend.{Analysed, Need, ParamEscape, Relink, Representation}
import fixed.core.{Cardinality, SymKind, SymbolId, SymbolTable, SymbolicTerm, Type, render}
import fixed.json.ArtifactJson
import fixed.prover.{PropStatus, PropVerdict}
import fixed.qtt.Quantified
import fixed.typer.{ConstantUses, Members, Satisfaction}

/** Extracts the interface tier (CM7.1/CM7.2), choice points (CM8.1), usage summaries (CM8.3),
  * and optional body tier (CM7.3) from a compiled package's typed unit and backend analysis. `relink`: whether a link
  * may compile the package again, which it does in the default mode.
  */
object PackageAnalysis:

  private val LoopWeight = 8L

  def buildArtifact(
      manifest: PackageManifest,
      unit: Quantified,
      analysed: Option[Analysed],
      llvmIr: Option[String],
      deps: List[InterfaceTier],
      sourceHashes: Map[String, String],
      relink: Boolean = true
  ): PackageArtifact =
    val symbols = unit.symbols
    val verdictsByName = unit.props.map(v => v.name -> v).toMap
    val exports = extractExports(manifest.name, unit, symbols, analysed, verdictsByName)
    val choicePoints = extractChoicePoints(manifest.name, unit, symbols)
    val usageSummaries = extractUsageSummaries(manifest.name, unit, symbols, choicePoints)
    val propCounts = PropCounts(
      proved = unit.props.count(_.status == PropStatus.Proved),
      assumed = unit.props.count(_.status == PropStatus.Assumed),
      open = unit.props.count(_.status == PropStatus.Open),
      failed = unit.props.count(_.status == PropStatus.Failed)
    )
    val depHashes = deps.map(d => d.name -> d.declarations).toMap
    val bodyTier =
      if !manifest.shipBodies then None
      else
        val publicFnNames = unit.items.collect { case f: Trees.FnDecl if f.isPublic => f.name }.toSet
        val shipped = analysed.toList.flatMap(_.fns).filter(f => f.name == f.instance).sortBy(_.name).map { fn =>
          val bodyHash = PackageCodec.hashOf(fn)
          ShippedBody(
            name = fn.name,
            symbol = s"${manifest.name}::${fn.name}",
            isPublic = publicFnNames.contains(fn.name),
            bodyHash = bodyHash,
            fn = fn
          )
        }
        val link =
          for a <- analysed if relink; ir <- llvmIr; origins <- Relink.origins(a, ir)
          yield RelinkTier(origins, ArtifactJson.sha256(ir))
        val fuse =
          for a <- analysed if relink; ir <- llvmIr; early <- a.early yield FuseTier(early, ArtifactJson.sha256(ir))
        Some(BodyTier(manifest.name, interfaceHash = "", bodies = shipped, link, fuse))

    val iface = InterfaceTier(
      name = manifest.name,
      versionLabel = manifest.versionLabel,
      contentHash = "",
      sourceHashes = sourceHashes,
      dependencyHashes = depHashes,
      shipBodies = manifest.shipBodies,
      bodyHash = bodyTier.map(PackageCodec.canonicalBodyHash),
      llvmIr = llvmIr.map(_ => PackageCodec.LlvmFile),
      exports = exports,
      choicePoints = choicePoints,
      usageSummaries = usageSummaries,
      referenceCosts = Nil,
      propCounts = propCounts,
      effectImports = imports(unit.symbols, _ == SymKind.Effect)
    )
    val named = InterfaceLoader.names(iface)
    val types =
      imports(unit.symbols, Set(SymKind.Data, SymKind.Cap, SymKind.TypeAlias)).filter((name, _) => named(name))
    PackageArtifact(iface.copy(effectImports = iface.effectImports ++ types), bodyTier, llvmIr)

  /** The names that the unit has from other modules, of the kinds `of`, and where each is from. */
  private def imports(symbols: SymbolTable, of: SymKind => Boolean): Map[String, String] =
    symbols.modules.iterator.flatMap { (module, members) =>
      members.iterator.collect {
        case (name, id) if symbols.scope.get(name).contains(id) && of(symbols(id).kind) => name -> module
      }
    }.toMap

  private def extractExports(
      pkg: String,
      unit: Quantified,
      symbols: SymbolTable,
      analysed: Option[Analysed],
      verdicts: Map[String, PropVerdict]
  ): PackageExports =
    val immMap = analysed.toList.flatMap(_.immediates).map((name, rep, _) => name -> rep).toMap

    val fns = unit.items.collect {
      case f: Trees.FnDecl if f.isPublic =>
        val (idOpt, tps) = declTypeParams(symbols, f.name, SymKind.Fn)
        val (paramSpecs, retType, declaredEffects) = idOpt.map(symbols(_).info) match
          case Some(Type.ArrowType(lhs, rhs, fx)) =>
            val paramTypes = lhs match
              case Type.UnitType      => Nil
              case Type.TupleType(ts) => ts
              case single             => List(single)
            val specs = f.params.zipWithIndex.map { (p, i) =>
              val tStr = paramTypes.lift(i).fold(renderTree(p.typeAnn))(symbols.render)
              ParamSpec(p.name, tStr, p.default.isDefined, p.binding.isConsume)
            }
            val fxStrs = symbols.writtenRow(fx).map(e => renderEffectBound(symbols, e))
            val named = idOpt.toList.flatMap(symbols.typeParamsOf).filterNot(symbols(_).name.startsWith("is "))
            val bound = bounded(symbols, named, specs.map(_.tpe) :+ symbols.render(rhs))
            (specs.lazyZip(bound).map((s, t) => s.copy(tpe = t)), bound.last, fxStrs)
          case _ => fnLikeSig(f)
        val ownership = idOpt.flatMap(PackageOwnership.contract(unit, pkg, _, paramSpecs))
        val effects = PackageOwnership.exportedEffects(declaredEffects, ownership)
        val fipStr = f.fip.fold("none")(l => if l == Trees.Fip.Strict then "fip(strict)" else "fip")
        val symName = s"$pkg::${f.name}"
        val floorDemands = extractDemands(f.name, paramSpecs, analysed)
        val resultWitness = if retType.startsWith("is ") then "choice-point" else "none"
        val floor = ExportedVersion("", symName, floorDemands, classPolymorphic = tps.nonEmpty, resultWitness, fipStr)
        val versions =
          analysed.toList.flatMap(_.fns).filter(cf => cf.name != f.name && cf.instance == f.name).map { cf =>
            val key = cf.name.stripPrefix(f.name)
            ExportedVersion(
              key,
              s"$pkg::${cf.name}",
              extractDemands(cf.name, paramSpecs, analysed),
              tps.nonEmpty,
              resultWitness,
              fipStr
            )
          }
        val needs = analysed.flatMap(_.needs.get(f.name)).getOrElse(Nil)
        val card = idOpt.flatMap(id => Cardinality.ofType(symbols, symbols(id).info)).fold("symbolic")(_.render)
        val constant = Option.when(f.isConstant)(ConstantUses.written(f, unit.computed).getOrElse(""))
        val raw = s"fn:$symName:${tps.mkString(",")}:${paramSpecs.mkString(",")}:$retType:${effects.mkString("+")}:" +
          s"$fipStr:$ownership:$needs${constant.fold("")(":" + _)}"
        ExportedFn(
          f.name,
          symName,
          tps,
          paramSpecs,
          retType,
          effects,
          fipStr,
          floor,
          versions,
          card,
          Nil,
          ArtifactJson.sha256(raw),
          ownership,
          constant,
          needs
        )
    }

    val datas = unit.items.collect {
      case d: Trees.DataDecl if d.isPublic =>
        val (idOpt, tps) = declTypeParams(symbols, d.name, SymKind.Data)
        val variants = d.variants.map { v =>
          val vSym = idOpt.flatMap(id => symbols.variantsOf(id).find(_.name == v.name))
          val fds = v.fields.map { fd =>
            val fType =
              vSym.flatMap(vs => symbols.fieldsOf(vs.id).find(_.name == fd.name)).fold(renderTree(fd.typeAnn))(f =>
                symbols.render(f.info)
              )
            ParamSpec(fd.name, fType, fd.default.isDefined)
          }
          ExportedVariant(v.name, fds)
        }
        val rep =
          immMap.getOrElse(d.name, if idOpt.exists(symbols.typeParamsOf(_).nonEmpty) then "param-dependent" else "cell")
        val witnessSym = s"$pkg::${d.name}$$witness"
        val accSyms = variants.flatMap(v =>
          s"$pkg::${d.name}.${v.name}.make" :: v.fields.map(f => s"$pkg::${d.name}.${f.name}")
        ).distinct
        val card = idOpt.flatMap(id => Cardinality.ofType(symbols, Type.TypeRef(id, Nil))).fold("symbolic")(_.render)
        val props = d.props.map(p => extractTypedProp(unit, symbols, s"${d.name}.${p.name}", p, verdicts))
        val raw = s"data:$pkg::${d.name}:${tps.mkString(",")}:${variants.mkString(";")}:${props.mkString(";")}"
        ExportedData(d.name, tps, variants, rep, witnessSym, accSyms, card, props, ArtifactJson.sha256(raw))
    }

    val caps = unit.items.collect {
      case c: Trees.CapDecl if c.isPublic =>
        val (idOpt, tps) = declTypeParams(symbols, c.name, SymKind.Cap)
        val extCaps = c.extendsList.map(renderTree)
        val members = c.body.collect { case m: Trees.FnLike =>
          val mSym = idOpt.flatMap(id => symbols.membersOf(id).find(_.name == m.name))
          val kind = mSym.map(_.kind) match
            case Some(SymKind.StaticMethod) => "static"
            case _                          => "method"
          val (ps, ret, fx) = fnLikeSig(m)
          ExportedCapMember(m.name, kind, ps, ret, fx, m.body.isDefined)
        }
        val props = c.body.collect { case p: Trees.PropDecl =>
          extractTypedProp(unit, symbols, s"${c.name}.${p.name}", p, verdicts)
        }
        val raw =
          s"cap:$pkg::${c.name}:singular=${c.isSingular}:${tps.mkString(",")}:${extCaps.mkString("+")}:${members.mkString(";")}:${props.mkString(";")}"
        ExportedCap(c.name, tps, extCaps, members, props, ArtifactJson.sha256(raw), c.isSingular)
    }

    val effects = unit.items.collect {
      case e: Trees.EffectDecl if e.isPublic =>
        val (idOpt, tps) = declTypeParams(symbols, e.name, SymKind.Effect)
        val ops = e.members.collect { case m: Trees.FnLike =>
          val (ps, ret, fx) = fnLikeSig(m)
          val abortive = idOpt.exists(id => Members.abortive(symbols, id, m.name))
          val resumption = ResumptionKind.effective(e.modifier, Trees.resumptionOf(m), abortive)
          ExportedEffectOp(m.name, ps, ret, fx, resumption)
        }

        /** Rule CM7.1: the effect's modifier and every operation's declared resumption contract are part of
          * interface identity; canonical JSON keeps the hash unambiguous.
          */
        val effect = ExportedEffect(e.name, e.modifier, tps, ops, "")
        val canonical = ArtifactJson.Value.Obj(
          ("pkg" -> ArtifactJson.Value.Str(pkg)) :: PackageCodec.effectFields(effect)
        )
        effect.copy(contentHash = ArtifactJson.sha256(ArtifactJson.render(canonical)))
    }

    val aliases = unit.items.collect {
      case a: Trees.TypeAlias if a.isPublic =>

        /** A bound is written without its `is`, as an alias declares it. */
        val rhs = symbols.scope.get(a.name).fold(renderTree(a.rhs))(id =>
          symbols.render(symbols(id).info).stripPrefix("is ")
        )
        ExportedTypeAlias(a.name, rhs, ArtifactJson.sha256(s"type:$pkg::${a.name}=$rhs"))
    }

    val satisfies = ExportedBodies.of(unit).map {
      case ExportedBodies(s, capName, capArgs, visible, members, _) =>
        val constructors =
          if visible then s.mappings.collect { case Trees.ConstructorMapping(v, c, _) => s"$v as $c" } else Nil
        val items = constructors ++ members.map(_._2)
        val identity = s"$pkg::${s.typeName}::$capName"
        val tableSym = s"$pkg::table$$${s.typeName}$$$capName"
        val propStatuses = verdicts.collect {
          case (k, v) if k.startsWith(s"${s.typeName}.") || k.startsWith(s"$capName.") => k -> v.status.word
        }
        val raw =
          s"satisfies:$identity:${capArgs.mkString(",")}:$tableSym:${propStatuses.toList.sorted.mkString(",")}:$visible:${items.mkString(",")}"
        val rounds =
          for data <- symbols.scope.get(s.typeName); cap <- symbols.scope.get(capName); typed <- unit.typing
          yield Representation.closedBounds(unit, List(cap)).exists(Satisfaction.rounds(typed, data, _))
        ExportedSatisfies(
          identity,
          None,
          s.typeName,
          capName,
          capArgs,
          tableSym,
          propStatuses,
          ArtifactJson.sha256(raw),
          visible,
          items,
          rounds.contains(true)
        )
    }

    PackageExports(fns, datas, caps, effects, aliases, satisfies)

  /** The declaration `name`, and its parameters; a data type or a capability writes their bounds there, and a data type
    * its value parameters.
    */
  private def declTypeParams(symbols: SymbolTable, name: String, kind: SymKind): (Option[SymbolId], List[String]) =
    val idOpt = symbols.scope.get(name).filter(symbols(_).kind == kind)
    val shown =
      if kind == SymKind.Data || kind == SymKind.Cap then withBounds(symbols, _) else symbols(_: SymbolId).name
    val params = idOpt.toList.flatMap(id => symbols.asWritten(id, symbols.ownArguments(id))).collect {
      case Type.TypeRef(p, _)                      => shown(p)
      case Type.ValueArg(p: SymbolicTerm.BoundVar) => valueParam(symbols, p.sym)
    }
    (idOpt, params)

  /** The value parameter `p` of a data type as its declaration writes it (`lo: u64 = 1`). */
  private def valueParam(symbols: SymbolTable, p: SymbolId): String =
    val data = symbols(p).owner
    val default = symbols.valueParamsOf(data).zip(symbols.defaultsOf(data)).collectFirst { case (`p`, Some(d)) => d }
    s"${symbols(p).name}: ${symbols.render(symbols(p).info)}${default.fold("")(d => s" = ${symbols.render(d)}")}"

  /** The type parameter `p` as a declaration writes it, with its bounds. */
  private def withBounds(symbols: SymbolTable, p: SymbolId): String =
    symbols(p).info match
      case b @ Type.IsBound(_ :: _) => s"${symbols(p).name} ${symbols.render(b)}"
      case _                        => symbols(p).name

  /** The types `texts` of a signature, each of its type parameters `ps` with its bounds where it is first named, which
    * may be in the bounds of another.
    */
  @annotation.tailrec
  private def bounded(symbols: SymbolTable, ps: List[SymbolId], texts: List[String]): List[String] =
    val named = (p: SymbolId) => s"(?<![\\w.])${symbols(p).name}(?![\\w.])".r
    ps.find(p => texts.exists(named(p).findFirstIn(_).isDefined)) match
      case None    => texts
      case Some(p) =>
        val i = texts.indexWhere(named(p).findFirstIn(_).isDefined)
        val full = withBounds(symbols, p)
        val text = if texts(i) == symbols(p).name || full == symbols(p).name then full else s"($full)"
        val at = named(p).replaceFirstIn(texts(i), scala.util.matching.Regex.quoteReplacement(text))
        bounded(symbols, ps.filterNot(_ == p), texts.updated(i, at))

  private def fnLikeSig(m: Trees.FnLike): (List[ParamSpec], String, List[String]) =
    (
      m.params.map(p => ParamSpec(p.name, renderTree(p.typeAnn), p.default.isDefined, p.binding.isConsume)),
      m.returnType.fold("()")(renderTree),
      m.withClause.toList.flatMap {
        case Trees.WithClause(Trees.EffectRow(effects, _), _) => effects.map(renderTree)
        case other                                            => List(renderTree(other))
      }
    )

  private def extractDemands(
      fnName: String,
      params: List[ParamSpec],
      analysed: Option[Analysed]
  ): List[ParamDemandFact] =
    /** Lower.code prepends layout witnesses, capability tables and effect evidence. Only the trailing source parameters belong in the public contract. Versions share instance demands but have their own escape summaries. */
    val demands = analysed.toList.flatMap { a =>
      val instance = a.fns.find(_.name == fnName).fold(fnName)(_.instance)
      a.demands.params.getOrElse(instance, Nil).takeRight(params.size)
    }
    val escapes = analysed.flatMap(_.memory.escapes.get(fnName)).getOrElse(Nil).takeRight(params.size)
    params.indices.toList.map { idx =>
      val need = demands.lift(idx).getOrElse(Need.own)
      val esc = escapes.lift(idx).fold("none")(showEscape)
      val parts = need.parts.map { case ((k, slot), d) => s"$k#$slot" -> d.show }
      ParamDemandFact(params(idx).name, need.root.show, parts, esc)
    }

  private def showEscape(e: ParamEscape): String = e match
    case ParamEscape.None       => "none"
    case ParamEscape.IntoResult => "return"
    case ParamEscape.Unbounded  => "global"

  private def extractTypedProp(
      unit: Quantified,
      symbols: SymbolTable,
      qualName: String,
      p: Trees.PropDecl,
      verdicts: Map[String, PropVerdict]
  ): TypedProp =
    val status = verdicts.get(qualName).fold("open")(_.status.word)
    TypedProp(p.name, p.assumed, status, lowerPropExpr(unit, symbols, p.body))

  private def lowerPropExpr(unit: Quantified, symbols: SymbolTable, t: Tree): TypedPropExpr =
    val tpe = unit.typeOf(t).fold("unknown")(symbols.render)
    t match
      case Trees.IntLit(v, _)       => TypedPropExpr.IntLit(v.toString, tpe)
      case Trees.BoolLit(v, _)      => TypedPropExpr.BoolLit(v, tpe)
      case Trees.StringLit(v, _)    => TypedPropExpr.StrLit(v, tpe)
      case Trees.UnitLit(_)         => TypedPropExpr.UnitLit(tpe)
      case Trees.Ident(n, _)        => TypedPropExpr.Var(n, tpe)
      case Trees.BinOp(op, l, r, _) =>
        TypedPropExpr.BinOp(op.symbol, lowerPropExpr(unit, symbols, l), lowerPropExpr(unit, symbols, r), tpe)
      case Trees.UnaryOp(op, o, _) =>
        TypedPropExpr.UnaryOp(op.symbol, lowerPropExpr(unit, symbols, o), tpe)
      case Trees.IfExpr(c, th, el, _) =>
        TypedPropExpr.If(
          lowerPropExpr(unit, symbols, c),
          lowerPropExpr(unit, symbols, th),
          lowerPropExpr(unit, symbols, el),
          tpe
        )
      case Trees.Apply(Trees.Ident(c, _), as, _) =>
        TypedPropExpr.Call(c, as.map(lowerPropExpr(unit, symbols, _)), tpe)
      case Trees.MethodCall(rec, m, Some(as), _) =>
        TypedPropExpr.Method(lowerPropExpr(unit, symbols, rec), m, as.map(lowerPropExpr(unit, symbols, _)), tpe)
      case Trees.MethodCall(rec, f, None, _) =>
        TypedPropExpr.Field(lowerPropExpr(unit, symbols, rec), f, tpe)
      case Trees.ForallExpr(bs, st, body, _) =>
        val binders =
          bs.map(b => PropBinder(b.name, unit.typeOf(b.typeAnn).fold(renderTree(b.typeAnn))(symbols.render)))
        TypedPropExpr.Forall(binders, st.map(lowerPropExpr(unit, symbols, _)), lowerPropExpr(unit, symbols, body), tpe)
      case Trees.Implies(a, c, _) =>
        TypedPropExpr.Implies(lowerPropExpr(unit, symbols, a), lowerPropExpr(unit, symbols, c), tpe)
      case Trees.Ascribed(e, _, _) => lowerPropExpr(unit, symbols, e)
      case other                   => TypedPropExpr.Raw(renderTree(other), tpe)

  /** Extract undecided choice points (`spec/compilation_model.md` Rule CM8.1). */
  private def extractChoicePoints(pkg: String, unit: Quantified, symbols: SymbolTable): List[ChoicePointSummary] =
    val fromFns = unit.items.collect { case f: Trees.FnDecl =>
      f.returnType.toList.flatMap { retTree =>
        val bounds = anonymousBounds(retTree)
        Option.when(bounds.nonEmpty) {
          val id = s"$pkg::${f.name}#result"
          val prefix = s"$pkg$$cp$$${f.name}$$result"
          ChoicePointSummary(
            id,
            pkg,
            f.name,
            "result",
            bounds,
            escapes = f.isPublic,
            List(s"$prefix$$witness", s"$prefix$$table")
          )
        }
      }
    }.flatten

    val fromData = unit.items.collect { case d: Trees.DataDecl =>
      d.variants.flatMap { v =>
        v.fields.flatMap { fd =>
          val bounds = anonymousBounds(fd.typeAnn)
          Option.when(bounds.nonEmpty) {
            val pos = s"${v.name}.${fd.name}"
            val id = s"$pkg::${d.name}#$pos"
            val prefix = s"$pkg$$cp$$${d.name}$$${v.name}$$${fd.name}"
            ChoicePointSummary(
              id,
              pkg,
              d.name,
              pos,
              bounds,
              escapes = d.isPublic,
              List(s"$prefix$$witness", s"$prefix$$table")
            )
          }
        }
      }
    }.flatten

    val _ = symbols
    (fromFns ++ fromData).sortBy(_.id)

  private def anonymousBounds(t: Tree): List[String] = t match
    case Trees.IsBound(bs, _) => bs.map(renderTree)
    case _                    => Nil

  /** Extract usage summaries (`spec/compilation_model.md` Rule CM8.3):
    * internal call edges and local aliases are folded before serialization so choice points carry
    * their full local + helper method counts and abstract constructor argument types, and public
    * function parameters retain only cross-package edges.
    */
  private def extractUsageSummaries(
      pkg: String,
      unit: Quantified,
      symbols: SymbolTable,
      choicePoints: List[ChoicePointSummary]
  ): UsageSummaries =
    val localFns = unit.items.collect { case f: Trees.FnDecl => f.name -> f }.toMap
    val dataDecls = unit.items.collect { case d: Trees.DataDecl => d.name -> d }.toMap

    /** Collect direct per-(fn, paramIdx) method calls, internal edges, and cross-package edges,
      * tracking local `let` aliases of parameters.
      */
    final case class RawParamSummary(
        methods: Map[String, Long],
        internalEdges: List[(String, Int, Long)],
        crossEdges: List[CrossPkgEdge]
    ):
      def merge(other: RawParamSummary): RawParamSummary =
        RawParamSummary(
          mergeWeights(methods, other.methods, 1L),
          internalEdges ++ other.internalEdges,
          crossEdges ++ other.crossEdges
        )

    val emptyRaw = RawParamSummary(Map.empty, Nil, Nil)

    def depthWeight(depth: Int): Long = math.pow(LoopWeight.toDouble, math.min(depth, 4)).toLong

    def callTargetArgs(t: Tree): Option[(String, List[Tree])] = t match
      case Trees.Apply(Trees.Ident(callee, _), as, _)                     => Some((callee, as))
      case Trees.Pipe(lhs, Trees.Apply(Trees.Ident(callee, _), as, _), _) => Some((callee, lhs :: as))
      case Trees.Pipe(lhs, Trees.Ident(callee, _), _)                     => Some((callee, List(lhs)))
      case _                                                              => None

    def tailOrigin[A](stmts: List[Tree], env: Map[String, Set[A]])(
        bind: (Tree, Set[A], Map[String, Set[A]]) => Map[String, Set[A]],
        eval: (Tree, Map[String, Set[A]]) => Set[A]
    ): Set[A] =
      stmts.foldLeft((env, Set.empty[A])) { case ((curEnv, _), st) =>
        st match
          case Trees.LetExpr(pat, init, _) => (bind(pat, eval(init, curEnv), curEnv), Set.empty)
          case other                       => (curEnv, eval(other, curEnv))
      }._2

    type ParamEnv = Map[String, Set[Int]]

    def bindSimpleLet(pat: Tree, vals: Set[Int], env: ParamEnv): ParamEnv = pat match
      case Trees.BinderPat(v, _) => if vals.nonEmpty then env.updated(v, vals) else env - v
      case _                     => env

    def blockStmts(t: Tree): Option[List[Tree]] = t match
      case Trees.Block(s, _)  => Some(s)
      case Trees.DoExpr(s, _) => Some(s)
      case _                  => None

    def exprParamIndices(t: Tree, env: ParamEnv): Set[Int] =
      Trees.bare(t) match
        case Trees.IfExpr(_, x, y, _) => exprParamIndices(x, env) ++ exprParamIndices(y, env)
        case Trees.Ident(n, _)        => env.getOrElse(n, Set.empty)
        case other => blockStmts(other).fold(Set.empty[Int])(tailOrigin(_, env)(bindSimpleLet, exprParamIndices))

    val raw = localFns.map { case (fnName, fn) =>
      val initEnv = fn.params.zipWithIndex.map((p, i) => p.name -> Set(i)).toMap
      val perParam = fn.params.indices.map { idx =>
        def walkSeq(stmts: List[Tree], env: ParamEnv, depth: Int): RawParamSummary =
          stmts.foldLeft((env, emptyRaw)) { case ((curEnv, acc), st) =>
            st match
              case Trees.LetExpr(pat, init, _) =>
                val nextEnv = bindSimpleLet(pat, exprParamIndices(init, curEnv), curEnv)
                (nextEnv, acc.merge(walk(init, curEnv, depth)))
              case other => (curEnv, acc.merge(walk(other, curEnv, depth)))
          }._2

        def walkAll(zero: RawParamSummary, ts: List[Tree], env: ParamEnv, depth: Int): RawParamSummary =
          ts.foldLeft(zero)((acc, child) => acc.merge(walk(child, env, depth)))

        def walk(t: Tree, env: ParamEnv, depth: Int): RawParamSummary =
          val weight = depthWeight(depth)
          callTargetArgs(t) match
            case Some((callee, as)) =>
              as.zipWithIndex.foldLeft(emptyRaw) { case (acc, (arg, argIdx)) =>
                val edge =
                  if exprParamIndices(arg, env).contains(idx) then
                    symbols.scope.get(callee) match
                      case Some(symId) if symbols.ownerPackage(symId).isDefined =>
                        val targetPkg = symbols.ownerPackage(symId).get
                        RawParamSummary(
                          Map.empty,
                          Nil,
                          List(CrossPkgEdge(targetPkg, symbols(symId).name, argIdx, weight))
                        )
                      case _ if localFns.contains(callee) && callee != fnName =>
                        RawParamSummary(Map.empty, List((callee, argIdx, weight)), Nil)
                      case _ => emptyRaw
                  else emptyRaw
                acc.merge(edge).merge(walk(arg, env, depth))
              }
            case None =>
              t match
                case Trees.Block(stmts, _)  => walkSeq(stmts, env, depth)
                case Trees.DoExpr(stmts, _) => walkSeq(stmts, env, depth)
                case Trees.MethodCall(rec, m, asOpt, _) if exprParamIndices(rec, env).contains(idx) =>
                  walkAll(RawParamSummary(Map(m -> weight), Nil, Nil), rec :: asOpt.toList.flatten, env, depth)
                case Trees.StaticCall(_, m, Some(args), _)
                    if unit.qualified(t).isDefined && args.headOption.exists(exprParamIndices(_, env).contains(idx)) =>
                  walkAll(RawParamSummary(Map(m -> weight), Nil, Nil), args, env, depth)
                case Trees.MatchExpr(scrut, cases, _) =>
                  walkAll(walk(scrut, env, depth), cases, env, depth + 1)
                case other =>
                  walkAll(emptyRaw, Trees.children(other), env, depth)

        idx -> fn.body.fold(emptyRaw)(walk(_, initEnv, 0))
      }.toMap
      fnName -> perParam
    }

    /** Fold internal call edges (bounded to avoid cycles) so only cross-package edges remain (Rule CM8.3). */
    def resolve(fnName: String, idx: Int, seen: Set[(String, Int)]): (Map[String, Long], List[CrossPkgEdge]) =
      if seen((fnName, idx)) then (Map.empty, Nil)
      else
        raw.get(fnName).flatMap(_.get(idx)) match
          case None    => (Map.empty, Nil)
          case Some(r) =>
            val nextSeen = seen + ((fnName, idx))
            r.internalEdges.foldLeft((r.methods, r.crossEdges)) { case ((ms, cs), (callee, cIdx, w)) =>
              val (subM, subC) = resolve(callee, cIdx, nextSeen)
              val mergedM = mergeWeights(ms, subM, w)
              val mergedC = cs ++ subC.map(e => e.copy(weight = e.weight * w))
              (mergedM, mergedC)
            }

    val fnParams = unit.items.collect {
      case f: Trees.FnDecl if f.isPublic =>
        f.params.zipWithIndex.map { (p, idx) =>
          val (ms, cs) = resolve(f.name, idx, Set.empty)
          val dedupCross = cs.groupBy(e => (e.toPkg, e.toFn, e.toParam)).toList.map { case ((tp, tf, pi), es) =>
            CrossPkgEdge(tp, tf, pi, es.map(_.weight).sum)
          }.sortBy(e => (e.toPkg, e.toFn, e.toParam))
          FnParamUsage(f.name, idx, p.name, ms, dedupCross)
        }
    }.flatten.sortBy(p => (p.fnName, p.paramIndex))

    /** Choice-point usage extraction (Rule CM8.3): method counts + abstract constructor argument types,
      * propagating through local `let` aliases, `match` destructuring, field reads, and local helpers.
      */
    val cpByFn: Map[String, String] = choicePoints.collect {
      case cp if cp.position == "result" => cp.decl -> cp.id
    }.toMap

    val cpByField: Map[(String, String), String] = choicePoints.collect {
      case cp if cp.position.contains('.') =>
        val fieldName = cp.position.substring(cp.position.indexOf('.') + 1)
        (cp.decl, fieldName) -> cp.id
    }.toMap

    val cpByVariantPos: Map[(String, Int), String] = choicePoints.flatMap { cp =>
      if !cp.position.contains('.') then None
      else
        val dot = cp.position.indexOf('.')
        val vName = cp.position.substring(0, dot)
        val fName = cp.position.substring(dot + 1)
        for
          d <- dataDecls.get(cp.decl)
          v <- d.variants.find(_.name == vName)
          idx = v.fields.indexWhere(_.name == fName)
          if idx >= 0
        yield (vName, idx) -> cp.id
    }.toMap

    val cpBounds: Map[String, Set[String]] =
      choicePoints.map(cp => cp.id -> cp.bounds.map(_.takeWhile(_ != ' ')).toSet).toMap

    final case class CpAcc(methods: Map[String, Long], ctorArgTypes: List[String]):
      def merge(other: CpAcc): CpAcc =
        CpAcc(mergeWeights(methods, other.methods, 1L), ctorArgTypes ++ other.ctorArgTypes)

    type CpMap = Map[String, CpAcc]

    def mergeCpMaps(a: CpMap, b: CpMap): CpMap =
      b.foldLeft(a) { case (acc, (id, v)) =>
        acc.updated(id, acc.get(id).fold(v)(_.merge(v)))
      }

    def addCpMethod(m: CpMap, cpId: String, method: String, w: Long): CpMap =
      mergeCpMaps(m, Map(cpId -> CpAcc(Map(method -> w), Nil)))

    def addCpCtorArgs(m: CpMap, cpId: String, argTypes: List[String]): CpMap =
      if argTypes.isEmpty then m else mergeCpMaps(m, Map(cpId -> CpAcc(Map.empty, argTypes)))

    def dataTypeNameOf(t: Tree): Option[String] =
      unit.typeOf(t) match
        case Some(Type.TypeRef(sym, _)) if symbols(sym).kind == SymKind.Data => Some(symbols(sym).name)
        case _                                                               => None

    def renderedArgType(arg: Tree): String =
      unit.typeOf(arg).map(symbols.render).getOrElse {
        arg match
          case _: Trees.IntLit    => "i64"
          case _: Trees.FloatLit  => "f64"
          case _: Trees.BoolLit   => "bool"
          case _: Trees.StringLit => "String"
          case _: Trees.CharLit   => "char"
          case _: Trees.UnitLit   => "()"
          case other              => renderTree(other)
      }

    def patBindings(pat: Tree, scrutCps: Set[String], env: Map[String, Set[String]]): Map[String, Set[String]] =
      pat match
        case Trees.BinderPat(v, _) =>
          if scrutCps.nonEmpty then env.updated(v, scrutCps) else env - v
        case Trees.DataVariantPat(_, vName, Some(fieldPats), _) =>
          fieldPats.zipWithIndex.foldLeft(env) { case (e, (fp, i)) =>
            val fCps = cpByVariantPos.get((vName, i)).toSet
            patBindings(fp, fCps, e)
          }
        case Trees.StructDestructurePat(tName, fields, _, _) =>
          fields.foldLeft(env) { case (e, (fName, fp)) =>
            val fCps = cpByField.get((tName, fName)).toSet
            patBindings(fp, fCps, e)
          }
        case _ => env

    type CpEnv = Map[String, Set[String]]

    final case class CpWalkCtx(
        env: CpEnv,
        ctorEnv: Map[String, List[String]],
        depth: Int,
        activeCps: Set[String]
    ):
      def noActive: CpWalkCtx = if activeCps.isEmpty then this else copy(activeCps = Set.empty)
      def deeper(nextEnv: CpEnv = env, keepActive: Boolean = false): CpWalkCtx =
        copy(env = nextEnv, depth = depth + 1, activeCps = if keepActive then activeCps else Set.empty)

    def creditMethod(ids: Set[String], method: String, w: Long): CpMap =
      ids.foldLeft(Map.empty[String, CpAcc])((acc, id) => addCpMethod(acc, id, method, w))

    /** Compute which choice-point IDs each local function returns (bounded fixpoint for forwarding helpers). */
    def computeReturnCps(current: CpEnv, roundsLeft: Int): CpEnv =
      if roundsLeft <= 0 then current
      else
        val next = localFns.foldLeft(current) { case (acc, (fnName, fn)) =>
          val returned = fn.body.fold(Set.empty[String])(exprCps(_, Map.empty, acc))
          val combined = acc.getOrElse(fnName, Set.empty) ++ returned
          if combined.isEmpty then acc else acc.updated(fnName, combined)
        }
        if next == current then current else computeReturnCps(next, roundsLeft - 1)

    def exprCps(t: Tree, env: CpEnv, fnRets: CpEnv): Set[String] =
      val b = Trees.bare(t)
      blockStmts(b) match
        case Some(stmts) => tailOrigin(stmts, env)(patBindings, exprCps(_, _, fnRets))
        case None        =>
          b match
            case Trees.Ident(n, _)                      => env.getOrElse(n, Set.empty)
            case Trees.MethodCall(rec, field, asOpt, _) =>
              val fieldCp =
                if asOpt.isEmpty then dataTypeNameOf(rec).flatMap(dn => cpByField.get((dn, field))) else None
              fieldCp match
                case Some(cpId) => Set(cpId)
                case None       =>
                  val recCps = exprCps(rec, env, fnRets)
                  if recCps.nonEmpty && unit.typeOf(t) == unit.typeOf(rec) then recCps else Set.empty
            case call if callTargetArgs(call).isDefined =>
              fnRets.getOrElse(callTargetArgs(call).get._1, Set.empty)
            case Trees.IfExpr(_, th, el, _)       => exprCps(th, env, fnRets) ++ exprCps(el, env, fnRets)
            case Trees.MatchExpr(scrut, cases, _) =>
              val sCps = exprCps(scrut, env, fnRets)
              cases.foldLeft(Set.empty[String])((acc, c) =>
                acc ++ exprCps(c.body, patBindings(c.pattern, sCps, env), fnRets)
              )
            case _ => Set.empty

    val fnReturnCps = computeReturnCps(cpByFn.view.mapValues(Set(_)).toMap, localFns.size + 1)

    def creditCtor(t: Tree, ctx: CpWalkCtx, base: CpMap = Map.empty): CpMap =
      ctx.activeCps.foldLeft(base)((acc, cpId) => addCpCtorArgs(acc, cpId, abstractCtorArgs(t, cpId, ctx.ctorEnv)))

    def abstractCtorArgs(t: Tree, cpId: String, ctorEnv: Map[String, List[String]]): List[String] =
      val bounds = cpBounds.getOrElse(cpId, Set.empty)
      Trees.bare(t) match
        case Trees.Ident(n, _) => ctorEnv.getOrElse(n, Nil)
        case Trees.StaticCall(qual, _, Some(args), _) if bounds.contains(qual) && unit.qualified(t).isEmpty =>
          args.map(renderedArgType)
        case Trees.ListExpr(elems, _) if bounds.contains("Sequencing") || bounds.contains("Folding") =>
          elems.headOption.map(renderedArgType).toList
        case _ => Nil

    def walkCpSeq(stmts: List[Tree], ctx: CpWalkCtx): CpMap =
      val lastIdx = stmts.size - 1
      stmts.zipWithIndex.foldLeft((ctx.env, ctx.ctorEnv, Map.empty[String, CpAcc])) {
        case ((curEnv, curCtor, acc), (st, i)) =>
          val tailActive = if i == lastIdx then ctx.activeCps else Set.empty[String]
          val stepCtx = ctx.copy(env = curEnv, ctorEnv = curCtor, activeCps = tailActive)
          st match
            case Trees.LetExpr(pat, init, _) =>
              val initCps = exprCps(init, curEnv, fnReturnCps)
              val nextEnv = patBindings(pat, initCps, curEnv)
              val nextCtor = pat match
                case Trees.BinderPat(v, _) =>
                  val ctorFromInit = init match
                    case Trees.StaticCall(_, _, Some(as), _) if unit.qualified(init).isEmpty => as.map(renderedArgType)
                    case Trees.ListExpr(es, _) => es.headOption.map(renderedArgType).toList
                    case Trees.Ident(prev, _)  => curCtor.getOrElse(prev, Nil)
                    case _                     => Nil
                  if ctorFromInit.nonEmpty then curCtor.updated(v, ctorFromInit) else curCtor - v
                case _ => curCtor
              (nextEnv, nextCtor, mergeCpMaps(acc, walkCp(init, stepCtx.noActive)))
            case other =>
              (curEnv, curCtor, mergeCpMaps(acc, walkCp(other, stepCtx)))
      }._3

    def walkCp(t: Tree, ctx: CpWalkCtx): CpMap =
      val weight = depthWeight(ctx.depth)
      val subCtx = ctx.noActive
      callTargetArgs(t) match
        case Some((callee, as)) =>
          as.zipWithIndex.foldLeft(Map.empty[String, CpAcc]) { case (acc, (arg, argIdx)) =>
            val argCps = exprCps(arg, ctx.env, fnReturnCps)
            val fromCallee =
              if argCps.isEmpty || !localFns.contains(callee) then acc
              else
                val (subMethods, _) = resolve(callee, argIdx, Set.empty)
                argCps.foldLeft(acc) { (mAcc, cpId) =>
                  val scaled = mergeWeights(Map.empty, subMethods, weight)
                  if scaled.isEmpty then mAcc else mergeCpMaps(mAcc, Map(cpId -> CpAcc(scaled, Nil)))
                }
            val fromVariant = cpByVariantPos.get((callee, argIdx)).fold(fromCallee)(cpId =>
              addCpCtorArgs(fromCallee, cpId, abstractCtorArgs(arg, cpId, ctx.ctorEnv))
            )
            mergeCpMaps(fromVariant, walkCp(arg, subCtx))
          }
        case None =>
          t match
            case Trees.Block(stmts, _)              => walkCpSeq(stmts, ctx)
            case Trees.DoExpr(stmts, _)             => walkCpSeq(stmts, ctx)
            case Trees.MethodCall(rec, m, asOpt, _) =>
              val isDataField = asOpt.isEmpty && dataTypeNameOf(rec).exists(dn => cpByField.contains((dn, m)))
              val own = if isDataField then Map.empty[String, CpAcc]
              else creditMethod(exprCps(rec, ctx.env, fnReturnCps), m, weight)
              (rec :: asOpt.toList.flatten).foldLeft(own)((acc, child) => mergeCpMaps(acc, walkCp(child, subCtx)))
            case Trees.StaticCall(_, m, Some(args), _) =>
              val fromQualified =
                if unit.qualified(t).isDefined then
                  creditMethod(args.headOption.fold(Set.empty[String])(exprCps(_, ctx.env, fnReturnCps)), m, weight)
                else Map.empty[String, CpAcc]
              val fromAbstractCtor = creditCtor(t, ctx, fromQualified)
              val fromDataCtor = args.zipWithIndex.foldLeft(fromAbstractCtor) { case (acc, (arg, i)) =>
                cpByVariantPos.get((m, i)).fold(acc)(cpId =>
                  addCpCtorArgs(acc, cpId, abstractCtorArgs(arg, cpId, ctx.ctorEnv))
                )
              }
              args.foldLeft(fromDataCtor)((acc, a) => mergeCpMaps(acc, walkCp(a, subCtx)))
            case Trees.ListExpr(elems, _) =>
              elems.foldLeft(creditCtor(t, ctx))((acc, e) => mergeCpMaps(acc, walkCp(e, subCtx)))
            case Trees.StructLit(typeName, fields, _) =>
              fields.foldLeft(Map.empty[String, CpAcc]) { case (acc, (fName, fExpr)) =>
                val withCtor = cpByField.get((typeName, fName)).fold(acc)(cpId =>
                  addCpCtorArgs(acc, cpId, abstractCtorArgs(fExpr, cpId, ctx.ctorEnv))
                )
                mergeCpMaps(withCtor, walkCp(fExpr, subCtx))
              }
            case Trees.MatchExpr(scrut, cases, _) =>
              val sCps = exprCps(scrut, ctx.env, fnReturnCps)
              val base = walkCp(scrut, subCtx)
              cases.foldLeft(base) { (acc, c) =>
                val cEnv = patBindings(c.pattern, sCps, ctx.env)
                val gAcc = c.guard.fold(acc)(g => mergeCpMaps(acc, walkCp(g, ctx.deeper(cEnv))))
                mergeCpMaps(gAcc, walkCp(c.body, ctx.deeper(cEnv, keepActive = true)))
              }
            case Trees.IfExpr(cond, th, el, _) =>
              val cAcc = walkCp(cond, subCtx)
              val tAcc = walkCp(th, ctx.deeper(keepActive = true))
              val eAcc = walkCp(el, ctx.deeper(keepActive = true))
              mergeCpMaps(mergeCpMaps(cAcc, tAcc), eAcc)
            case Trees.Ident(_, _) => creditCtor(t, ctx)
            case other             =>
              Trees.children(other).foldLeft(Map.empty[String, CpAcc])((acc, c) => mergeCpMaps(acc, walkCp(c, subCtx)))

    val collectedCps = localFns.toList.sortBy(_._1).foldLeft(Map.empty[String, CpAcc]) { case (acc, (fnName, fn)) =>
      val active = cpByFn.get(fnName).toSet
      fn.body.fold(acc)(b => mergeCpMaps(acc, walkCp(b, CpWalkCtx(Map.empty, Map.empty, 0, active))))
    }

    val cpUsages = choicePoints.map { cp =>
      val acc = collectedCps.getOrElse(cp.id, CpAcc(Map.empty, Nil))
      ChoicePointUsage(cp.id, acc.methods, acc.ctorArgTypes)
    }

    val _ = pkg
    UsageSummaries(cpUsages, fnParams)

  private def mergeWeights(base: Map[String, Long], extra: Map[String, Long], scale: Long): Map[String, Long] =
    extra.foldLeft(base) { case (acc, (m, w)) => acc.updated(m, acc.getOrElse(m, 0L) + w * scale) }

  private[packages] def renderEffectBound(symbols: SymbolTable, e: fixed.core.EffectBound): String =
    val name = symbols(e.sym).name
    if e.args.isEmpty then name
    else if e.args.size == 1 then s"$name of ${symbols.render(e.args.head)}"
    else s"$name of (${e.args.map(symbols.render).mkString(", ")})"

  private[packages] def renderTree(t: Tree): String =
    t match
      case Trees.PrimitiveType(n, _)   => n
      case Trees.TypeRef(n, argOpt, _) => argOpt.fold(n)(a => s"$n of ${renderTree(a)}")
      case r: Trees.NamedRef           => r.ofArg.fold(r.name)(a => s"${r.name} of ${renderTree(a)}")
      case Trees.IsBound(bs, _)        => s"is ${bs.map(renderTree).mkString(" + ")}"
      case Trees.NamedAlias(n, bs, _)  => s"$n is ${bs.map(renderTree).mkString(" + ")}"
      case Trees.UnitType(_)           => "()"
      case Trees.TupleArrowLhs(es, _)  => s"(${es.map(renderTree).mkString(", ")})"
      case a: Trees.ArrowType          =>
        val from = a.lhs match
          case Trees.TupleArrowLhs(ts, _) =>
            ts.zipWithIndex
              .map((t, i) => a.names.lift(i).flatten.fold("")(n => s"$n: ") + renderTree(t))
              .mkString("(", ", ", ")")
          case one => renderTree(one)
        val row = a.withClause.fold("")(w => s" with ${renderTree(w)}")
        s"($from -> ${renderTree(a.rhs)}$row)"
      case Trees.EffectRow(es, _)   => es.map(renderTree).mkString("(", " + ", ")")
      case Trees.WithClause(row, _) => renderTree(row)
      case Trees.Ident(n, _)        => n
      case other                    =>
        other.span.file match
          case Some(sf) if other.span.start >= 0 && other.span.end <= sf.length && other.span.start <= other.span.end =>
            sf.content.substring(other.span.start, other.span.end).trim
          case _ => other.toString
