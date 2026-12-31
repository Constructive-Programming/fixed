package fixed.linker

import java.nio.charset.StandardCharsets
import java.nio.file.{Files, Path}

import fixed.linker.LinkModel.*
import fixed.linker.LinkerJson.{Json, decodeList, decodeMap, decodeObjList, optBool, optNum, optStr, reqField}
import fixed.linker.Selector.ChoiceDecision
import fixed.packages.PackageCodec

/** Reads compiled package artifact directories (`interface.json`, optional `body.json`,
  * optional `package.ll`) per the v1 package contract (`spec/compilation_model.md` §7.1),
  * with no mandatory dependency on the body tier. Supports both the published
  * `fixed-package-interface` v1 schema (`PackageCodec`) and direct linker
  * interface JSON. Also generates LLVM IR symbol-binding aliases (`Rule CM8.2`).
  */
object PackageReader:

  val InterfaceFileName: String = "interface.json"
  val BodyFileName: String = "body.json"
  val LlvmFileName: String = "package.ll"

  /** Read a compiled package directory or a standalone `interface.json` file. */
  def readPackage(path: Path, isRoot: Boolean = false): Either[String, PackageArtifact] =
    val (dir, ifacePath) =
      if Files.isDirectory(path) then (path, path.resolve(InterfaceFileName))
      else (Option(path.toAbsolutePath.getParent).getOrElse(Path.of(".")), path)
    if !Files.isRegularFile(ifacePath) then Left(s"cannot read package interface '$ifacePath'")
    else
      val raw =
        try Right(Files.readString(ifacePath, StandardCharsets.UTF_8))
        catch case e: Exception => Left(s"cannot read package interface '$ifacePath': ${e.getMessage}")
      raw.flatMap { text =>
        val llPath = Option(dir.resolve(LlvmFileName)).filter(Files.isRegularFile(_))
        val bodyPath = Option(dir.resolve(BodyFileName)).filter(Files.isRegularFile(_))
        LinkerJson.parse(text).flatMap(_.asObj).flatMap { fields =>
          if !fields.contains("format") && !fields.contains("exports") && !fields.contains("contentHash") then
            parseInterface(text, isRoot, llPath, bodyPath)
          else
            PackageCodec.readInterface(ifacePath).left.map(_.message).flatMap { iface =>
              if iface.llvmIr.exists(_ != LlvmFileName) || (iface.llvmIr.isDefined && llPath.isEmpty) then
                Left(s"missing or invalid package.ll for ${iface.name}")
              else
                parseInterface(PackageCodec.interfaceJson(iface), isRoot, iface.llvmIr.flatMap(_ => llPath), bodyPath)
                  .map(_.copy(
                    declarations = iface.forImporters.declarations,
                    dependencyHashes = iface.dependencyHashes
                  ))
            }
        }
      }

  def parseInterface(
      text: String,
      isRoot: Boolean = false,
      llvmIrPath: Option[Path] = None,
      bodyPath: Option[Path] = None
  ): Either[String, PackageArtifact] =
    for
      root <- LinkerJson.parse(text).left.map(e => s"malformed package interface JSON: $e")
      fields <- root.asObj
      name <- reqField(fields, "name").flatMap(_.asStr).filterOrElse(_.nonEmpty, "package 'name' must be non-empty")
      ver <- optStr(fields, "versionLabel").map(_.getOrElse("0.1.0"))
      shipBodies <- optBool(fields, "shipBodies").map(_.getOrElse(bodyPath.isDefined))
      fmt <- optStr(fields, "format")
      parsed <-
        if fmt.contains("fixed-package-interface") && fields.contains("exports") then
          parsePackageInterface(fields, name)
        else
          for
            cps <- parseChoicePoints(fields.get("choicePoints"), name)
            params <- parseParamSummaries(fields.get("usageSummaries"))
            cands <- parseCandidates(fields.get("candidates").orElse(fields.get("satisfactions")), name)
            assumed <- decodeList(fields.get("assumedProps"))(_.asStr)
          yield (cps, params, cands, assumed)
      refCosts <- Profile.parseSupplyList(fields.get("referenceCosts"), "")
    yield PackageArtifact(
      name = name,
      versionLabel = ver,
      isRoot = isRoot,
      shipBodies = shipBodies,
      choicePoints = parsed._1,
      paramSummaries = parsed._2,
      candidates = parsed._3,
      referenceCosts = refCosts,
      assumedProps = parsed._4,
      llvmIrPath = llvmIrPath,
      bodyPath = bodyPath
    )

  /** Emit LLVM IR symbol bindings for each choice point's undefined symbols (`Rule CM8.2`).
    * When `standaloneModule` is true, emits a valid standalone LLVM module with `external global`
    * declarations and pointer globals suitable for `llvm-link` / separate `clang` module linking;
    * otherwise emits in-module `alias` definitions.
    */
  def emitBindingIr(decisions: List[ChoiceDecision], standaloneModule: Boolean = false): String =
    val pairs = decisions.flatMap { d =>
      val chosen = d.chosen
      d.choicePoint.undefinedSymbols.flatMap { sym =>
        val target = chosen.tableSymbols.getOrElse(sym, chosen.witnessSymbol)
        Option.when(target.nonEmpty)((d.choicePoint.id, chosen.satisfactionId, chosen.dataType, sym, target))
      }
    }
    val header = "; Fixed application link symbol bindings (Rule CM8.2)\n"
    if standaloneModule then
      val decls = pairs.map(_._5).distinct.map(t => s"@\"$t\" = external global ptr\n").mkString
      val defs = pairs.map((_, _, _, sym, target) => s"@\"$sym\" = global ptr @\"$target\"\n").mkString
      header + decls + defs
    else
      val body = pairs
        .map((cpId, sat, dt, sym, target) => s"; $cpId -> $sat ($dt)\n@\"$sym\" = alias ptr, ptr @\"$target\"\n")
        .mkString
      header + body

  private def parsePackageInterface(
      fields: Map[String, Json],
      pkgName: String
  ): Either[String, (List[ChoicePoint], List[ParamUsageSummary], List[Candidate], List[String])] =
    for
      exportsObj <- reqField(fields, "exports").flatMap(_.asObj)
      dataTypes <- decodeObjList(exportsObj.get("dataTypes")) { (o, _) =>
        for
          repr <- optStr(o, "representation").map(_.getOrElse("cell"))
          name <- reqField(o, "name").flatMap(_.asStr)
          ws <- optStr(o, "witnessSymbol").map(_.getOrElse(""))
          card <- optStr(o, "cardinality").map(_.getOrElse("unknown"))
          props <- decodeObjList(o.get("props")) { (po, _) =>
            for pn <- reqField(po, "name").flatMap(_.asStr); st <- optStr(po, "status") yield (pn, st.getOrElse("open"))
          }
        yield name -> (repr, ws, card, props.collect { case (pn, "assumed") => pn })
      }.map(_.toMap)
      caps <- decodeObjList(exportsObj.get("caps")) { (o, _) =>
        for
          name <- reqField(o, "name").flatMap(_.asStr)
          ms <- decodeObjList(o.get("members"))((mo, _) => reqField(mo, "name").flatMap(_.asStr))
        yield name -> ms
      }.map(_.toMap)
      sats <- decodeObjList(exportsObj.get("satisfies")) { (o, idx) =>
        for
          id <- reqField(o, "identity").flatMap(_.asStr)
          dt <- reqField(o, "typeName").flatMap(_.asStr)
          cap <- reqField(o, "capName").flatMap(_.asStr)
          ts <- optStr(o, "tableSymbol").map(_.getOrElse(""))
          rounds <- optBool(o, "rounds").map(_.contains(true))
          propStatuses <- decodeMap(o.get("propStatuses"))((_, jv) => jv.asStr)
        yield
          val (repr, ws, card, assumed) = dataTypes.getOrElse(dt, ("cell", "", "unknown", Nil))
          val (fp, loc) = if repr.startsWith("imm") then (8.0, 10.0) else (16.0, 6.0)
          val failed = propStatuses.collect { case (p, "failed") => s"prop '$p' failed" }.toList
          Candidate(
            satisfactionId = id,
            dataType = dt,
            packageName = pkgName,
            satisfactionPackage = pkgName,
            declarationOrder = idx,
            satisfiedBounds = Set(cap),
            roundedBounds = Set(cap).filter(_ => rounds),
            failedContracts = failed,
            footprintBytes = fp,
            localityScore = loc,
            cardinality = card,
            witnessSymbol = ws,
            tableSymbols = Option.when(ts.nonEmpty)(cap -> ts).toMap,
            assumedProps = assumed
          )
      }
      uObj <- fields.get("usageSummaries") match
        case None | Some(Json.Null) => Right(Map.empty[String, Json])
        case Some(v)                => v.asObj
      cpUsage <- decodeObjList(uObj.get("choicePoints")) { (o, _) =>
        for
          id <- reqField(o, "id").flatMap(_.asStr)
          methods <- decodeMap(o.get("methods"))((_, jv) => jv.asDouble)
          ctorArgs <- decodeList(o.get("ctorArgTypes"))(_.asStr)
        yield id -> (methods, ctorArgs)
      }.map(_.toMap)
      fnParams <- decodeParamList(uObj.get("fnParams"), "methods", "toPkg", "toFn", "toParam", "weight")
      cps <- decodeObjList(fields.get("choicePoints")) { (o, _) =>
        for
          pos <- optStr(o, "position").map(_.getOrElse("0:0"))
          id <- reqField(o, "id").flatMap(_.asStr)
          decl <- optStr(o, "decl").map(_.getOrElse(id))
          rawBounds <- decodeList(o.get("bounds"))(_.asStr)
          undefs <- decodeList(o.get("undefinedSymbols"))(_.asStr)
        yield
          val baseBounds = rawBounds.map(_.takeWhile(_ != ' ')).distinct
          val (usage, ctorArgs) = cpUsage.getOrElse(id, (Map.empty, Nil))
          ChoicePoint(
            id = id,
            packageName = pkgName,
            declaration = decl,
            position = pos,
            writtenBounds = baseBounds,
            canonicalBounds = baseBounds.sorted,
            capabilityMembers = baseBounds.map(b => b -> caps.getOrElse(b, Nil)).toMap,
            localUsage = usage,
            constructorArgTypes = Option.when(ctorArgs.nonEmpty)(ctorArgs).toList,
            undefinedSymbols = undefs
          )
      }
    yield (cps, fnParams, sats, dataTypes.values.flatMap(_._4).toList.distinct.sorted)

  private def decodeEdges(
      raw: Option[Json],
      pkgKey: String,
      fnKey: String,
      idxKey: String,
      wKey: String
  ): Either[String, List[UsageEdge]] =
    decodeObjList(raw) { (m, _) =>
      for
        pkg <- reqField(m, pkgKey).flatMap(_.asStr)
        fn <- reqField(m, fnKey).flatMap(_.asStr)
        idx <- reqField(m, idxKey).flatMap(_.asNum).map(_.toInt)
        mult <- optNum(m, wKey).map(_.map(_.toDouble).getOrElse(1.0))
      yield UsageEdge(pkg, fn, idx, mult)
    }

  private def parseChoicePoints(raw: Option[Json], pkgName: String): Either[String, List[ChoicePoint]] =
    decodeObjList(raw) { (m, _) =>
      for
        id <- reqField(m, "id").flatMap(_.asStr)
        decl <- optStr(m, "declaration").map(_.getOrElse(id))
        pos <- optStr(m, "position").map(_.getOrElse("0:0"))
        canonical <- decodeList(m.get("canonicalBounds").orElse(m.get("bounds")))(_.asStr)
        written <- decodeList(m.get("writtenBounds"))(_.asStr).map(w => if w.isEmpty then canonical else w)
        capMembers <- decodeMap(m.get("capabilityMembers"))((_, jv) => decodeList(Some(jv))(_.asStr))
        capPkgs <- decodeMap(m.get("capabilityPackages"))((_, jv) => jv.asStr)
        usage <- decodeMap(m.get("localUsage").orElse(m.get("usage")))((_, jv) => jv.asDouble)
        edges <- decodeEdges(m.get("edges"), "targetPackage", "targetFn", "paramIndex", "multiplier")
        ctorArgs <- decodeList(m.get("constructorArgTypes"))(jv => decodeList(Some(jv))(_.asStr))
        lcStr <- optStr(m, "lifetimeClass").map(_.getOrElse("Heap"))
        lc <- LifetimeClass.parse(lcStr)
        sc <- optStr(m, "sizeClass").map(_.getOrElse("default"))
        reqs <- decodeObjList(m.get("requiredCostProps")) { (rm, _) =>
          for
            cap <- reqField(rm, "capability").flatMap(_.asStr)
            mem <- reqField(rm, "member").flatMap(_.asStr)
            st <- optStr(rm, "steps").map(_.map(CostClass.parse))
            nc <- optStr(rm, "netCells").map(_.map(CostClass.parse))
            rb <- optStr(rm, "rawBound")
          yield CostRequirement(cap, mem, st, nc, rb)
        }
        undefs <- decodeList(m.get("undefinedSymbols"))(_.asStr)
        ambig <- decodeList(m.get("ambiguousTypes"))(_.asStr).map(_.toSet)
      yield ChoicePoint(
        id = id,
        packageName = pkgName,
        declaration = decl,
        position = pos,
        writtenBounds = written,
        canonicalBounds = canonical.distinct.sorted,
        capabilityMembers = capMembers,
        capabilityPackages = capPkgs,
        localUsage = usage,
        edges = edges,
        constructorArgTypes = ctorArgs,
        lifetimeClass = lc,
        sizeClass = sc,
        requiredCostProps = reqs,
        undefinedSymbols = undefs,
        ambiguousTypes = ambig
      )
    }

  private def decodeParamList(
      raw: Option[Json],
      usageKey: String,
      pkgKey: String,
      fnKey: String,
      idxKey: String,
      wKey: String
  ): Either[String, List[ParamUsageSummary]] =
    decodeObjList(raw) { (m, _) =>
      for
        fn <- reqField(m, "fnName").flatMap(_.asStr)
        idx <- reqField(m, "paramIndex").flatMap(_.asNum).map(_.toInt)
        usage <- decodeMap(m.get(usageKey))((_, jv) => jv.asDouble)
        edges <- decodeEdges(m.get("edges"), pkgKey, fnKey, idxKey, wKey)
      yield ParamUsageSummary(fn, idx, usage, edges)
    }

  private def parseParamSummaries(raw: Option[Json]): Either[String, List[ParamUsageSummary]] =
    decodeParamList(raw, "usage", "targetPackage", "targetFn", "paramIndex", "multiplier")

  private def parseCandidates(raw: Option[Json], pkgName: String): Either[String, List[Candidate]] =
    decodeObjList(raw) { (m, idx) =>
      for
        satId <- reqField(m, "satisfactionId").flatMap(_.asStr)
        dt <- reqField(m, "dataType").flatMap(_.asStr)
        dtPkg <- optStr(m, "packageName").map(_.getOrElse(pkgName))
        satPkg <- optStr(m, "satisfactionPackage").map(_.getOrElse(pkgName))
        order <- optNum(m, "declarationOrder").map(_.map(_.toInt).getOrElse(idx))
        builtin <- optBool(m, "isBuiltin").map(_.getOrElse(false))
        bounds <- decodeList(m.get("satisfiedBounds"))(_.asStr).map(_.toSet)
        rounded <- decodeList(m.get("roundedBounds"))(_.asStr).map(_.toSet)
        refProps <- decodeMap(m.get("refinementProps"))((_, jv) => jv.asStr).map(_.toList.sortBy(_._1))
        claims <- decodeObjList(m.get("costClaims")) { (cm, _) =>
          for
            mem <- reqField(cm, "member").flatMap(_.asStr)
            st <- optStr(cm, "steps").map(_.map(CostClass.parse).getOrElse(CostClass.Other))
            nc <- optStr(cm, "netCells").map(_.map(CostClass.parse).getOrElse(CostClass.Other))
            status <- optStr(cm, "status").map(_.getOrElse("open"))
            rb <- optStr(cm, "rawBound")
          yield CostClaim(mem, st, nc, status, rb)
        }
        failed <- decodeList(m.get("failedContracts"))(_.asStr)
        refFields <- m.get("refinedFieldTypes") match
          case None | Some(Json.Null) => Right(None)
          case some                   => decodeList(some)(_.asStr).map(Some(_))
        fp <- optNum(m, "footprintBytes").map(_.map(_.toDouble).getOrElse(16.0))
        loc <- optNum(m, "localityScore").map(_.map(_.toDouble).getOrElse(5.0))
        charge <- optNum(m, "packedCopyOutCharge").map(_.map(_.toDouble).getOrElse(0.0))
        card <- optStr(m, "cardinality").map(_.getOrElse("unknown"))
        ws <- optStr(m, "witnessSymbol").map(_.getOrElse(""))
        ts <- decodeMap(m.get("tableSymbols"))((_, jv) => jv.asStr)
        assumed <- decodeList(m.get("assumedProps"))(_.asStr)
      yield Candidate(
        satisfactionId = satId,
        dataType = dt,
        packageName = dtPkg,
        satisfactionPackage = satPkg,
        declarationOrder = order,
        isBuiltin = builtin,
        satisfiedBounds = bounds,
        roundedBounds = rounded,
        refinementProps = refProps,
        costClaims = claims,
        failedContracts = failed,
        refinedFieldTypes = refFields,
        footprintBytes = fp,
        localityScore = loc,
        packedCopyOutCharge = charge,
        cardinality = card,
        witnessSymbol = ws,
        tableSymbols = ts,
        assumedProps = assumed
      )
    }
