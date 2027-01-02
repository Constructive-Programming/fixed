package fixed.packages

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, StandardCopyOption}

import scala.util.Using

import fixed.ast.ResumptionKind
import fixed.json.ArtifactJson
import fixed.json.ArtifactJson.*
import fixed.qtt.PortableType

/** Deterministic versioned reader/writer contract for Fixed package manifests (`fixed.json`),
  * interface tiers (`interface.json`), and optional body tiers (`body.json`).
  */
object PackageCodec:

  val ManifestFile = "fixed.json"
  val InterfaceFile = "interface.json"
  val BodyFile = "body.json"
  val LlvmFile = "package.ll"

  val ManifestFormat = "fixed-package-manifest"
  val InterfaceFormat = "fixed-package-interface"
  val BodyFormat = "fixed-package-body"
  val FormatVersion = 1L

  /** The version of a body tier with a [[FuseTier]]; one without it has [[FormatVersion]]. Version 2 had another part, and that of
    * version 3 does not say what its derived members are: no link reads them now.
    */
  val FuseVersion = 4L

  private val validPkgName = "^[a-zA-Z_][a-zA-Z0-9_]*(\\.[a-zA-Z_][a-zA-Z0-9_]*)*$".r

  /** Read and validate a `fixed.json` manifest (accepts either a directory or a file path). */
  def readManifest(path: Path): Either[PackageError, PackageManifest] =
    val normPath = resolveFile(path, ManifestFile).toAbsolutePath.normalize
    val rootDir = Option(normPath.getParent).getOrElse(Path.of(".").toAbsolutePath.normalize)
    try readJsonObject(normPath, ManifestFormat, isManifest = true).flatMap(decodeManifest(normPath, rootDir, _))
    catch case e: java.nio.file.InvalidPathException => Left(PackageError.InvalidManifest(normPath, e.getReason))

  private def decodeManifest(
      manifestPath: Path,
      rootDir: Path,
      fs: Map[String, Value]
  ): Either[PackageError, PackageManifest] =
    val allowed =
      Set("format", "version", "name", "versionLabel", "sources", "dependencies", "prover-steps", "ship-bodies")
    val unknown = fs.keySet.diff(allowed)
    if unknown.nonEmpty then
      Left(PackageError.InvalidManifest(manifestPath, s"unknown field(s): ${unknown.toList.sorted.mkString(", ")}"))
    else
      for
        name <- str(fs, "name").filter(validPkgName.matches)
          .toRight(PackageError.InvalidManifest(manifestPath, "invalid or missing `name`"))
        versionLabel <- fs.get("versionLabel") match
          case None                             => Right("0.1.0")
          case Some(Value.Str(s)) if s.nonEmpty => Right(s)
          case _ => Left(PackageError.InvalidManifest(manifestPath, "`versionLabel` must be a non-empty string"))
        relSources <- listField(fs, "sources") { case Value.Str(s) if s.nonEmpty => Some(s); case _ => None }
          .filter(_.nonEmpty)
          .toRight(PackageError.InvalidManifest(manifestPath, "`sources` must be a non-empty array of strings"))
        _ <- if relSources.distinct.size == relSources.size then Right(())
        else Left(PackageError.InvalidManifest(manifestPath, "duplicate entries in `sources`"))
        resolvedSources = relSources.map(r => rootDir.resolve(r).normalize)
        _ <- resolvedSources.find(p => !Files.isRegularFile(p)) match
          case Some(missing) => Left(PackageError.InvalidManifest(manifestPath, s"source file not found: $missing"))
          case None          => Right(())
        deps <- fs.get("dependencies") match
          case None                 => Right(Map.empty[String, Path])
          case Some(Value.Obj(dfs)) =>
            dfs.foldLeft[Either[PackageError, Map[String, Path]]](Right(Map.empty)) {
              case (acc, (k, Value.Str(v))) if validPkgName.matches(k) && v.nonEmpty =>
                acc.flatMap { m =>
                  if k == name then Left(PackageError.CyclicDependency(List(name, name)))
                  else Right(m.updated(k, rootDir.resolve(v).normalize))
                }
              case (_, (k, _)) => Left(PackageError.InvalidManifest(manifestPath, s"invalid dependency entry `$k`"))
            }
          case _ => Left(PackageError.InvalidManifest(manifestPath, "`dependencies` must be an object"))
        proverSteps <- fs.get("prover-steps") match
          case None | Some(Value.Null)      => Right(None)
          case Some(Value.Num(n)) if n >= 0 => Right(Some(n))
          case _ => Left(PackageError.InvalidManifest(manifestPath, "`prover-steps` must be a non-negative integer"))
        shipBodies <- fs.get("ship-bodies") match
          case None                => Right(true)
          case Some(Value.Bool(b)) => Right(b)
          case _ => Left(PackageError.InvalidManifest(manifestPath, "`ship-bodies` must be a boolean"))
      yield PackageManifest(
        manifestPath,
        rootDir,
        name,
        versionLabel,
        resolvedSources,
        relSources,
        deps,
        proverSteps,
        shipBodies
      )

  /** Write a compiled package artifact deterministically into `outDir`. */
  def writePackage(outDir: Path, artifact: PackageArtifact): Either[PackageError, PackageArtifact] =
    try
      Files.createDirectories(outDir)
      val bodyOpt = if artifact.interface.shipBodies then artifact.body else None
      val bodyHash = bodyOpt.map(canonicalBodyHash)
      val llvmFile = artifact.llvmIr.map(_ => LlvmFile)
      val baseIface = artifact.interface.copy(bodyHash = bodyHash, llvmIr = llvmFile)
      val finalIface = baseIface.copy(contentHash = canonicalInterfaceHash(baseIface))
      val finalBody = bodyOpt.map(_.copy(interfaceHash = finalIface.contentHash))
      val finalArtifact = PackageArtifact(finalIface, finalBody, artifact.llvmIr)
      for
        _ <- finalBody match
          case Some(b) => writeAtomic(outDir.resolve(BodyFile), render(encodeBody(b)) + "\n")
          case None    => Files.deleteIfExists(outDir.resolve(BodyFile)); Right(())
        _ <- artifact.llvmIr match
          case Some(ir) => writeAtomic(outDir.resolve(LlvmFile), ir)
          case None     => Files.deleteIfExists(outDir.resolve(LlvmFile)); Right(())
        _ <- writeAtomic(outDir.resolve(InterfaceFile), interfaceJson(finalIface) + "\n")
      yield finalArtifact
    catch
      case e: java.io.IOException => Left(PackageError.OutputError(outDir, Option(e.getMessage).getOrElse(e.toString)))

  /** Read and integrity-check an `interface.json` (accepts a directory or direct file path). */
  def readInterface(path: Path): Either[PackageError, InterfaceTier] =
    val file = resolveFile(path, InterfaceFile)
    for
      fs <- readJsonObject(file, InterfaceFormat, isManifest = false)
      iface <- decodeInterface(fs).toRight(PackageError.InvalidArtifact(file, "missing or invalid interface fields"))
      expected = canonicalInterfaceHash(iface)
      _ <- if iface.contentHash == expected then Right(())
      else
        Left(PackageError.InvalidArtifact(
          file,
          s"interface contentHash mismatch (found ${iface.contentHash}, expected $expected)"
        ))
    yield iface

  /** Read and validate a `body.json` (accepts a directory or direct file path). */
  def readBody(path: Path, expectedInterface: Option[InterfaceTier] = None): Either[PackageError, BodyTier] =
    val file = resolveFile(path, BodyFile)
    for
      fs <- readJsonObject(file, BodyFormat, isManifest = false, latest = FuseVersion)
      body <- decodeBody(fs).toRight(PackageError.InvalidArtifact(file, "missing or invalid body fields"))
      _ <- expectedInterface match
        case None        => Right(())
        case Some(iface) =>
          if body.pkg != iface.name then
            Left(PackageError.StaleArtifact(
              file,
              s"body package `${body.pkg}` does not match interface `${iface.name}`"
            ))
          else if body.interfaceHash != iface.contentHash then
            Left(PackageError.StaleArtifact(
              file,
              s"body interfaceHash `${body.interfaceHash}` does not match interface `${iface.contentHash}`"
            ))
          else if !iface.bodyHash.contains(canonicalBodyHash(body)) then
            Left(PackageError.StaleArtifact(file, "body content digest does not match interface bodyHash"))
          else if body.bodies.exists(b => b.bodyHash != hashOf(b.fn)) then
            Left(PackageError.StaleArtifact(file, "a function does not match its bodyHash"))
          else Right(())
    yield body

  /** Whether the body tier in `dir` may have a [[FuseTier]]: not if it begins as one of an older version, which spares a
    * link to read the rest. One that cannot be read may have one: [[readPackage]] reports it.
    */
  def hasEarly(dir: Path): Boolean =
    def start(version: Long) = s"""{"format":"$BodyFormat","version":$version,""".getBytes(UTF_8)
    !Using(Files.newInputStream(dir.resolve(BodyFile)))(_.readNBytes(start(FormatVersion).length)).toOption
      .exists(bytes => (FormatVersion until FuseVersion).exists(v => start(v).sameElements(bytes)))

  /** Read a complete compiled package from `dir`. */
  def readPackage(dir: Path): Either[PackageError, PackageArtifact] =
    for
      iface <- readInterface(dir)
      body <-
        if !iface.shipBodies then Right(None)
        else
          val bp = dir.resolve(BodyFile)
          if !Files.isRegularFile(bp) then Left(PackageError.MissingBodyTier(bp))
          else readBody(bp, Some(iface)).map(Some(_))
      llvm <- iface.llvmIr match
        case Some(LlvmFile) if Files.isRegularFile(dir.resolve(LlvmFile)) =>
          readText(dir.resolve(LlvmFile)).map(Some(_))
        case Some(_) => Left(PackageError.StaleArtifact(dir, "missing or invalid package.ll"))
        case None    => Right(None)
    yield PackageArtifact(iface, body, llvm)

  /** Canonical hash of `iface` excluding `contentHash` itself. */
  def canonicalInterfaceHash(iface: InterfaceTier): String = sha256(render(encodeInterfacePayload(iface)))

  /** The `bodyHash` of `fn` (Rule CM7.3). */
  def hashOf(fn: fixed.backend.Fn): String = sha256(render(CoreCodec.encodeFn(fn)))

  /** Canonical hash of `body` excluding `interfaceHash`. */
  def canonicalBodyHash(body: BodyTier): String = sha256(render(encodeBodyPayload(body)))

  private def resolveFile(path: Path, defaultName: String): Path =
    if Files.isDirectory(path) then path.resolve(defaultName) else path

  private def readJsonObject(
      file: Path,
      expectedFormat: String,
      isManifest: Boolean,
      latest: Long = FormatVersion
  ): Either[PackageError, Map[String, Value]] =
    def bad(msg: String) =
      if isManifest then PackageError.InvalidManifest(file, msg) else PackageError.InvalidArtifact(file, msg)
    for
      text <- readText(file)
      fs <- parse(text).flatMap(asObj).toRight(bad("malformed JSON"))
      fmt <- str(fs, "format").toRight(bad("missing `format`"))
      _ <-
        if fmt == expectedFormat then Right(()) else Left(bad(s"unexpected format `$fmt` (expected `$expectedFormat`)"))
      ver <- num(fs, "version").toRight(bad("missing `version`"))
      _ <- if ver == FormatVersion || ver == latest then Right(())
      else Left(PackageError.UnsupportedVersion(file, fmt, ver))
    yield fs

  private def readText(path: Path): Either[PackageError, String] =
    try Right(Files.readString(path, UTF_8))
    catch case e: java.io.IOException => Left(PackageError.IoError(path, Option(e.getMessage).getOrElse(e.toString)))

  private def writeAtomic(target: Path, content: String): Either[PackageError, Unit] =
    val tmp = target.resolveSibling(s"${target.getFileName}.${java.util.UUID.randomUUID()}.tmp")
    try
      Files.writeString(tmp, content, UTF_8)
      val _ = Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING, StandardCopyOption.ATOMIC_MOVE)
      Right(())
    catch
      case _: java.nio.file.AtomicMoveNotSupportedException =>
        val _ = Files.move(tmp, target, StandardCopyOption.REPLACE_EXISTING)
        Right(())
      case e: java.io.IOException =>
        Files.deleteIfExists(tmp)
        Left(PackageError.OutputError(target, Option(e.getMessage).getOrElse(e.toString)))

  private def wrapHeader(
      format: String,
      hashField: (String, String),
      payload: Value,
      version: Long = FormatVersion
  ): Value =
    val body = payload match
      case Value.Obj(fs) => fs
      case _             => Nil
    Value.Obj(("format" -> Value.Str(format)) :: ("version" -> Value.Num(version)) ::
      (hashField._1 -> Value.Str(hashField._2)) :: body)

  private[fixed] def interfaceJson(i: InterfaceTier): String = render(encodeInterface(i))

  private def encodeInterface(i: InterfaceTier): Value =
    wrapHeader(InterfaceFormat, "contentHash" -> i.contentHash, encodeInterfacePayload(i))

  private def encodeInterfacePayload(i: InterfaceTier): Value =
    obj(
      "name" -> Value.Str(i.name),
      "versionLabel" -> Value.Str(i.versionLabel),
      "sourceHashes" -> encodeMap(i.sourceHashes)(Value.Str(_)),
      "dependencyHashes" -> encodeMap(i.dependencyHashes)(encodeMap(_)(Value.Str(_))),
      "shipBodies" -> Value.Bool(i.shipBodies),
      "bodyHash" -> optStr(i.bodyHash),
      "llvmIr" -> optStr(i.llvmIr),
      "effectImports" -> encodeMap(i.effectImports)(Value.Str(_)),
      "exports" -> encodeExports(i.exports),
      "choicePoints" -> Value.Arr(i.choicePoints.sortBy(_.id).map(encodeChoicePoint)),
      "usageSummaries" -> encodeUsageSummaries(i.usageSummaries),
      "referenceCosts" ->
        Value.Arr(i.referenceCosts.sortBy(r => (r.satisfaction, r.method, r.sizeClass, r.target)).map(encodeRefCost)),
      "propCounts" -> obj(
        "proved" -> Value.Num(i.propCounts.proved),
        "assumed" -> Value.Num(i.propCounts.assumed),
        "open" -> Value.Num(i.propCounts.open),
        "failed" -> Value.Num(i.propCounts.failed)
      )
    ) match
      case Value.Obj(fs) if i.bodies.nonEmpty => Value.Obj(fs :+ ("bodies" -> encodeMap(i.bodies)(Value.Str(_))))
      case all                                => all

  private def decodeInterface(fs: Map[String, Value]): Option[InterfaceTier] =
    for
      name <- str(fs, "name")
      versionLabel <- str(fs, "versionLabel")
      contentHash <- str(fs, "contentHash")
      sourceHashes <- strMap(fs, "sourceHashes")
      depHashes <- mapField(fs, "dependencyHashes")(v => strMap(Map("of" -> v), "of"))
      shipBodies <- bool(fs, "shipBodies")
      bodyHash <- optStrField(fs, "bodyHash")
      llvmIr <- optStrField(fs, "llvmIr")
      imports <- strMap(fs, "effectImports")
      exports <- fs.get("exports").flatMap(decodeExports)
      cps <- listField(fs, "choicePoints")(decodeChoicePoint)
      usage <- fs.get("usageSummaries").flatMap(decodeUsageSummaries)
      refCosts <- listField(fs, "referenceCosts")(decodeRefCost)
      pcFs <- fs.get("propCounts").flatMap(asObj)
      proved <- num(pcFs, "proved")
      assumed <- num(pcFs, "assumed")
      open <- num(pcFs, "open")
      failed <- num(pcFs, "failed")
      bodies <- if fs.contains("bodies") then strMap(fs, "bodies") else Some(Map.empty[String, String])
    yield InterfaceTier(
      name,
      versionLabel,
      contentHash,
      sourceHashes,
      depHashes,
      shipBodies,
      bodyHash,
      llvmIr,
      exports,
      cps,
      usage,
      refCosts,
      PropCounts(proved.toInt, assumed.toInt, open.toInt, failed.toInt),
      imports,
      bodies
    )

  private[packages] def exportsJson(e: PackageExports): String = render(encodeExports(e))

  private def encodeExports(e: PackageExports): Value =
    obj(
      "fns" -> Value.Arr(e.fns.sortBy(_.name).map(encodeFnExport)),
      "dataTypes" -> Value.Arr(e.dataTypes.sortBy(_.name).map(encodeDataExport)),
      "caps" -> Value.Arr(e.caps.sortBy(_.name).map(encodeCapExport)),
      "effects" -> Value.Arr(e.effects.sortBy(_.name).map(encodeEffectExport)),
      "typeAliases" -> Value.Arr(e.typeAliases.sortBy(_.name).map(encodeAliasExport)),
      "satisfies" -> Value.Arr(e.satisfies.sortBy(_.identity).map(encodeSatisfiesExport))
    )

  private def decodeExports(v: Value): Option[PackageExports] =
    for
      fs <- asObj(v)
      fns <- listField(fs, "fns")(decodeFnExport)
      datas <- listField(fs, "dataTypes")(decodeDataExport)
      caps <- listField(fs, "caps")(decodeCapExport)
      effects <- listField(fs, "effects")(decodeEffectExport)
      aliases <- listField(fs, "typeAliases")(decodeAliasExport)
      sats <- listField(fs, "satisfies")(decodeSatisfiesExport)
    yield PackageExports(fns, datas, caps, effects, aliases, sats)

  private def encodeParam(p: ParamSpec): Value =
    val base = List("name" -> Value.Str(p.name), "tpe" -> Value.Str(p.tpe), "defaulted" -> Value.Bool(p.defaulted))
    obj((if p.consume then base :+ ("consume" -> Value.Bool(true)) else base)*)

  private def decodeParam(v: Value): Option[ParamSpec] =
    for
      fs <- asObj(v); n <- str(fs, "name"); t <- str(fs, "tpe"); d <- bool(fs, "defaulted")
      c <- optBool(fs, "consume")
    yield ParamSpec(n, t, d, c)

  /** Optional boolean field: absent means `false` (artifacts written before the field existed). */
  private def optBool(fs: Map[String, Value], k: String): Option[Boolean] =
    if fs.contains(k) then bool(fs, k) else Some(false)

  private def encodeOwnership(c: OwnershipContract): Value =
    obj(
      "params" -> Value.Arr(c.params.map(p =>
        obj(
          "name" -> Value.Str(p.name),
          "mode" -> Value.Str(p.mode),
          "consume" -> Value.Bool(p.consume),
          "affineOnly" -> Value.Bool(p.affineOnly)
        )
      )),
      "returnsOwned" -> Value.Bool(c.returnsOwned),
      "cleanupTypeParams" -> strArr(c.cleanupTypeParams),
      "cleanupEffects" -> strArr(c.cleanupEffects),
      "projects" -> strArr(c.projects),
      "suppresses" -> Value.Arr(c.suppresses.map(sp =>
        obj("effect" -> encodePortable(sp.effect), "payload" -> encodePortable(sp.payload))
      )),
      "nonMultishotRowVars" -> Value.Arr(c.nonMultishotRowVars.map { (row, held) =>
        held.fold[Value](Value.Str(row))(p => obj("row" -> Value.Str(row), "holds" -> Value.Str(p)))
      }),
      "memberUses" -> Value.Arr(c.memberUses.map((p, m, hands) =>
        obj("param" -> Value.Str(p), "member" -> Value.Str(m), "hands" -> strArr(hands))
      ))
    )

  private def encodePortable(t: PortableType): Value = t match
    case PortableType.Param(n)      => obj("param" -> Value.Str(n))
    case PortableType.Prim(n)       => obj("prim" -> Value.Str(n))
    case PortableType.Unit          => obj("unit" -> Value.Bool(true))
    case PortableType.Tuple(ts)     => obj("tuple" -> Value.Arr(ts.map(encodePortable)))
    case PortableType.Ref(m, n, as) =>
      obj("module" -> Value.Str(m), "name" -> Value.Str(n), "args" -> Value.Arr(as.map(encodePortable)))

  /** Exactly one of the shapes [[encodePortable]] writes; anything else is malformed. */
  private def decodePortable(v: Value): Option[PortableType] =
    asObj(v).flatMap { fs =>
      fs.keySet.toList.sorted match
        case List("param")                  => str(fs, "param").map(PortableType.Param(_))
        case List("prim")                   => str(fs, "prim").map(PortableType.Prim(_))
        case List("unit")                   => bool(fs, "unit").filter(identity).map(_ => PortableType.Unit)
        case List("tuple")                  => listField(fs, "tuple")(decodePortable).map(PortableType.Tuple(_))
        case List("args", "module", "name") => decodeRef(v)
        case _                              => None
    }

  private def decodeRef(v: Value): Option[PortableType.Ref] =
    for
      fs <- asObj(v); m <- str(fs, "module"); n <- str(fs, "name"); as <- listField(fs, "args")(decodePortable)
    yield PortableType.Ref(m, n, as)

  private def decodeOwnership(v: Value): Option[OwnershipContract] =
    for
      fs <- asObj(v)
      ps <- listField(fs, "params")(pv =>
        for
          pfs <- asObj(pv); n <- str(pfs, "name"); m <- str(pfs, "mode"); c <- bool(pfs, "consume")
          a <- bool(pfs, "affineOnly")
        yield OwnershipParam(n, m, c, a)
      )
      ro <- bool(fs, "returnsOwned"); ctp <- strListField(fs, "cleanupTypeParams")
      ce <- strListField(fs, "cleanupEffects")

      /** Required: an artifact that omits them could hide a suppressed payload from the receiving clause. */
      pr <- strListField(fs, "projects")
      sp <- listField(fs, "suppresses")(sv =>
        for sfs <- asObj(sv); e <- sfs.get("effect").flatMap(decodeRef); p <- sfs.get("payload").flatMap(decodePortable)
        yield SuppressedPayload(e, p)
      )
      nrv <- fs.get("nonMultishotRowVars") match
        case None                => Some(Nil)
        case Some(Value.Arr(xs)) =>
          traverse(xs) {
            case Value.Str(s) => Some(s -> None)
            case Value.Obj(o) => for row <- str(o.toMap, "row"); p <- str(o.toMap, "holds") yield row -> Some(p)
            case _            => None
          }
        case _ => None
      uses <-
        if !fs.contains("memberUses") then Some(Nil)
        else
          listField(fs, "memberUses")(uv =>
            for ufs <- asObj(uv); p <- str(ufs, "param"); m <- str(ufs, "member"); hs <- strListField(ufs, "hands")
            yield (p, m, hs)
          )
    yield OwnershipContract(ps, ro, ctp, ce, pr, sp, nrv, uses)

  /** `"ownership"`: absent or `null` means no summary was exported. */
  private def optOwnership(fs: Map[String, Value]): Option[Option[OwnershipContract]] = fs.get("ownership") match
    case None | Some(Value.Null) => Some(None)
    case Some(v)                 => decodeOwnership(v).map(Some(_))

  private def encodeDemand(d: ParamDemandFact): Value =
    obj(
      "param" -> Value.Str(d.param),
      "root" -> Value.Str(d.root),
      "parts" -> encodeMap(d.parts)(Value.Str(_)),
      "escape" -> Value.Str(d.escape)
    )

  private def decodeDemand(v: Value): Option[ParamDemandFact] =
    for
      fs <- asObj(v); p <- str(fs, "param"); r <- str(fs, "root"); pts <- strMap(fs, "parts"); esc <- str(fs, "escape")
    yield ParamDemandFact(p, r, pts, esc)

  private def encodeVersion(ev: ExportedVersion): Value =
    obj(
      "key" -> Value.Str(ev.key),
      "symbol" -> Value.Str(ev.symbol),
      "demands" -> Value.Arr(ev.demands.map(encodeDemand)),
      "classPolymorphic" -> Value.Bool(ev.classPolymorphic),
      "resultWitness" -> Value.Str(ev.resultWitness),
      "fip" -> Value.Str(ev.fip)
    )

  private def decodeVersion(v: Value): Option[ExportedVersion] =
    for
      fs <- asObj(v); k <- str(fs, "key"); sym <- str(fs, "symbol")
      ds <- listField(fs, "demands")(decodeDemand)
      cp <- bool(fs, "classPolymorphic"); rw <- str(fs, "resultWitness"); fip <- str(fs, "fip")
    yield ExportedVersion(k, sym, ds, cp, rw, fip)

  private def encodeFnExport(f: ExportedFn): Value =
    obj(
      "name" -> Value.Str(f.name),
      "symbol" -> Value.Str(f.symbol),
      "typeParams" -> strArr(f.typeParams),
      "params" -> Value.Arr(f.params.map(encodeParam)),
      "returnType" -> Value.Str(f.returnType),
      "effects" -> strArr(f.effects),
      "fip" -> Value.Str(f.fip),
      "floor" -> encodeVersion(f.floor),
      "versions" -> Value.Arr(f.versions.sortBy(_.key).map(encodeVersion)),
      "cardinality" -> Value.Str(f.cardinality),
      "costContracts" -> strArr(f.costContracts),
      "contentHash" -> Value.Str(f.contentHash),
      "ownership" -> f.ownership.fold[Value](Value.Null)(encodeOwnership),
      "constant" -> f.constant.fold[Value](Value.Null)(Value.Str(_)),
      "needs" -> strArr(f.needs.map((i, m) => s"$i.$m"))
    )

  private def decodeDeclHeader(v: Value): Option[(Map[String, Value], String, List[String], String)] =
    for fs <- asObj(v); n <- str(fs, "name"); tps <- strListField(fs, "typeParams"); ch <- str(fs, "contentHash")
    yield (fs, n, tps, ch)

  private def decodeFnExport(v: Value): Option[ExportedFn] =
    for
      (fs, name, tps, ch) <- decodeDeclHeader(v)
      sym <- str(fs, "symbol"); ps <- listField(fs, "params")(decodeParam); ret <- str(fs, "returnType")
      fx <- strListField(fs, "effects"); fip <- str(fs, "fip"); floor <- fs.get("floor").flatMap(decodeVersion)
      vers <- listField(fs, "versions")(decodeVersion); card <- str(fs, "cardinality");
      costs <- strListField(fs, "costContracts"); own <- optOwnership(fs)
      needs <- strListField(fs, "needs").map(_.flatMap {
        case s"$i.$e" => i.toIntOption.zip(e.toIntOption); case _ => None
      })
    yield ExportedFn(name, sym, tps, ps, ret, fx, fip, floor, vers, card, costs, ch, own, str(fs, "constant"), needs)

  private def encodePropExpr(e: TypedPropExpr): Value = e match
    case TypedPropExpr.IntLit(v, t)       => tagged("int", "value" -> Value.Str(v), "tpe" -> Value.Str(t))
    case TypedPropExpr.BoolLit(v, t)      => tagged("bool", "value" -> Value.Bool(v), "tpe" -> Value.Str(t))
    case TypedPropExpr.StrLit(v, t)       => tagged("str", "value" -> Value.Str(v), "tpe" -> Value.Str(t))
    case TypedPropExpr.UnitLit(t)         => tagged("unit", "tpe" -> Value.Str(t))
    case TypedPropExpr.Var(n, t)          => tagged("var", "name" -> Value.Str(n), "tpe" -> Value.Str(t))
    case TypedPropExpr.BinOp(op, l, r, t) =>
      tagged(
        "binop",
        "op" -> Value.Str(op),
        "left" -> encodePropExpr(l),
        "right" -> encodePropExpr(r),
        "tpe" -> Value.Str(t)
      )
    case TypedPropExpr.UnaryOp(op, o, t) =>
      tagged("unary", "op" -> Value.Str(op), "operand" -> encodePropExpr(o), "tpe" -> Value.Str(t))
    case TypedPropExpr.If(c, th, el, t) =>
      tagged(
        "if",
        "cond" -> encodePropExpr(c),
        "thenBranch" -> encodePropExpr(th),
        "elseBranch" -> encodePropExpr(el),
        "tpe" -> Value.Str(t)
      )
    case TypedPropExpr.Call(cal, as, t) =>
      tagged("call", "callee" -> Value.Str(cal), "args" -> propArgs(as), "tpe" -> Value.Str(t))
    case TypedPropExpr.Method(rec, m, as, t) =>
      tagged(
        "method",
        "receiver" -> encodePropExpr(rec),
        "method" -> Value.Str(m),
        "args" -> propArgs(as),
        "tpe" -> Value.Str(t)
      )
    case TypedPropExpr.Field(rec, f, t) =>
      tagged("field", "receiver" -> encodePropExpr(rec), "field" -> Value.Str(f), "tpe" -> Value.Str(t))
    case TypedPropExpr.Forall(bs, st, body, t) =>
      tagged(
        "forall",
        "binders" -> Value.Arr(bs.map(b => obj("name" -> Value.Str(b.name), "tpe" -> Value.Str(b.tpe)))),
        "suchThat" -> st.fold[Value](Value.Null)(encodePropExpr),
        "body" -> encodePropExpr(body),
        "tpe" -> Value.Str(t)
      )
    case TypedPropExpr.Implies(a, c, t) =>
      tagged("implies", "antecedent" -> encodePropExpr(a), "consequent" -> encodePropExpr(c), "tpe" -> Value.Str(t))
    case TypedPropExpr.Raw(src, t) => tagged("raw", "source" -> Value.Str(src), "tpe" -> Value.Str(t))

  private def propArgs(as: List[TypedPropExpr]): Value = Value.Arr(as.map(encodePropExpr))

  private def decodePropExpr(v: Value): Option[TypedPropExpr] =
    asObj(v).flatMap { fs =>
      for
        k <- str(fs, "kind"); t <- str(fs, "tpe")
        e <- k match
          case "int"   => str(fs, "value").map(TypedPropExpr.IntLit(_, t))
          case "bool"  => bool(fs, "value").map(TypedPropExpr.BoolLit(_, t))
          case "str"   => str(fs, "value").map(TypedPropExpr.StrLit(_, t))
          case "unit"  => Some(TypedPropExpr.UnitLit(t))
          case "var"   => str(fs, "name").map(TypedPropExpr.Var(_, t))
          case "binop" =>
            for
              op <- str(fs, "op"); l <- fs.get("left").flatMap(decodePropExpr);
              r <- fs.get("right").flatMap(decodePropExpr)
            yield TypedPropExpr.BinOp(op, l, r, t)
          case "unary" =>
            for op <- str(fs, "op"); o <- fs.get("operand").flatMap(decodePropExpr)
            yield TypedPropExpr.UnaryOp(op, o, t)
          case "if" =>
            for
              c <- fs.get("cond").flatMap(decodePropExpr); th <- fs.get("thenBranch").flatMap(decodePropExpr);
              el <- fs.get("elseBranch").flatMap(decodePropExpr)
            yield TypedPropExpr.If(c, th, el, t)
          case "call" =>
            for c <- str(fs, "callee"); as <- listField(fs, "args")(decodePropExpr) yield TypedPropExpr.Call(c, as, t)
          case "method" =>
            for
              r <- fs.get("receiver").flatMap(decodePropExpr); m <- str(fs, "method");
              as <- listField(fs, "args")(decodePropExpr)
            yield TypedPropExpr.Method(r, m, as, t)
          case "field" =>
            for r <- fs.get("receiver").flatMap(decodePropExpr); f <- str(fs, "field")
            yield TypedPropExpr.Field(r, f, t)
          case "forall" =>
            for
              bs <- listField(fs, "binders")(bv =>
                for bfs <- asObj(bv); bn <- str(bfs, "name"); bt <- str(bfs, "tpe") yield PropBinder(bn, bt)
              )
              st <- fs.get("suchThat") match
                case Some(Value.Null) | None => Some(None)
                case Some(sv)                => decodePropExpr(sv).map(Some(_))
              body <- fs.get("body").flatMap(decodePropExpr)
            yield TypedPropExpr.Forall(bs, st, body, t)
          case "implies" =>
            for a <- fs.get("antecedent").flatMap(decodePropExpr); c <- fs.get("consequent").flatMap(decodePropExpr)
            yield TypedPropExpr.Implies(a, c, t)
          case "raw" => str(fs, "source").map(TypedPropExpr.Raw(_, t))
          case _     => None
      yield e
    }

  private def encodeProp(p: TypedProp): Value =
    obj(
      "name" -> Value.Str(p.name),
      "assumed" -> Value.Bool(p.assumed),
      "status" -> Value.Str(p.status),
      "expr" -> encodePropExpr(p.expr)
    )

  private def decodeProp(v: Value): Option[TypedProp] =
    for
      fs <- asObj(v); n <- str(fs, "name"); a <- bool(fs, "assumed"); s <- str(fs, "status");
      e <- fs.get("expr").flatMap(decodePropExpr)
    yield TypedProp(n, a, s, e)

  private def encodeDataExport(d: ExportedData): Value =
    obj(
      "name" -> Value.Str(d.name),
      "typeParams" -> strArr(d.typeParams),
      "variants" -> Value.Arr(d.variants.map(vt =>
        obj("name" -> Value.Str(vt.name), "fields" -> Value.Arr(vt.fields.map(encodeParam)))
      )),
      "representation" -> Value.Str(d.representation),
      "witnessSymbol" -> Value.Str(d.witnessSymbol),
      "accessorSymbols" -> strArr(d.accessorSymbols),
      "cardinality" -> Value.Str(d.cardinality),
      "props" -> Value.Arr(d.props.map(encodeProp)),
      "contentHash" -> Value.Str(d.contentHash)
    )

  private def decodeDataExport(v: Value): Option[ExportedData] =
    for
      (fs, name, tps, ch) <- decodeDeclHeader(v)
      vs <- listField(fs, "variants")(vv =>
        for vfs <- asObj(vv); vn <- str(vfs, "name"); fds <- listField(vfs, "fields")(decodeParam)
        yield ExportedVariant(vn, fds)
      )
      rep <- str(fs, "representation"); ws <- str(fs, "witnessSymbol"); accs <- strListField(fs, "accessorSymbols")
      card <- str(fs, "cardinality"); ps <- listField(fs, "props")(decodeProp)
    yield ExportedData(name, tps, vs, rep, ws, accs, card, ps, ch)

  private def encodeCapExport(c: ExportedCap): Value =
    obj(
      "name" -> Value.Str(c.name),
      "typeParams" -> strArr(c.typeParams),
      "extendsCaps" -> strArr(c.extendsCaps),
      "members" -> Value.Arr(c.members.map(m =>
        obj(
          "name" -> Value.Str(m.name),
          "kind" -> Value.Str(m.kind),
          "params" -> Value.Arr(m.params.map(encodeParam)),
          "returnType" -> Value.Str(m.returnType),
          "effects" -> strArr(m.effects),
          "hasDefault" -> Value.Bool(m.hasDefault)
        )
      )),
      "props" -> Value.Arr(c.props.map(encodeProp)),
      "contentHash" -> Value.Str(c.contentHash),
      "singular" -> Value.Bool(c.singular)
    )

  private def decodeCapExport(v: Value): Option[ExportedCap] =
    for
      (fs, name, tps, ch) <- decodeDeclHeader(v)
      ext <- strListField(fs, "extendsCaps")
      ms <- listField(fs, "members")(mv =>
        for
          mfs <- asObj(mv); mn <- str(mfs, "name"); mk <- str(mfs, "kind");
          mps <- listField(mfs, "params")(decodeParam); mrt <- str(mfs, "returnType");
          mfx <- strListField(mfs, "effects"); mhd <- bool(mfs, "hasDefault")
        yield ExportedCapMember(mn, mk, mps, mrt, mfx, mhd)
      )
      ps <- listField(fs, "props")(decodeProp); sg <- optBool(fs, "singular")
    yield ExportedCap(name, tps, ext, ms, ps, ch, sg)

  /** The canonical fields of an exported effect, shared by interface encoding and its content hash. */
  private[packages] def effectFields(e: ExportedEffect): List[(String, Value)] =
    List[(String, Value)](
      "name" -> Value.Str(e.name),
      "modifier" -> optStr(e.modifier.map(_.word)),
      "typeParams" -> strArr(e.typeParams),
      "operations" -> Value.Arr(e.operations.map(op =>
        obj(
          "name" -> Value.Str(op.name),
          "params" -> Value.Arr(op.params.map(encodeParam)),
          "returnType" -> Value.Str(op.returnType),
          "effects" -> strArr(op.effects),
          "resumption" -> optStr(op.resumption.map(_.word))
        )
      ))
    )

  private def encodeEffectExport(e: ExportedEffect): Value =
    Value.Obj(effectFields(e) :+ ("contentHash" -> Value.Str(e.contentHash)))

  private def optKind(fs: Map[String, Value], key: String): Option[Option[ResumptionKind]] =
    fs.get(key) match
      case None | Some(Value.Null) => Some(None)
      case Some(Value.Str(s))      => ResumptionKind.fromWord(s).map(Some(_))
      case _                       => None

  /** Legacy interfaces wrote a `linear` boolean and no `modifier`; an absent field means a plain effect. */
  private def effectModifierOf(fs: Map[String, Value]): Option[Option[ResumptionKind]] =
    optKind(fs, "modifier").flatMap {
      case some @ Some(_) => Some(some)
      case None           =>
        bool(fs, "linear") match
          case Some(true) => Some(Some(ResumptionKind.Linear))
          case _          => Some(None)
    }

  private def opResumptionOf(
      fs: Map[String, Value],
      returnType: String,
      effectModifier: Option[ResumptionKind]
  ): Option[Option[ResumptionKind]] =
    optKind(fs, "resumption").map {
      case some @ Some(_) => some
      case None           =>
        if returnType == "!" then None else Some(effectModifier.getOrElse(ResumptionKind.Affine))
    }

  private def decodeEffectExport(v: Value): Option[ExportedEffect] =
    for
      (fs, name, tps, ch) <- decodeDeclHeader(v)
      mod <- effectModifierOf(fs)
      ops <- listField(fs, "operations")(ov =>
        for
          ofs <- asObj(ov); on <- str(ofs, "name"); ops <- listField(ofs, "params")(decodeParam);
          ort <- str(ofs, "returnType"); ofx <- strListField(ofs, "effects");
          res <- opResumptionOf(ofs, ort, mod)
        yield ExportedEffectOp(on, ops, ort, ofx, res)
      )
    yield ExportedEffect(name, mod, tps, ops, ch)

  private def encodeAliasExport(a: ExportedTypeAlias): Value =
    obj("name" -> Value.Str(a.name), "rhs" -> Value.Str(a.rhs), "contentHash" -> Value.Str(a.contentHash))

  private def decodeAliasExport(v: Value): Option[ExportedTypeAlias] =
    for fs <- asObj(v); n <- str(fs, "name"); r <- str(fs, "rhs"); ch <- str(fs, "contentHash")
    yield ExportedTypeAlias(n, r, ch)

  private def encodeSatisfiesExport(s: ExportedSatisfies): Value =
    obj(
      "identity" -> Value.Str(s.identity),
      "name" -> optStr(s.name),
      "typeName" -> Value.Str(s.typeName),
      "capName" -> Value.Str(s.capName),
      "capArgs" -> strArr(s.capArgs),
      "tableSymbol" -> Value.Str(s.tableSymbol),
      "propStatuses" -> encodeMap(s.propStatuses)(Value.Str(_)),
      "contentHash" -> Value.Str(s.contentHash),
      "visible" -> Value.Bool(s.visible),
      "items" -> strArr(s.items),
      "rounds" -> Value.Bool(s.rounds)
    )

  private def decodeSatisfiesExport(v: Value): Option[ExportedSatisfies] =
    for
      fs <- asObj(v); id <- str(fs, "identity"); name <- optStrField(fs, "name"); tn <- str(fs, "typeName")
      cn <- str(fs, "capName"); ca <- strListField(fs, "capArgs"); ts <- str(fs, "tableSymbol")
      ps <- strMap(fs, "propStatuses"); ch <- str(fs, "contentHash"); visible <- bool(fs, "visible")
      items <- strListField(fs, "items"); rounds <- bool(fs, "rounds")
    yield ExportedSatisfies(id, name, tn, cn, ca, ts, ps, ch, visible, items, rounds)

  private def encodeChoicePoint(cp: ChoicePointSummary): Value =
    obj(
      "id" -> Value.Str(cp.id),
      "pkg" -> Value.Str(cp.pkg),
      "decl" -> Value.Str(cp.decl),
      "position" -> Value.Str(cp.position),
      "bounds" -> strArr(cp.bounds),
      "escapes" -> Value.Bool(cp.escapes),
      "undefinedSymbols" -> strArr(cp.undefinedSymbols)
    )

  private def decodeChoicePoint(v: Value): Option[ChoicePointSummary] =
    for
      fs <- asObj(v); id <- str(fs, "id"); pkg <- str(fs, "pkg"); decl <- str(fs, "decl")
      pos <- str(fs, "position"); bs <- strListField(fs, "bounds"); esc <- bool(fs, "escapes");
      syms <- strListField(fs, "undefinedSymbols")
    yield ChoicePointSummary(id, pkg, decl, pos, bs, esc, syms)

  private def encodeUsageSummaries(u: UsageSummaries): Value =
    obj(
      "choicePoints" -> Value.Arr(u.choicePoints.sortBy(_.id).map(c =>
        obj(
          "id" -> Value.Str(c.id),
          "methods" -> encodeMap(c.methods)(Value.Num(_)),
          "ctorArgTypes" -> strArr(c.ctorArgTypes)
        )
      )),
      "fnParams" -> Value.Arr(u.fnParams.sortBy(p => (p.fnName, p.paramIndex)).map(p =>
        obj(
          "fnName" -> Value.Str(p.fnName),
          "paramIndex" -> Value.Num(p.paramIndex),
          "paramName" -> Value.Str(p.paramName),
          "methods" -> encodeMap(p.methods)(Value.Num(_)),
          "edges" -> Value.Arr(p.edges.sortBy(e => (e.toPkg, e.toFn, e.toParam)).map(e =>
            obj(
              "toPkg" -> Value.Str(e.toPkg),
              "toFn" -> Value.Str(e.toFn),
              "toParam" -> Value.Num(e.toParam),
              "weight" -> Value.Num(e.weight)
            )
          ))
        )
      ))
    )

  private def decodeUsageSummaries(v: Value): Option[UsageSummaries] =
    for
      fs <- asObj(v)
      cps <- listField(fs, "choicePoints")(cv =>
        for
          cfs <- asObj(cv); id <- str(cfs, "id"); ms <- longMap(cfs, "methods"); as <- strListField(cfs, "ctorArgTypes")
        yield ChoicePointUsage(id, ms, as)
      )
      fps <- listField(fs, "fnParams")(fv =>
        for
          ffs <- asObj(fv); fn <- str(ffs, "fnName"); pi <- num(ffs, "paramIndex"); pn <- str(ffs, "paramName")
          ms <- longMap(ffs, "methods")
          es <- listField(ffs, "edges")(ev =>
            for
              efs <- asObj(ev); tp <- str(efs, "toPkg"); tf <- str(efs, "toFn"); tpi <- num(efs, "toParam");
              w <- num(efs, "weight")
            yield CrossPkgEdge(tp, tf, tpi.toInt, w)
          )
        yield FnParamUsage(fn, pi.toInt, pn, ms, es)
      )
    yield UsageSummaries(cps, fps)

  private def encodeRefCost(r: ReferenceCostEntry): Value =
    obj(
      "satisfaction" -> Value.Str(r.satisfaction),
      "method" -> Value.Str(r.method),
      "sizeClass" -> Value.Str(r.sizeClass),
      "target" -> Value.Str(r.target),
      "cycles" -> Value.Num(r.cycles)
    )

  private def decodeRefCost(v: Value): Option[ReferenceCostEntry] =
    for
      fs <- asObj(v); s <- str(fs, "satisfaction"); m <- str(fs, "method"); sc <- str(fs, "sizeClass");
      t <- str(fs, "target"); c <- num(fs, "cycles")
    yield ReferenceCostEntry(s, m, sc, t, c)

  private def encodeBody(b: BodyTier): Value =
    wrapHeader(
      BodyFormat,
      "interfaceHash" -> b.interfaceHash,
      encodeBodyPayload(b),
      if b.fuse.isDefined then FuseVersion else FormatVersion
    )

  private def encodeBodyPayload(b: BodyTier): Value =
    val fields = List(
      "pkg" -> Value.Str(b.pkg),
      "bodies" -> Value.Arr(b.bodies.sortBy(_.name).map(sb =>
        obj(
          "name" -> Value.Str(sb.name),
          "symbol" -> Value.Str(sb.symbol),
          "isPublic" -> Value.Bool(sb.isPublic),
          "bodyHash" -> Value.Str(sb.bodyHash),
          "fn" -> CoreCodec.encodeFn(sb.fn)
        )
      ))
    )
    val fuse = b.fuse.map(f => "fuse" -> obj("llvmHash" -> Value.Str(f.llvmHash), "core" -> EarlyCodec.encode(f.early)))
    obj(fields ++ fuse*)

  private def decodeBody(fs: Map[String, Value]): Option[BodyTier] =
    for
      pkg <- str(fs, "pkg"); ih <- str(fs, "interfaceHash")
      bs <- listField(fs, "bodies")(bv =>
        for
          bfs <- asObj(bv); n <- str(bfs, "name"); sym <- str(bfs, "symbol"); pub <- bool(bfs, "isPublic");
          bh <- str(bfs, "bodyHash"); fn <- bfs.get("fn").flatMap(CoreCodec.decodeFn)
        yield ShippedBody(n, sym, pub, bh, fn)
      )
      version <- num(fs, "version")
      fuse <- fs.get("fuse").fold(Option.when(version != FuseVersion)(None))(v =>
        for f <- asObj(v); hash <- str(f, "llvmHash"); core <- f.get("core"); early <- EarlyCodec.decode(pkg, core)
        yield Some(FuseTier(early, hash))
      )
    yield BodyTier(pkg, ih, bs, fuse)

  private def optStr(o: Option[String]): Value = o.fold[Value](Value.Null)(Value.Str(_))
  private def strMap(fs: Map[String, Value], k: String): Option[Map[String, String]] =
    mapField(fs, k) { case Value.Str(s) => Some(s); case _ => None }
  private def longMap(fs: Map[String, Value], k: String): Option[Map[String, Long]] =
    mapField(fs, k) { case Value.Num(n) => Some(n); case _ => None }
  private val _ = ArtifactJson
