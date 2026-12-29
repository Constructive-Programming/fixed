package fixed.packages

import java.nio.file.Path

import fixed.backend.Fn
import fixed.util.Diagnostic

/** Structured errors from manifest loading, artifact decoding, staleness checks, and package compilation. */
enum PackageError:
  case OutputError(path: Path, detail: String)
  case IoError(path: Path, detail: String)
  case InvalidManifest(path: Path, detail: String)
  case InvalidArtifact(path: Path, detail: String)
  case UnsupportedVersion(path: Path, format: String, version: Long)
  case StaleArtifact(path: Path, detail: String)
  case MissingBodyTier(path: Path)
  case CyclicDependency(chain: List[String])
  case CompilationFailed(diagnostics: List[Diagnostic], status: Int)

  def message: String = this match
    case OutputError(p, m)           => s"cannot write package at $p: $m"
    case IoError(p, m)               => s"I/O error at $p: $m"
    case InvalidManifest(p, m)       => s"invalid manifest $p: $m"
    case InvalidArtifact(p, m)       => s"invalid package artifact $p: $m"
    case UnsupportedVersion(p, f, v) => s"unsupported $f version $v in $p (expected 1)"
    case StaleArtifact(p, m)         => s"stale package artifact $p: $m"
    case MissingBodyTier(p)          => s"missing body tier at $p (interface declares shipBodies=true)"
    case CyclicDependency(chain)     => s"cyclic package dependency: ${chain.mkString(" -> ")}"
    case CompilationFailed(ds, code) => s"package compilation failed with ${ds.count(_.isError)} error(s) (exit $code)"

  def exitCode: Int = this match
    case _: OutputError                  => 18
    case _: IoError | _: InvalidManifest => 2
    case _: InvalidArtifact | _: UnsupportedVersion | _: StaleArtifact |
        _: MissingBodyTier | _: CyclicDependency => 17
    case CompilationFailed(_, code) => code

/** Parsed and validated `fixed.json` manifest (version 1). Paths are resolved relative to `rootDir`. */
final case class PackageManifest(
    manifestPath: Path,
    rootDir: Path,
    name: String,
    versionLabel: String,
    sources: List[Path],
    sourceRelPaths: List[String],
    dependencies: Map[String, Path],
    proverSteps: Option[Long],
    shipBodies: Boolean
)

final case class ParamSpec(name: String, tpe: String, defaulted: Boolean = false, consume: Boolean = false)

/** Inferred ownership requirement of one exported parameter (`docs/plans/resource-ownership.md`, item 52).
  * `mode` is one of `borrow`, `transfer`, `duplicate`, `dispose`. `affineOnly` marks a disposing parameter that
  * advertises no cleanup, so callers may not pass it a mandatory resource.
  */
final case class OwnershipParam(name: String, mode: String, consume: Boolean, affineOnly: Boolean)

/** A failure instance with a mandatory payload that may be suppressed on a failure leaving the function (Rule
  * E3.3.a, Rule Q7.6.b): the instance (`Fail of H`) and its payload type (`H`), each named type with its defining
  * module ([[fixed.qtt.PortableType]]), type parameters of the function by name. It is not part of the function's
  * effect row: no clause catches it as a primary failure, but a clause receiving a failure out of the function
  * releases it.
  */
final case class SuppressedPayload(effect: fixed.qtt.PortableType.Ref, payload: fixed.qtt.PortableType)

/** Exported ownership contract of a function: per-parameter requirements, whether the result is owned, the
  * structural cleanup row (`Cleanup of T` for each of `cleanupTypeParams`, plus concrete `cleanupEffects`), the type
  * parameters at which it projects suppressed payloads (`projects`, `E085` at an owner) and the suppressed payloads
  * that may leave it (`suppresses`).
  */
final case class OwnershipContract(
    params: List[OwnershipParam],
    returnsOwned: Boolean,
    cleanupTypeParams: List[String],
    cleanupEffects: List[String],
    projects: List[String] = Nil,
    suppresses: List[SuppressedPayload] = Nil
)

object OwnershipContract:
  val Modes: Set[String] = Set("borrow", "transfer", "duplicate", "dispose")

final case class ParamDemandFact(param: String, root: String, parts: Map[String, String], escape: String)

final case class ExportedVersion(
    key: String,
    symbol: String,
    demands: List[ParamDemandFact],
    classPolymorphic: Boolean,
    resultWitness: String,
    fip: String
)

/** `constant` is there for a constant (`spec/type_system.md` Rule 5.13): its literal, or `""` if it is not one. */
final case class ExportedFn(
    name: String,
    symbol: String,
    typeParams: List[String],
    params: List[ParamSpec],
    returnType: String,
    effects: List[String],
    fip: String,
    floor: ExportedVersion,
    versions: List[ExportedVersion],
    cardinality: String,
    costContracts: List[String],
    contentHash: String,
    ownership: Option[OwnershipContract] = None,
    constant: Option[String] = None,
    needs: List[(Int, Int)] = Nil
)

final case class ExportedVariant(name: String, fields: List[ParamSpec])

final case class PropBinder(name: String, tpe: String)

/** Typed pure prop expression serialized in the interface tier (`spec/compilation_model.md` Rule CM7.2). */
enum TypedPropExpr:
  case IntLit(value: String, tpe: String)
  case BoolLit(value: Boolean, tpe: String)
  case StrLit(value: String, tpe: String)
  case UnitLit(tpe: String)
  case Var(name: String, tpe: String)
  case BinOp(op: String, left: TypedPropExpr, right: TypedPropExpr, tpe: String)
  case UnaryOp(op: String, operand: TypedPropExpr, tpe: String)
  case If(cond: TypedPropExpr, thenBranch: TypedPropExpr, elseBranch: TypedPropExpr, tpe: String)
  case Call(callee: String, args: List[TypedPropExpr], tpe: String)
  case Method(receiver: TypedPropExpr, method: String, args: List[TypedPropExpr], tpe: String)
  case Field(receiver: TypedPropExpr, field: String, tpe: String)
  case Forall(binders: List[PropBinder], suchThat: Option[TypedPropExpr], body: TypedPropExpr, tpe: String)
  case Implies(antecedent: TypedPropExpr, consequent: TypedPropExpr, tpe: String)
  case Raw(source: String, tpe: String)

final case class TypedProp(name: String, assumed: Boolean, status: String, expr: TypedPropExpr)

final case class ExportedData(
    name: String,
    typeParams: List[String],
    variants: List[ExportedVariant],
    representation: String,
    witnessSymbol: String,
    accessorSymbols: List[String],
    cardinality: String,
    props: List[TypedProp],
    contentHash: String
)

final case class ExportedCapMember(
    name: String,
    kind: String,
    params: List[ParamSpec],
    returnType: String,
    effects: List[String],
    hasDefault: Boolean
)

final case class ExportedCap(
    name: String,
    typeParams: List[String],
    extendsCaps: List[String],
    members: List[ExportedCapMember],
    props: List[TypedProp],
    contentHash: String,
    singular: Boolean = false
)

final case class ExportedEffectOp(name: String, params: List[ParamSpec], returnType: String, effects: List[String])

final case class ExportedEffect(
    name: String,
    linear: Boolean,
    typeParams: List[String],
    operations: List[ExportedEffectOp],
    contentHash: String
)

final case class ExportedTypeAlias(name: String, rhs: String, contentHash: String)

final case class ExportedSatisfies(
    identity: String,
    name: Option[String],
    typeName: String,
    capName: String,
    capArgs: List[String],
    tableSymbol: String,
    propStatuses: Map[String, String],
    contentHash: String,
    visible: Boolean = true,
    items: List[String] = Nil
)

final case class PackageExports(
    fns: List[ExportedFn],
    dataTypes: List[ExportedData],
    caps: List[ExportedCap],
    effects: List[ExportedEffect],
    typeAliases: List[ExportedTypeAlias],
    satisfies: List[ExportedSatisfies]
)

/** An undecided choice point (`spec/compilation_model.md` Rule CM8.1). */
final case class ChoicePointSummary(
    id: String,
    pkg: String,
    decl: String,
    position: String,
    bounds: List[String],
    escapes: Boolean,
    undefinedSymbols: List[String]
)

/** Cross-package forwarding edge for usage summary propagation (Rule CM8.3). */
final case class CrossPkgEdge(toPkg: String, toFn: String, toParam: Int, weight: Long)

final case class ChoicePointUsage(id: String, methods: Map[String, Long], ctorArgTypes: List[String])

final case class FnParamUsage(
    fnName: String,
    paramIndex: Int,
    paramName: String,
    methods: Map[String, Long],
    edges: List[CrossPkgEdge]
)

final case class UsageSummaries(choicePoints: List[ChoicePointUsage], fnParams: List[FnParamUsage])

final case class ReferenceCostEntry(
    satisfaction: String,
    method: String,
    sizeClass: String,
    target: String,
    cycles: Long
)

final case class PropCounts(proved: Int, assumed: Int, open: Int, failed: Int)

/** Always-present interface tier (`spec/compilation_model.md` Rules CM7.1, CM7.2). */
final case class InterfaceTier(
    name: String,
    versionLabel: String,
    contentHash: String,
    sourceHashes: Map[String, String],
    dependencyHashes: Map[String, String],
    shipBodies: Boolean,
    bodyHash: Option[String],
    llvmIr: Option[String],
    exports: PackageExports,
    choicePoints: List[ChoicePointSummary],
    usageSummaries: UsageSummaries,
    referenceCosts: List[ReferenceCostEntry],
    propCounts: PropCounts,
    effectImports: Map[String, String] = Map.empty
):

  /** The part of this interface that the compile of an importer is given, with the hash of that part as its
    * `contentHash` (`spec/compilation_model.md` Rule CM7.1.a). It leaves out what comes from sources and bodies. An
    * importer that needs more of the interface must get it here, and then the hash covers it.
    */
  def forImporters: InterfaceTier =
    val nothing = ExportedVersion("", "", Nil, classPolymorphic = false, "", "")
    def stated(props: List[TypedProp]) = props.map(_.copy(status = ""))
    val part = copy(
      versionLabel = "",
      sourceHashes = Map.empty,
      dependencyHashes = dependencyHashes.map((name, _) => name -> ""),
      shipBodies = false,
      bodyHash = None,
      llvmIr = None,
      exports = PackageExports(
        exports.fns.map(_.copy(floor = nothing, versions = Nil, contentHash = "")),
        exports.dataTypes.map(d => d.copy(representation = "", props = stated(d.props), contentHash = "")),
        exports.caps.map(c => c.copy(props = stated(c.props), contentHash = "")),
        exports.effects.map(_.copy(contentHash = "")),
        exports.typeAliases.map(_.copy(contentHash = "")),
        exports.satisfies.map(_.copy(propStatuses = Map.empty, contentHash = ""))
      ),
      choicePoints = Nil,
      usageSummaries = UsageSummaries(Nil, Nil),
      referenceCosts = Nil,
      propCounts = PropCounts(0, 0, 0, 0)
    )
    part.copy(contentHash = PackageCodec.canonicalInterfaceHash(part))

/** One function in the optional body tier (Rule CM7.3), keyed by `bodyHash` for link-time clone caching (CM8.7). */
final case class ShippedBody(name: String, symbol: String, isPublic: Boolean, bodyHash: String, fn: Fn)

/** Optional body tier (`spec/compilation_model.md` Rule CM7.3). */
final case class BodyTier(pkg: String, interfaceHash: String, bodies: List[ShippedBody])

/** Complete compiled package artifact. */
final case class PackageArtifact(interface: InterfaceTier, body: Option[BodyTier], llvmIr: Option[String])
