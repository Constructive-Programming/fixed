package fixed.reports

import java.math.MathContext

import fixed.ast.Trees
import fixed.core.{Count, SymKind, SymbolId, SymbolTable, Type, render}
import fixed.json.Json
import fixed.qtt.Quantified
import fixed.typer.TyperState

/** `fixed compile <file> --explain-cardinality [--format json]` (`spec/reports.md` §4, Rule RP4.4):
  * per `data` declaration, its state space, and per public signature, its implementation space,
  * rendered as text or as a single deterministic JSON document with top-level `data` and `signatures`.
  */
object CardinalityReport:

  final private case class DataEntry(
      name: String,
      params: List[String],
      result: CardResult
  )

  final private case class SignatureEntry(
      name: String,
      signature: String,
      params: List[String],
      result: CardResult,
      parametric: Option[Parametric]
  )

  final private case class ReportModel(
      data: List[DataEntry],
      signatures: List[SignatureEntry]
  )

  /** Human-readable cardinality report for `unit`. */
  def text(unit: Quantified): String =
    val model = build(unit)
    val dataLines =
      if model.data.isEmpty then List("data: -")
      else "data:" :: model.data.map(formatDataText)
    val sigLines =
      if model.signatures.isEmpty then List("signatures: -")
      else "signatures:" :: model.signatures.map(formatSignatureText)
    (dataLines ++ sigLines).mkString("\n")

  /** Single-document JSON cardinality report for `unit`. */
  def json(unit: Quantified): String =
    val model = build(unit)
    Json.render(
      Json.obj(
        "data" -> Json.arr(model.data.map(formatDataJson)),
        "signatures" -> Json.arr(model.signatures.map(formatSignatureJson))
      )
    )

  private def build(unit: Quantified): ReportModel =
    unit.typing.fold(ReportModel(Nil, Nil))(build(unit, _))

  private def build(unit: Quantified, typing: TyperState): ReportModel =
    val symbols = typing.symbols
    val lawCaps = ParametricCount.lawCapabilities(unit)
    val invariants = unit.items.collect {
      case d: Trees.DataDecl if d.props.nonEmpty => symbols.scope.get(d.name)
    }.flatten.toSet
    val dataEntries = unit.items.collect { case d: Trees.DataDecl =>
      symbols.scope.get(d.name).filter(symbols(_).kind == SymKind.Data).map { sym =>
        DataEntry(
          name = d.name,
          params = formatTypeParams(symbols, symbols.typeParamsOf(sym)),
          result = SymbolicCardinality.ofData(typing, sym, invariants)
        )
      }
    }.flatten
    val sigEntries = unit.items.collect { case f: Trees.FnDecl =>
      symbols.scope.get(f.name).filter(symbols(_).kind == SymKind.Fn).flatMap { sym =>
        symbols(sym).info match
          case Type.ArrowType(_, _: Type.CapType, _) => None
          case arrow @ Type.ArrowType(lhs, rhs, fx)  =>
            val paramTypes = lhs match
              case Type.TupleType(ts) => ts
              case Type.UnitType      => Nil
              case other              => List(other)
            val paramIds = symbols.membersOf(sym).filter(_.kind == SymKind.ValueParam).map(_.id).toList
            val typeParams = symbols.typeParamsOf(sym)
            val result = SymbolicCardinality.ofFn(typing, paramIds, paramTypes, rhs, fx, invariants)
            val parametric = if result.upperBound then None
            else ParametricCount.ofFn(typing, lawCaps, typeParams, paramIds, paramTypes, rhs, fx)
            Some(
              SignatureEntry(
                name = f.name,
                signature = symbols.render(arrow),
                params = formatTypeParams(symbols, typeParams),
                result = result,
                parametric = parametric
              )
            )
          case _ => None
      }
    }.flatten
    ReportModel(dataEntries, sigEntries)

  private def formatTypeParams(symbols: SymbolTable, params: List[SymbolId]): List[String] =
    params.map { tp =>
      val den = symbols(tp)
      den.info match
        case Type.IsBound(Nil)                             => den.name
        case _: Type.IsBound if den.name.startsWith("is ") => den.name
        case b: Type.IsBound                               => s"${den.name} ${symbols.render(b)}"
        case _                                             => den.name
    }

  private def formatDataText(entry: DataEntry): String =
    val header = entry.params match
      case Nil      => entry.name
      case p :: Nil => s"${entry.name} of $p"
      case ps       => s"${entry.name} of (${ps.mkString(", ")})"
    val boundNote = if entry.result.upperBound then " (upper bound)" else ""
    s"  $header: ${entry.result.expr.render}$boundNote"

  private def formatSignatureText(entry: SignatureEntry): String =
    val boundNote = if entry.result.upperBound then " (upper bound)" else ""
    val paramNote = entry.parametric match
      case Some(Parametric.Exact(n))   => s" (parametric: $n)"
      case Some(Parametric.LawBounded) => " (parametric: law-bounded)"
      case None                        => ""
    s"  ${entry.name}: ${entry.signature} => ${entry.result.expr.render}$boundNote$paramNote"

  private def entryJson(
      name: String,
      signature: Option[String],
      params: List[String],
      result: CardResult,
      parametric: Option[Json.Value]
  ): Json.Value =
    val closed = result.expr.asClosed
    val fields =
      List("name" -> Json.str(name)) ++
        signature.map(s => "signature" -> Json.str(s)) ++
        List(
          "params" -> Json.arr(params.map(Json.str)),
          "kind" -> Json.str(if closed.isDefined then "closed" else "symbolic"),
          "rendered" -> Json.str(result.expr.render),
          "coefficients" -> closed.fold(Json.Null)(formatCoefficientsJson),
          "upper_bound" -> Json.bool(result.upperBound)
        ) ++
        parametric.map("parametric" -> _)
    Json.objList(fields)

  private def formatDataJson(entry: DataEntry): Json.Value =
    entryJson(entry.name, None, entry.params, entry.result, None)

  private def formatSignatureJson(entry: SignatureEntry): Json.Value =
    val parametricJson = entry.parametric match
      case Some(Parametric.Exact(n))   => exactBigIntJson(n)
      case Some(Parametric.LawBounded) => Json.str("law-bounded")
      case None                        => Json.Null
    entryJson(entry.name, Some(entry.signature), entry.params, entry.result, Some(parametricJson))

  private def formatCoefficientsJson(c: Count): Json.Value =
    Json.obj(
      "eps0" -> exactBigIntJson(c.eps0),
      "omega_n" -> exactBigIntJson(c.omegaN),
      "omega" -> exactBigIntJson(c.omega),
      "finite" -> exactBigIntJson(c.finite)
    )

  private def exactBigIntJson(n: BigInt): Json.Value =
    Json.dec(BigDecimal(n, MathContext.UNLIMITED))
