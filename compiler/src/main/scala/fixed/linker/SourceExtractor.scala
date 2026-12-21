package fixed.linker

import scala.collection.mutable

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.backend.Representation
import fixed.core.{Cardinality, Denotation, SymKind, SymbolId, SymbolTable, Type}
import fixed.linker.LinkModel.*
import fixed.prover.PropStatus
import fixed.typer.{Members, Satisfaction}

/** Extracts a linker [[PackageArtifact]] from a checked [[CompilationUnit]] and maps
  * [[Selector.LinkSelection]] choices back to backend [[fixed.backend.Representation]] overrides
  * so real executables compile and run with the selected representations.
  */
object SourceExtractor:

  private def methodNames(symbols: SymbolTable, cap: SymbolId): Iterator[String] =
    symbols.membersOf(cap).collect {
      case m if m.kind == SymKind.Method || m.kind == SymKind.StaticMethod => m.name
    }

  /** Extract choice points, candidate satisfactions, static usage summaries, cardinalities,
    * and facts-lane assumed props from a compiled unit.
    */
  def extract(unit: CompilationUnit, packageName: String = "root"): PackageArtifact =
    val symbols = unit.symbols
    val usageByCap = collectMemberUsage(unit)
    val assumedProps = unit.props.filter(_.status == PropStatus.Assumed).map(_.name).distinct.sorted

    val choicePoints = mutable.ListBuffer.empty[ChoicePoint]
    val seenIds = mutable.HashSet.empty[String]

    def addChoicePoint(declName: String, position: String, rawBounds: List[Type]): Unit =
      val expanded = Members.expandAliases(symbols, rawBounds)
      val writtenCaps = expanded.collect { case Type.CapRef(c, _) => c }.distinct
      if writtenCaps.nonEmpty then
        val closedCaps = Representation.closedBounds(unit, writtenCaps)
        val writtenNames = writtenCaps.map(symbols(_).name)
        val canonicalNames = closedCaps.map(symbols(_).name).distinct.sorted
        val capMembers = writtenCaps.map { c =>
          val ms = Representation
            .closedBounds(unit, List(c))
            .flatMap(methodNames(symbols, _))
            .distinct
            .sorted
          symbols(c).name -> ms
        }.toMap
        val capPkgs = closedCaps.map { c =>
          val d = symbols(c)
          d.name -> (if d.owner == SymbolId.Prelude then "stdlib" else packageName)
        }.toMap
        val allMembers = capMembers.values.flatten.toSet
        val localUsage = allMembers.toList.sorted.flatMap { m =>
          val w = usageByCap.getOrElse(m, 0.0)
          Option.when(w > 0.0)(m -> w)
        }.toMap
        val cpId = s"$packageName::$declName::$position"
        if seenIds.add(cpId) then
          choicePoints += ChoicePoint(
            id = cpId,
            packageName = packageName,
            declaration = declName,
            position = position,
            writtenBounds = writtenNames,
            canonicalBounds = canonicalNames,
            capabilityMembers = capMembers,
            capabilityPackages = capPkgs,
            localUsage = localUsage,
            lifetimeClass = LifetimeClass.Heap,
            sizeClass = "default"
          )

    /** 1. Top-level functions with anonymous bound return types (`-> is C`). */
    symbols.denotations.filter(d => d.kind == SymKind.Fn && d.owner == SymbolId.Root).foreach { fn =>
      fn.info match
        case Type.ArrowType(_, Type.IsBound(bs), _) => addChoicePoint(fn.name, "result", bs)
        case Type.ArrowType(_, c: Type.CapRef, _)   => addChoicePoint(fn.name, "result", List(c))
        case _                                      => ()
    }

    /** 2. Top-level data types with anonymous bound variant fields. */
    symbols.denotations.filter(d => d.kind == SymKind.Data && d.owner == SymbolId.Root).foreach { data =>
      symbols.variantsOf(data.id).foreach { variant =>
        symbols.fieldsOf(variant.id).foreach { field =>
          val pos = s"field:${field.name}"
          val owner = s"${data.name}.${variant.name}"
          field.info match
            case Type.IsBound(bs) => addChoicePoint(owner, pos, bs)
            case c: Type.CapRef   => addChoicePoint(owner, pos, List(c))
            case _                => ()
        }
      }
    }

    /** Discover candidate data types for all capabilities mentioned in choice points. */
    val relevantCaps: Set[SymbolId] =
      choicePoints.toList
        .flatMap(_.canonicalBounds)
        .flatMap(name => symbols.denotations.find(d => d.kind == SymKind.Cap && d.name == name).map(_.id))
        .toSet

    val topData = Representation.topData(symbols)

    val candidates = topData.zipWithIndex.flatMap { (d, idx) =>
      val dataPkg = if d.owner == SymbolId.Prelude then "stdlib" else packageName
      val satisfied = relevantCaps.filter(c => dataSatisfies(unit, d, c))
      if satisfied.isEmpty then None
      else
        val satNames = satisfied.map(symbols(_).name)
        val tpe = unitInstance(symbols, d)
        val countOpt = Cardinality.ofType(symbols, tpe)
        val cardStr = countOpt.map(_.render).getOrElse("symbolic")
        val cardCoeffs = countOpt.map(c => (c.eps0.toString, c.omegaN.toString, c.omega.toString, c.finite.toString))
        val (footprint, locality) = estimateLayout(symbols, d)
        val claims = satisfied.toList
          .flatMap(methodNames(symbols, _))
          .distinct
          .sorted
          .map(m => CostClaim(m, CostClass.O1, CostClass.O1, "open"))
        Some(
          Candidate(
            satisfactionId = s"$dataPkg::${d.name}",
            dataType = d.name,
            packageName = dataPkg,
            satisfactionPackage = dataPkg,
            declarationOrder = idx,
            isBuiltin = d.owner == SymbolId.Prelude,
            satisfiedBounds = satNames,
            costClaims = claims,
            footprintBytes = footprint,
            localityScore = locality,
            cardinality = cardStr,
            cardinalityCoeffs = cardCoeffs,
            witnessSymbol = s"fx_witness_${d.name}",
            assumedProps = assumedProps
          )
        )
    }

    PackageArtifact(
      name = packageName,
      versionLabel = "0.1.0",
      isRoot = true,
      shipBodies = true,
      choicePoints = choicePoints.toList,
      candidates = candidates,
      assumedProps = assumedProps
    )

  /** Build backend [[fixed.backend.Representation]] overrides from a [[Selector.LinkSelection]].
    * Keys are sorted canonical capability `SymbolId` lists; values are chosen data type `SymbolId`s.
    */
  def selectionOverrides(unit: CompilationUnit, selection: Selector.LinkSelection): Map[List[SymbolId], SymbolId] =
    val symbols = unit.symbols
    val capByName = symbols.denotations.filter(_.kind == SymKind.Cap).map(d => d.name -> d.id).toMap
    val dataByName = Representation.topData(symbols).map(d => d.name -> d.id).toMap

    selection.decisions.flatMap { d =>
      val closed = Representation.closedBounds(unit, d.choicePoint.canonicalBounds.flatMap(capByName.get))
      dataByName.get(d.chosen.dataType).map(dtId => closed -> dtId)
    }.toMap

  private def unitInstance(symbols: SymbolTable, d: Denotation): Type.TypeRef =
    Type.TypeRef(d.id, List.fill(symbols.typeParamsOf(d.id).size)(Type.UnitType))

  private def dataSatisfies(unit: CompilationUnit, d: Denotation, cap: SymbolId): Boolean =
    val symbols = unit.symbols
    val members = unit.typing.map(_.members)
    val declared = symbols.satisfactionsOf(Type.TypeRef(d.id, Nil)).exists {
      case Type.CapRef(c, _) => c == cap || members.exists(_.closure(c).contains(cap.toInt))
      case _                 => false
    }
    val barePrelude = Representation.isBarePrelude(symbols, d, cap)
    val tpe = unitInstance(symbols, d)
    declared && !barePrelude && unit.typing.exists(Satisfaction.holds(_, tpe, cap, Nil).isDefined)

  /** Estimate static footprint (bytes) and locality score (0–10) from a data type's variants and fields. */
  private def estimateLayout(symbols: SymbolTable, d: Denotation): (Double, Double) =
    val variants = symbols.variantsOf(d.id).toList
    val maxFields = variants.map(v => symbols.fieldsOf(v.id).size).maxOption.getOrElse(0)
    val isRecursive = variants.exists(v =>
      symbols.fieldsOf(v.id).exists(f => Cardinality.dataRefs(symbols, f.info).contains(d.id))
    )
    if !isRecursive && maxFields <= 1 && variants.size <= 4 then (8.0, 10.0)
    else if !isRecursive then ((8 + maxFields * 8).toDouble, 8.0)
    else ((16 + maxFields * 8).toDouble, 4.0)

  /** Collect static method call counts across the AST as baseline usage weights. */
  private def collectMemberUsage(unit: CompilationUnit): Map[String, Double] =
    val counts = mutable.HashMap.empty[String, Double]
    def walkAny(v: Any): Unit = v match
      case m: Trees.MethodCall =>
        counts.update(m.method, counts.getOrElse(m.method, 0.0) + 1.0)
        m.productIterator.foreach(walkAny)
      case s: Trees.StaticCall =>
        counts.update(s.method, counts.getOrElse(s.method, 0.0) + 1.0)
        s.productIterator.foreach(walkAny)
      case it: Iterable[?] => it.foreach(walkAny)
      case opt: Option[?]  => opt.foreach(walkAny)
      case p: Product      => p.productIterator.foreach(walkAny)
      case _               => ()
    unit.tree.foreach(walkAny)
    counts.toMap
