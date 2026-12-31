package fixed.typer

import scala.collection.immutable.BitSet

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{Denotation, SymbolId, SymbolTable}
import fixed.util.{DiagCode, Diagnostic, Severity}

/** A program's satisfaction that replaces a built-in member of a primitive or prelude type (owner's decision of
  * 2026-12-01, evening, item 12; `spec/type_system.md` Rule 6.1): the program's member is the type's on every path,
  * with `W113` at each such block; a member read by its built-in meaning on a primitive, of `Numeric`, `Limits`,
  * `ToInteger` or `Float`, is `E066` (`eq` and the orders: `Premises`). A block whose default of a member another block of the type
  * writes claims nothing: the written body runs.
  */
object Replacements:
  /** The prelude's capabilities whose members are read by their built-in meaning on a primitive: by the prover and
    * constant folding (`Numeric`, `Limits`, `ToInteger`), or by the trusted laws of the prelude's `Ordered` (`Float`).
    */
  private val interpreted = Set(
    "Numeric",
    "FromInteger",
    "Limits",
    "ToInteger",
    "Float",
    "Bits",
    "SignedBits",
    "BitSize",
    "BitComposition",
    "BitRotation"
  )

  /** The members of `==` and the order, which `Premises.primitive` reports on a primitive or `String`. */
  private val ordered = MemberTables.ladder.map(_._1).toSet

  /** The prelude's capabilities every type has, built in or derived, where it can (Rule 7.4). */
  private val everywhere = ordered + "Show"

  def diagnostics(unit: CompilationUnit): List[Diagnostic] =
    unit.typing.toList.flatMap { s =>
      val blocks =
        for
          case d: Trees.SatisfiesDecl <- unit.items
          if builtInType(s.symbols, d.typeName)
          cap <- Merges.capOf(s, d).toList
        yield d -> MemberTables.givenBodies(s.symbols, s.members)(cap, d)

      /** The members a block of each type writes: a default another block gives them does not run (`preferred`). */
      val written = blocks.flatMap((d, bodies) => bodies.collect { case (m, None) => d.typeName -> m.id }).toSet
      for
        (d, bodies) <- blocks
        replaced = bodies.collect {
          case (m, from) if replaces(s.symbols, d.typeName, m) && (from.isEmpty || !written(d.typeName -> m.id)) => m
        }
        if replaced.nonEmpty
      yield report(s.symbols, d, replaced)
    }

  private def report(symbols: SymbolTable, d: Trees.SatisfiesDecl, replaced: List[Denotation]): Diagnostic =
    def capName(m: Denotation) = symbols.preludeName(m.owner)
    def names(ms: List[Denotation]) = ms.map(m => s"`${capName(m)}.${m.name}`").mkString(", ")
    val fixedMeaning = replaced.filter(m => interpreted(capName(m)) && Satisfaction.primitives(d.typeName))
    if fixedMeaning.nonEmpty then
      val msg = s"${d.typeName} already satisfies ${capName(fixedMeaning.head)}: ${names(fixedMeaning)} " +
        "is read by its built-in meaning; add `as X`"
      Diagnostic(Severity.Error, DiagCode.E066, d.span, msg)
    else
      Diagnostic(
        Severity.Warning,
        DiagCode.W113,
        d.span,
        s"${d.typeName} gets ${names(replaced)} of this block in the whole program, in place of the prelude's",
        Some(s"to keep the prelude's, wrap ${d.typeName} in a `data` type and satisfy the capability there")
      )

  /** A primitive, `String` or a data type of the prelude: a type whose members the prelude provides or derives. */
  private def builtInType(symbols: SymbolTable, typeName: String): Boolean =
    Satisfaction.primitives(typeName) || symbols.dataNamed(typeName).exists(symbols(_).owner == SymbolId.Prelude)

  /** Whether `m` is a member of the prelude that `typeName` already has from the prelude, which this check reports: one
    * of a capability every type has where it can (but `==` and the order on a primitive or `String`, which
    * `Premises.primitive` reports), `Clone` on a primitive, or one of a capability the prelude declares it satisfies.
    */
  private def replaces(symbols: SymbolTable, typeName: String, m: Denotation): Boolean =
    val cap = symbols.preludeName(m.owner)
    val primitive = Satisfaction.primitives(typeName)
    cap.nonEmpty && !(ordered(cap) && (primitive || typeName == "String" || typeName == "Array")) &&
    (everywhere(cap) || cap == "Clone" && primitive || TyperPhase.preludeSatisfactions.exists(p =>
      p.typeName == typeName && p.capRef.match
        case r: Trees.CapRef => symbols.prelude.get(r.name).exists(reaches(symbols, _, m.owner))
        case _               => false
    ))

  private def reaches(symbols: SymbolTable, from: SymbolId, to: SymbolId): Boolean =
    MemberTables.reached(symbols, from, None, BitSet.empty).exists(_._1 == to)
