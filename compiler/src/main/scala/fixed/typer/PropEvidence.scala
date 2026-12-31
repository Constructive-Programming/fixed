package fixed.typer

import fixed.ast.Trees
import fixed.core.{EffectBound, Type}
import fixed.prover.{Law, PropStatus}
import fixed.source.Span

/** What typing asks of the props of a program typed so far: the `laws` a goal may rest on (`spec/properties.md` Rule
  * P7.2.c), the names of those `proved` or `assumed`, and a capability's prop as a law of the members it calls.
  */
trait PropEvidence:
  type Judgement = (PropStatus, Option[String])
  def laws(unit: Program): List[Law]
  def counted(unit: Program, of: Set[Trees.PropDecl]): Set[String]
  def memberLaw(unit: Program, p: Trees.PropDecl, self: Type): Option[Law]
  def shows(unit: Program, p: Trees.PropDecl, self: Type): Judgement

/** What typing asks of the phases above it; `cleanups`: the effects that the releases of each function perform. */
final case class Later(props: PropEvidence, cleanups: Program => Map[Span, List[EffectBound]])
