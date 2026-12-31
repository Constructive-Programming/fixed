package fixed.qtt

import fixed.prover.PropVerdict
import fixed.typer.Program

/** A program with what the prover said of its props and with its quantities: what the phases after both read. */
trait Quantified extends Program:
  def props: List[PropVerdict]

  /** The quantities and the ownership of the program; none before they were found. */
  def quantities: Option[QuantityTable]
