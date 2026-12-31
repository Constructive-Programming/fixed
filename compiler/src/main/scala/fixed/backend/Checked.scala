package fixed.backend

import fixed.qtt.Quantified

/** A checked program; `externalNeeds`: the table entries, by place and number, that each function of a package calls. */
trait Checked extends Quantified:
  def constantSteps: Int
  def externalNeeds: Map[String, List[(Int, Int)]]
