package fixed.prover

/** A prover that is given no body of a function that a prop calls, so that it leaves open what only a body shows. What
  * the compiler does with a prop that is open or assumed is tested with it, on programs whose props the prover may
  * decide.
  */
object Unread:
  def prove(ob: Obligation, budget: Long): Result =
    val hypotheses = ob.hypotheses.filterNot(ob.instances.contains)
    Prover.prove(
      ob.copy(hypotheses = hypotheses, definitions = ob.definitions.filter(hypotheses.contains), instances = Nil),
      budget
    )
