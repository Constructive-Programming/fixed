package fixed.prover

/** A prover that is given no function body, for tests of what the compiler does with a prop that is open or assumed. */
object Unread:
  def prove(ob: Obligation, budget: Long): Result =
    val hypotheses = ob.hypotheses.filterNot(ob.instances.contains)
    Prover.prove(
      ob.copy(hypotheses = hypotheses, definitions = ob.definitions.filter(hypotheses.contains), instances = Nil),
      budget
    )
