package fixed.backend

/** Whether each function built does no more with its parameters than the demands say that [[Consume]] erases and borrows
  * them by. They are inferred before [[Versions]], [[Kept]] and [[Regions]] copy and change functions, and a copy goes by
  * those of its original ([[Fn.instance]]): so they are inferred again from the code of the copies. The proof in
  * `formal/Fixed/Memory/Runtime/Spare.lean` is about demands inferred from the code that runs.
  */
object CopyNeeds:

  /** Parameter `param` of `fn`, of which `found` is inferred, not `said`. */
  final case class Excess(fn: String, param: Int, said: String, found: Need):
    override def toString: String =
      val parts = found.parts.toList.map { case ((k, slot), d) => s"$k#$slot ${d.show}" }.sorted
      s"parameter $param of `$fn` is $said, but its code asks ${(found.root.show :: parts).mkString(", ")}"

  /** What was compared: parameters, those of copies among them, and those spare in the code built (Rule PR8.2.c). */
  final case class Report(params: Int, copies: Int, spare: Int, excess: List[Excess])

  def apply(a: Analysed, built: Regions.Built): Report =
    val again = a.infer(a.fns).params
    val said =
      for
        f <- a.fns
        (n, i) <- a.demands.params.getOrElse(f.instance, Nil).zipWithIndex
        limit <- if n.root == Demand.Zero then Some(unused) else Option.when(Consume.readOnly(n))(read)
      yield (f, i, limit)

    /** Without the erased parameters, as [[Regions.Built.spare]] counts them. */
    val after = a.infer(built.fns).params
    val spare = built.spare.toList.flatMap((f, at) => at.toList.map(f -> _))
    Report(
      said.size,
      said.count((f, _, _) => f.name != f.instance),
      spare.size,
      said.flatMap((f, i, limit) => limit(f.name, i, again(f.name)(i))) ++
        spare.flatMap((f, i) => read(f, i, after(f)(i)))
    )

  private def unused(f: String, i: Int, n: Need) = Option.when(n.root != Demand.Zero)(Excess(f, i, "unused", n))

  private def read(f: String, i: Int, n: Need) =
    Option.when(n.root != Demand.Zero && !Consume.readOnly(n))(Excess(f, i, "only read", n))
