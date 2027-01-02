package fixed.backend

private[backend] object Exports:

  /** Whether `f`, a function not of this module, is another package's and not the runtime's. */
  def imported(f: String): Boolean = f.contains("::")

  /** The functions of other packages that `f` calls, and that of its own package's compiled code ([[Early.forwards]]). */
  def called(f: Fn): List[String] =
    Core.lets(f.body).map(_._2).flatMap {
      case c: Rhs.Call if c.runtime && imported(c.fn) => Some(c.fn)
      case _                                          => None
    }

  /** `a` and `exports` with an adapter for each exported function that [[Consume]] may erase a parameter of or borrow
    * one: another package passes every parameter, and gives it away (Rule CM6.3). The adapter, which [[Consume]] leaves
    * as it is, passes on what the function takes, and [[Rc]] drops the rest.
    */
  def floor(a: Analysed, exports: Map[String, String]): (Analysed, Map[String, String]) =
    def kept(f: Fn): List[Atom.Var] =
      f.params.zip(a.demands.params.getOrElse(f.instance, Nil)).collect {
        case (p, n) if n.root == Demand.Zero || p.ctype.counted && n.root == Demand.Read => p
      }
    val adapted = a.fns.filter(f => exports.contains(f.name) && kept(f).nonEmpty)
    val name = (f: String) => s"$f#floor"
    val adapters = adapted.map { f =>
      val r: Atom.Var = Atom.Var("floor.r", f.ret)
      val call: Expr = Expr.Let(r, Rhs.Call(f.name, f.params, runtime = false), Expr.Ret(r))
      val sizes = bound(kept(f).flatMap(Core.witnessOf), Core.lets(f.body).map((x, rhs) => x.name -> (x, rhs)).toMap)
      Fn(name(f.name), f.params, f.ret, sizes.foldRight(call)((l, b) => Expr.Let(l._1, l._2, b)))
    }
    val moved = adapted.map(_.name).toSet
    (a.copy(fns = a.fns ++ adapters), exports.map((f, symbol) => (if moved(f) then name(f) else f) -> symbol))

  /** The lets among `lets` that `vs` are bound by, after those that they need: a function computes the witness of an
    * instance itself ([[Accessors]]), and who drops a parameter of that type needs it.
    */
  private def bound(vs: List[Atom.Var], lets: Map[String, (Atom.Var, Rhs)]): List[(Atom.Var, Rhs)] =
    vs.flatMap(v => lets.get(v.name)).flatMap((x, rhs) => bound(Core.atoms(rhs).flatMap(Core.vars), lets) :+ (x, rhs))
      .distinct

  /** What other packages call `name` by: an alias, or, as they give no destination (Rule MM7.1), a function that calls
    * it with null.
    */
  def entry(symbol: String, name: String, types: List[String], ret: String, destination: Boolean): String =
    if !destination then s"@\"$symbol\" = alias $ret (${types.mkString(", ")}), ptr $name\n"
    else
      val args = types.zipWithIndex.map((t, i) => s"$t %$i")
      s"define $ret @\"$symbol\"(${args.mkString(", ")}) {\n" +
        s"  %r = tail call $ret $name(${(args :+ "ptr null").mkString(", ")})\n  ret $ret %r\n}\n"
