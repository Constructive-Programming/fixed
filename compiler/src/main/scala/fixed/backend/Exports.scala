package fixed.backend

private[backend] object Exports:

  /** `a` and `exports` with an adapter for each exported function that [[Consume]] may erase a parameter of or borrow
    * one: another package passes every parameter, and gives it away (Rule CM6.3). The adapter, which [[Consume]] leaves
    * as it is, passes on what the function takes, and [[Rc]] drops the rest.
    */
  def floor(a: Analysed, exports: Map[String, String]): (Analysed, Map[String, String]) =
    val adapted = a.fns.filter(f =>
      exports.contains(f.name) && f.params.zip(a.demands.params.getOrElse(f.instance, Nil)).exists((p, n) =>
        n.root == Demand.Zero || p.ctype.counted && n.root == Demand.Read
      )
    )
    val name = (f: String) => s"$f#floor"
    val adapters = adapted.map { f =>
      val r: Atom.Var = Atom.Var("floor.r", f.ret)
      Fn(name(f.name), f.params, f.ret, Expr.Let(r, Rhs.Call(f.name, f.params, runtime = false), Expr.Ret(r)))
    }
    val moved = adapted.map(_.name).toSet
    (a.copy(fns = a.fns ++ adapters), exports.map((f, symbol) => (if moved(f) then name(f) else f) -> symbol))

  /** What other packages call `name` by: an alias, or, as they give no destination (Rule MM7.1), a function that calls
    * it with null.
    */
  def entry(symbol: String, name: String, types: List[String], ret: String, destination: Boolean): String =
    if !destination then s"@\"$symbol\" = alias $ret (${types.mkString(", ")}), ptr $name\n"
    else
      val args = types.zipWithIndex.map((t, i) => s"$t %$i")
      s"define $ret @\"$symbol\"(${args.mkString(", ")}) {\n" +
        s"  %r = tail call $ret $name(${(args :+ "ptr null").mkString(", ")})\n  ret $ret %r\n}\n"
