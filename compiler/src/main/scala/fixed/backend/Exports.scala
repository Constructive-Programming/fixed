package fixed.backend

private[backend] object Exports:

  /** What other packages call `name` by: an alias, or, as they give no destination (Rule MM7.1), a function that calls
    * it with null.
    */
  def entry(symbol: String, name: String, types: List[String], ret: String, destination: Boolean): String =
    if !destination then s"@\"$symbol\" = alias $ret (${types.mkString(", ")}), ptr $name\n"
    else
      val args = types.zipWithIndex.map((t, i) => s"$t %$i")
      s"define $ret @\"$symbol\"(${args.mkString(", ")}) {\n" +
        s"  %r = tail call $ret $name(${(args :+ "ptr null").mkString(", ")})\n  ret $ret %r\n}\n"
