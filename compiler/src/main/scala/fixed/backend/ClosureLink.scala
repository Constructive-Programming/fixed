package fixed.backend

/** The calls of closures in packages, which the application link writes (`spec/compilation_model.md` Rule CM8.8.a): a
  * package does not know the closures its callers make. Its IR has a symbol for the tag of each closure it builds
  * ([[tag]]) and for the function that calls a closure of given kinds ([[call]]), and lists its closures ([[line]]).
  * The link numbers the closures of all packages and writes each function. Inside a program the compiler does the same before it infers demands ([[Dispatch]]).
  */
object ClosureLink:

  /** The code of closure `id` for a caller that owns all it passes (`own`), or for any caller. */
  private def code(id: String, own: Boolean): String = s"@\"fx.${if own then "own" else "code"}.$id\""

  /** The tag of closure `id` in `bits` bits. */
  private[backend] def tag(id: String, bits: Int): String = s"ptrtoint (ptr @\"fx.tag.$id\" to i$bits)"

  private[backend] def tagSymbol(id: String): String = s"@\"fx.tag.$id\" = external global i8\n"

  /** The function that calls a closure with arguments and a result of `kinds`. */
  private[backend] def call(kinds: String, own: Boolean): String =
    s"@\"fx.fn.${if own then "own" else "code"}.$kinds\""

  /** What a call passes for arguments of types `args`: where values are `flat`, also storage for the result's words. */
  private[backend] def passed(args: List[CType], flat: Boolean): List[CType] =
    if flat then args :+ CType.Slot("") else args

  /** The kinds of arguments and a result: `_` for a slot, whose type the witness of one side knows. */
  private[backend] def kinds(args: List[CType], ret: CType): String =
    def kind(t: CType): String = t match
      case CType.Int(bits, signed)  => s"${if signed then "i" else "u"}$bits"
      case CType.Float(bits)        => s"f$bits"
      case CType.Slot(_)            => "_"
      case CType.Imm(width, tagged) => s"m$width${if tagged then "t" else ""}"
      case CType.Words(ts)          => ts.map(kind).mkString("w", ":", "")
      case other                    => other.toString.toLowerCase
    (args :+ ret).map(kind).mkString(".")

  private val prefix = "; fx.closure "

  /** The line of a module whose values are flat: such code and other code pass a record in different ways. */
  private[backend] val flat = "; fx.flat\n"

  /** What a module says of closure `id`, a function of `fn`'s kinds that a diagnostic prints as `shown`: the line the link
    * reads, and the names it calls the code by.
    */
  private[backend] def line(id: String, fn: Fn, exclusive: String, flat: Boolean, shown: String): String =
    val args = passed(fn.params.drop(1).map(_.ctype), flat)
    val types = ("ptr" :: args.map(_ => "i64")).mkString(", ")
    val entries = List(false -> fn.name, true -> exclusive).map((own, f) =>
      s"${code(id, own)} = alias i64 ($types), ptr ${EmitLLVM.user(f)}\n"
    )
    s"$prefix${kinds(args, fn.ret)}\t$id\t$shown\n${entries.mkString}"

  final private case class Closure(kinds: List[String], id: String, shown: String)

  private val tagged = "ptrtoint \\(ptr @\"fx\\.tag\\.([^\"]*)\" to i(\\d+)\\)".r
  private val tagSymbols = "@\"fx\\.tag\\.[^\"]*\" = external global i8\n".r
  private val called = "declare i64 @\"fx\\.fn\\.(own|code)\\.([^\"]*)\"\\([^)]*\\)\n?".r

  /** The modules `irs` of an application with the tags of their closures, and a module of the functions that call them, or
    * nothing where none is called. The application comes first and takes the last tags, so that a closure more in it
    * leaves the other modules as they were ([[ThinLink]]).
    */
  def units(irs: List[String]): Either[String, (List[String], String)] =
    numbered(irs).map((closures, modules) => (modules, calls(irs, closures, "")))

  /** The modules of [[units]] with the functions in the first, for a link that makes one module of all. */
  def apply(irs: List[String]): Either[String, List[String]] =
    numbered(irs).map { (closures, modules) =>
      modules.take(1).map(m => called.replaceAllIn(m, "") + calls(irs, closures, m)) ++ modules.drop(1)
    }

  /** The closures of `irs` by tag, and `irs` with the tags. */
  private def numbered(irs: List[String]): Either[String, (List[Closure], List[String])] =
    val closures = irs.reverse.flatMap(listed)
    val tags = closures.map(_.id).zipWithIndex.toMap
    if irs.exists(_.contains("%fx.code = type")) then
      Left("a package was compiled by an older compiler, whose closures hold code pointers: compile it again")
    else if irs.map(_.contains(flat)).distinct.sizeIs > 1 then
      Left("some packages were compiled with `--no-flat-values` and some without: compile all of them alike")
    else if closures.sizeIs >= 0x10000 then Left(s"the application has ${closures.size} closures; a tag has 16 bits")
    else
      Right(closures -> irs.map(ir =>
        tagged.replaceAllIn(
          tagSymbols.replaceAllIn(ir, ""),
          m => signed(tags(m.group(1)), m.group(2).toInt).toString
        )
      ))

  /** The functions that `irs` call, to put into `module`. */
  private def calls(irs: List[String], closures: List[Closure], module: String): String =
    val here = listed(module).map(_.id).toSet
    val wanted = irs.flatMap(called.findAllMatchIn(_).map(m => (m.group(1) == "own", m.group(2)))).distinct.sorted.map {
      (own, kinds) =>
        val ids =
          closures.zipWithIndex.filter((c, _) => agree(c.kinds, kinds.split('.').toList)).map((c, t) => c.id -> t)
        (own, kinds, ids)
    }
    val foreign = wanted.flatMap((own, kinds, ids) => ids.map(_._1).filterNot(here).map(id => code(id, own) -> kinds))
      .distinctBy(_._1)
      .map((c, kinds) => s"declare i64 $c(${("ptr" :: slots(kinds).map(_ => "i64")).mkString(", ")})\n")
    val stop = "declare void @fx_unreachable()\n"
    "\n" + foreign.mkString +
      (if wanted.isEmpty || module.contains(stop.trim) then "" else stop) +
      wanted.map((own, kinds, ids) => function(kinds, own, ids)).mkString +
      (if irs.exists(_.contains("@fx_diag_closure(")) then names(closures) else "")

  private def signed(tag: Int, bits: Int): Int = if bits == 16 then tag.toShort.toInt else tag

  private def listed(ir: String): List[Closure] =
    ir.linesIterator.filter(_.startsWith(prefix)).map(_.drop(prefix.length).split("\t", 3)).collect {
      case Array(ks, id, shown) => Closure(ks.split('.').toList, id, shown)
    }.toList

  /** Whether a call of kinds `b` may be one of a closure of kinds `a`: equal, where both are known. */
  private def agree(a: List[String], b: List[String]): Boolean =
    a.size == b.size && a.zip(b).forall((x, y) => x == y || x == "_" || y == "_")

  private def slots(kinds: String): List[String] = kinds.split('.').toList.init

  private def function(kinds: String, own: Boolean, closures: List[(String, Int)]): String =
    val args = slots(kinds).indices.map(i => s"i64 %a$i")
    val passed = ("ptr %f" +: args).mkString(", ")
    val (cases, blocks) = closures.map { (id, tag) =>
      s"i16 ${signed(tag, 16)}, label %c$tag" ->
        s"c$tag:\n  %r$tag = tail call i64 ${code(id, own)}($passed)\n  ret i64 %r$tag\n"
    }.unzip
    s"define hidden i64 ${call(kinds, own)}($passed) {\n" +
      "  %p = getelementptr inbounds i8, ptr %f, i64 8\n  %t = load i16, ptr %p\n" +
      s"  switch i16 %t, label %none [ ${cases.mkString(" ")} ]\n${blocks.mkString}" +
      "none:\n  call void @fx_unreachable()\n  unreachable\n}\n"

  /** What `fx_diag_closure` prints, by tag. */
  private def names(closures: List[Closure]): String =
    val strings = closures.zipWithIndex.map((c, i) => EmitLLVM.stringGlobal(s"fx.shown.$i", c.shown)).mkString
    s"$strings@fx_diag_fn_table = constant [${closures.size} x ptr] [" +
      closures.indices.map(i => s"ptr @fx.shown.$i").mkString(", ") +
      s"]\n@fx_diag_fn_count = constant i64 ${closures.size}\n"
