package fixed.backend

import java.util.regex.{Matcher, Pattern}

import scala.collection.mutable.{HashMap, LinkedHashMap}

/** The LLVM IR of a program that a link compiled from several packages ([[Early]]), as one module for each package
  * ([[ThinLink]]): an edit of one package then leaves the modules of the others as they were, as far as its functions are
  * not copied or fused into theirs. Only the text of a module counts, so what the compiler named by counting, and all that
  * is local to a function, is numbered by its place in its module.
  */
private[backend] object LinkUnits:

  /** A name, and what may hold an `@` or a `!` and is none: a text, a local name, a string of metadata. */
  private val token = "c\"[^\"]*\"|%\"[^\"]*\"|!\"[^\"]*\"|(@\"[^\"]*\"|@[\\w.$-]+|!\\d+)".r

  /** A local name or the label of a block, and what is none. */
  private val local =
    "c\"[^\"]*\"|!\"[^\"]*\"|@\"[^\"]*\"|(%)(\"[^\"]*\"|[\\w.$-]+)|(?m)^()(\"[^\"]*\"|[\\w.$-]+)(?=:)".r

  /** A name that the compiler made by counting. */
  private val counted = "(@(?:str|static|nullary|fx_site|fx_lane)\\.|!)0*\\d+".r

  final private case class Item(name: String, text: String):
    lazy val refs: List[String] =
      token.findAllMatchIn(text).flatMap(m => Option(m.group(1))).filter(_ != name).toList.distinct
    def function: Boolean = text.startsWith("define ")
    def variable: Boolean = text.contains(" = internal global ")

  /** The modules of `ir`, a program whose `main` is of the first of `packages`, each with its package. All is one module
    * where two would share a variable.
    */
  def apply(ir: String, packages: List[String]): List[(String, String)] =
    val (items, types) = parsed(ir)
    val byName = items.map(i => i.name -> i).toMap
    val functions = items.filter(_.function)
    val named = functions.map(f => f.name -> owner(f.name, packages)).toMap
    val lanes = functions.flatMap(f => f.refs.filter(_.startsWith("@fx_lane.")).map(_ -> named(f.name))).toMap
    val of = named ++ lanes
    val needs = packages.map(p => p -> reached(functions.filter(f => of(f.name) == p), byName))
    val shared = needs.flatMap(_._2.filter(_.variable).map(_.name))
    if shared.distinct.sizeIs != shared.size then List(packages.head -> ir)
    else
      val abroad = needs.flatMap((p, all) => all.filter(i => i.function && of(i.name) != p).map(_.name)).toSet
      packages.zip(needs.map(_._2)).filter((p, _) => of.valuesIterator.contains(p)).map { (p, all) =>
        p ->
          (types + numbered(all.map(i => text(i, here = of.get(i.name).forall(_ == p), abroad)).map(locals).mkString))
      }

  /** What a program must not reach in code that a package compiled, if the link compiled the rest: a handler that
    * captures a continuation, as the rest would keep none; and what prints a value by its witness or a closure by its tag,
    * as those of the rest do not say how.
    */
  private val apart = Set("@fx_prompt_next", "@fx_diag_witness", "@fx_diag_closure")

  private val foreign = "@\"([^\":]+)::[^\"]*\"".r

  /** The modules among `compiled`, by package, that have what functions `called`, as `package::function`, reach, or why
    * they cannot stand beside code that the link compiled. A `main` among them is another function there.
    */
  def beside(called: Set[String], compiled: Map[String, String]): Either[String, List[(String, String)]] =
    val items = HashMap.empty[String, Map[String, Item]]
    def item(pkg: String, name: String): Option[Item] =
      items.getOrElseUpdate(pkg, compiled.get(pkg).fold(Map.empty)(parsed(_)._1.map(i => i.name -> i).toMap)).get(name)
    def home(name: String, in: String): String = name match
      case s"@\"$pkg::$_\"" if compiled.contains(pkg) => pkg
      case _                                          => in
    def next(pkg: String, name: String): List[(String, String)] =
      val code = name match
        case s"@\"fx.tag.$id\"" => List(s"@\"fx.code.$id\"", s"@\"fx.own.$id\"")
        case _                  => Nil
      (code ++ item(pkg, name).toList.flatMap(_.refs)).map(n => home(n, pkg) -> n)
    @annotation.tailrec
    def reach(open: Set[(String, String)], seen: Set[(String, String)]): Set[(String, String)] =
      if open.isEmpty then seen else reach(open.flatMap(next) -- seen -- open, seen ++ open)
    val from = called.map(f => s"@\"$f\"").map(n => home(n, "") -> n)
    val run = reach(from, Set.empty)

    /** A module is linked whole, so the ones that any code of it names are needed too. */
    @annotation.tailrec
    def modules(all: Set[String]): Set[String] =
      val more = all ++ all.flatMap(p => foreign.findAllMatchIn(compiled(p)).map(_.group(1)).filter(compiled.contains))
      if more == all then all else modules(more)
    from.find(item(_, _).isEmpty).map(_._2).orElse(run.map(_._2).find(apart)).map(n =>
      s"$n is in code that a package compiled"
    ).toLeft(modules(run.map(_._1)).toList.sorted.map(p =>
      p -> compiled(p).replace("@\"fx_u_main\"", "@\"fx_u_main.compiled\"")
    ))

  /** The items of `ir` that have a name, and the lines of its types. */
  private def parsed(ir: String): (List[Item], String) =
    val lines = ir.linesWithSeparators
    val (types, texts) = Iterator.continually(lines.nextOption()).takeWhile(_.isDefined).flatten.map(line =>
      if line.startsWith("define ") then line + lines.takeWhile(_.trim != "}").mkString + "}\n" else line
    ).filter(text => List("%", "define ", "declare ", "@", "!").exists(text.startsWith)).toList.partition(_.startsWith(
      "%"
    ))
    val items = texts.flatMap(t =>
      token.findAllMatchIn(t).flatMap(m => Option(m.group(1))).nextOption().map(Item(_, t))
    )
    (items, types.mkString)

  /** The functions `own`, and after them all that they name, in the order they name it. */
  private def reached(own: List[Item], byName: Map[String, Item]): List[Item] =
    val seen = LinkedHashMap.from(own.map(i => i.name -> i))
    @annotation.tailrec
    def go(open: List[Item]): Unit =
      val found = open.flatMap(_.refs).distinct.flatMap(byName.get).filterNot(i => seen.contains(i.name))
      found.foreach(i => seen(i.name) = i)
      if found.nonEmpty then go(found.filterNot(_.function))
    go(own)
    seen.values.toList

  /** The package of function `name`: the first whose function or type the name has. A function of the program's own
    * package has no mark, nor has a copy for a lambda of it.
    */
  private def owner(name: String, packages: List[String]): String =
    val root = packages.head
    val own = s"(?<![\\w.])${Pattern.quote(root)}::|(?:lambda|fused)\\.\\d+(?![\\d:\\[])".r
    def marked(p: String) = s"[:\\[]${Pattern.quote(p.replace('.', '/'))}(?![\\w/])|(?<![\\w.])${Pattern.quote(p)}::".r
    if own.findFirstIn(name).isDefined then root
    else packages.tail.find(marked(_).findFirstIn(name).isDefined).getOrElse(root)

  /** `i` in a module: a function of another one is declared, and one that another names, in code or in a table, is no longer
    * `internal`. */
  private def text(i: Item, here: Boolean, abroad: Set[String]): String =
    if !i.function || (here && !abroad(i.name)) then i.text
    else
      val open = i.text.replaceFirst("^define (internal )?", "define hidden ")
      if here then open else open.linesIterator.next().replaceFirst("^define", "declare").stripSuffix(" {") + "\n"

  private def numbered(text: String): String =
    val numbers = HashMap.empty[String, Int]
    token.replaceAllIn(
      text,
      _.matched match
        case name @ counted(kind) => s"$kind${numbers.getOrElseUpdate(name, numbers.size)}"
        case other                => Matcher.quoteReplacement(other)
    )

  /** `text`, of a function, with its local names numbered. */
  private def locals(text: String): String =
    val numbers = HashMap.empty[String, Int]
    local.replaceAllIn(
      text,
      m =>
        val name = Option(m.group(2)).orElse(Option(m.group(4))).filterNot(_.startsWith("fx."))
        Matcher.quoteReplacement(name.fold(m.matched)(n =>
          s"${if m.matched.startsWith("%") then "%" else ""}v${numbers.getOrElseUpdate(n, numbers.size)}"
        ))
    )
