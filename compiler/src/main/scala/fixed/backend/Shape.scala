package fixed.backend

import fixed.core.{EffectRow, Type, render}

/** What the passes after lowering ask of a type, for Core that a link compiles ([[Early]]) and that has names for types
  * only ([[Shape.Names]]): whether it is codata, names some or may have some at any depth; the number of slots of each
  * variant of a cell, and the type of each; and the type of each word of a flat value.
  */
final case class Shape(
    codata: Boolean,
    mentions: Boolean,
    carries: Boolean,
    cells: List[Option[Int]],
    slots: List[Option[String]],
    words: List[Option[String]]
):
  private[backend] def renamed(name: String => String): Shape =
    copy(slots = slots.map(_.map(name)), words = words.map(_.map(name)))

object Shape:

  /** The types of a package by name: the type of each variable and the [[Shape]] of each type that has one or has a type
    * parameter in it. In a name, a type parameter is the name of its witness in brackets, and a data type of a package has
    * that package before it.
    */
  final case class Names(of: Map[String, String] = Map.empty, shapes: Map[String, Shape] = Map.empty):
    /** With `mark` after each name of a type parameter's witness. */
    private[backend] def marked(mark: String): Names =
      val name = (k: String) => filled(k, w => Some(s"<$w$mark>"))
      Names(of.map((x, k) => s"$x$mark" -> name(k)), shapes.map((k, s) => name(k) -> s.renamed(name)))

    private[backend] def ++(that: Names): Names = Names(of ++ that.of, shapes ++ that.shapes)

  private val parameter = "<([^<>]+)>".r

  /** Type name `k` with `to` in place of each type parameter, given by its witness, that it says something of. */
  private[backend] def filled(k: String, to: String => Option[String]): String =
    parameter.replaceAllIn(
      k,
      m => scala.util.matching.Regex.quoteReplacement(to(m.group(1)).getOrElse(m.matched))
    )

  /** The type parameters in type name `k`, by their witnesses. */
  private[backend] def parameters(k: String): List[String] = parameter.findAllMatchIn(k).map(_.group(1)).toList

  private[backend] def open(k: String): Boolean = parameters(k).nonEmpty

  /** What is known of the type with the name that `to` gives `k`, whose shape is `one`, where `parts` are the types
    * put in and `words` whether one of them has several words: its cells then have another size, which is not known.
    */
  private[backend] def made(one: Shape, parts: List[Shape], words: Boolean, to: String => String): Shape =
    val all = one.renamed(to).copy(
      mentions = one.mentions || parts.exists(_.mentions),
      carries = one.carries || parts.exists(_.carries),
      words = Nil
    )
    if words then all.copy(cells = Nil, slots = Nil) else all

  /** The names of the types of variables `xs` of package `pkg` and of `more`. */
  private[backend] def names(lower: Lower, pkg: String, xs: List[String], more: List[Type]): (Names, Type => String) =
    val symbols = lower.symbols.qualified(pkg)
    val known = scala.collection.mutable.HashMap.empty[Type, String]
    def name(t: Type): String = known.getOrElseUpdate(t, symbols.render(named(lower, t)))
    def shape(t: Type): Shape =
      val variants = lower.dataOf(t).fold(0)((d, _) => lower.symbols.variantsOf(d).size)
      val cells = List.tabulate(variants)(lower.cellSize(t, _))
      val most = cells.flatten.maxOption.getOrElse(0)
      val words = lower.wordTypes(t)
      Shape(
        lower.isCodata(t),
        lower.codata(t),
        lower.carries(t),
        if cells.exists(_.isDefined) then cells else Nil,
        List.tabulate(most)(lower.slotType(t, _).map(name)),
        if words == List(Some(t)) then Nil else words.map(_.map(name))
      )
    val typed = xs.flatMap(x => lower.types.get(x).orElse(lower.openTypes.get(x)).map(x -> _))
    val none = Shape(codata = false, mentions = false, carries = false, Nil, Nil, Nil)
    val shapes = (typed.map(_._2) ++ more).distinct.distinctBy(name).map(t => t -> shape(t))
      .filter((t, s) => s != none || open(name(t)) && !lower.isTypeParam(t)).map((t, s) => name(t) -> s).toMap
    (Names(typed.map((x, t) => x -> name(t)).filter((_, k) => shapes.contains(k)).toMap, shapes), name)

  /** `t` with the names of its type parameters, and without rows, which no cell depends on. */
  private def named(lower: Lower, t: Type): Type = t match
    case _ if lower.isTypeParam(t) => Type.PrimType(s"<${lower.witnessVar(t).name}>")
    case a: Type.ArrowType         => a.copy(fx = EffectRow.empty).mapChildren(named(lower, _))
    case other                     => other.mapChildren(named(lower, _))
