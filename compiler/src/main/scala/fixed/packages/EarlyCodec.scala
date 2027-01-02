package fixed.packages

import scala.collection.mutable

import fixed.backend.*
import fixed.core.Type
import fixed.json.ArtifactJson.*

/** JSON codec for the Core that a link compiles with its callers ([[fixed.backend.Early]], Rule CM7.3). It is Core of an
  * earlier pass than that of [[CoreCodec]]: data may be flat, a witness says what type it was made for, and each type is
  * written once, in a table that the code names it by.
  */
private[packages] object EarlyCodec:

  def encode(e: Early): Value =
    val codec = Writer()
    val fns = Value.Arr(e.fns.map(codec.encodeFn))
    obj(
      "types" -> Value.Arr(codec.types),
      "fns" -> fns,
      "names" -> encodeNames(e.types),
      "marks" -> Value.Obj(Early.Mark.values.toList.flatMap(m =>
        e.marks.get(m).filter(_.nonEmpty).map(names => m.toString -> strArr(names.toList.sorted))
      )),
      "failures" -> Value.Obj(e.failures.toList.sorted.map((id, key) => id.toString -> Value.Str(key))),
      "arithmetic" -> Value.Bool(e.arithmetic),
      "laws" -> Value.Obj(e.laws.toList.sorted.map((f, z) => f -> Value.Str(z))),
      "structures" ->
        Value.Obj(e.members.values.map(_.of).toList.distinct.sortBy(_.name).map(s => s.name -> strArr(s.variants))),
      "members" -> Value.Obj(e.members.toList.sortBy(_._1).map((f, m) =>
        f -> obj(
          "kind" -> Value.Str(m.kind.toString),
          "of" -> Value.Str(m.of.name),
          "skips" -> Value.Bool(m.skips),
          "holeless" -> Value.Bool(m.holeless)
        )
      ))
    )

  /** A number by which lowering made a name its own. */
  private val counted = "(\\.|\\$k)(\\d+)".r

  /** The hash of `e`, whatever numbers lowering had come to where it made the names in it: one more variable in another
    * function of the package changes no hash. The literals count as they are.
    */
  def hashOf(e: Early): String =
    val seen = mutable.HashMap.empty[String, Int]
    val codec = Writer()
    val code = counted.replaceAllIn(
      render(obj("fns" -> Value.Arr(e.fns.map(codec.encodeFn)), "types" -> Value.Arr(codec.types))),
      m => java.util.regex.Matcher.quoteReplacement(m.group(1) + seen.getOrElseUpdate(m.group(2), seen.size))
    )
    val literals = e.fns.flatMap(f => Early.atoms(f.body)).collect { case a: (Atom.StrC | Atom.FloatC) => a.toString }
    val facts = e.marks.toList.flatMap((m, names) => names.map(x => s"$m $x")) ++ e.types.of.map((x, k) => s"$x: $k") ++
      e.types.shapes.map((k, s) => s"$k = $s") ++ e.members.map((f, m) => s"$f is $m") ++
      e.laws.map((f, z) => s"$f from $z")
    val told = facts.map(counted.replaceAllIn(
      _,
      m => java.util.regex.Matcher.quoteReplacement(m.group(1) + seen.get(m.group(2)).fold("?")(_.toString))
    ))
    sha256((code :: literals ++ told.sorted).mkString("\n"))

  def decode(pkg: String, v: Value): Option[Early] =
    for
      fs <- asObj(v)
      types <- arr(fs, "types").flatMap(
        _.foldLeft(Option(Vector.empty[CType]))((known, t) => known.flatMap(ts => Reader(ts).whole(t).map(ts :+ _)))
      )
      fns <- listField(fs, "fns")(Reader(types).decodeFn)
      names <- fs.get("names").flatMap(decodeNames)
      named <- fs.get("marks").flatMap(asObj)
      marks <- traverse(named.keys.toList)(k =>
        for m <- Early.Mark.values.find(_.toString == k); names <- strListField(named, k) yield m -> names.toSet
      )
      failures <- mapField(fs, "failures") { case Value.Str(key) => Some(key); case _ => None }
      ids <- traverse(failures.toList)((id, key) => scala.util.Try(BigInt(id)).toOption.map(_ -> key))
      arithmetic <- bool(fs, "arithmetic")
      laws <- mapField(fs, "laws")(text)
      structures <- mapField(fs, "structures") { case Value.Arr(vs) => traverse(vs.toList)(text); case _ => None }
      members <- mapField(fs, "members")(decodeMember(_, structures))
    yield Early(pkg, fns, names, marks.toMap, ids.toMap, arithmetic, laws, members)

  private def decodeMember(v: Value, structures: Map[String, List[String]]): Option[LinkFusion.Member] =
    for
      fs <- asObj(v)
      k <- str(fs, "kind")
      kind <- Fusion.Kind.values.find(_.toString == k)
      name <- str(fs, "of")
      variants <- structures.get(name)
      skips <- bool(fs, "skips")
      holeless <- bool(fs, "holeless")
    yield LinkFusion.Member(kind, LinkFusion.Structure(name, variants), skips, holeless)

  /** The names of types, each written once, and the type of each variable by its number among them. */
  private def encodeNames(names: Shape.Names): Value =
    val shapes = names.shapes.toList.sortBy(_._1)
    val number = shapes.map(_._1).zipWithIndex.toMap
    def optional[A](xs: List[Option[A]])(to: A => Value) = Value.Arr(xs.map(_.fold[Value](Value.Null)(to)))
    obj(
      "shapes" -> Value.Arr(shapes.map((k, s) =>
        obj(
          "name" -> Value.Str(k),
          "codata" -> Value.Bool(s.codata),
          "mentions" -> Value.Bool(s.mentions),
          "carries" -> Value.Bool(s.carries),
          "cells" -> optional(s.cells)(Value.Num(_)),
          "slots" -> optional(s.slots)(Value.Str(_)),
          "words" -> optional(s.words)(Value.Str(_)),
          "fields" -> Value.Arr(s.fields.map(ks => Value.Arr(ks.map(Value.Str(_)))))
        )
      )),
      "of" -> encodeMap(names.of)(k => Value.Num(number(k)))
    )

  private def decodeNames(v: Value): Option[Shape.Names] =
    def optional[A](fs: Fields, k: String)(of: Decoder[A]) =
      listField(fs, k) { case Value.Null => Some(None); case x => of(x).map(Some(_)) }
    for
      fs <- asObj(v)
      shapes <- listField(fs, "shapes")(s =>
        for
          s <- asObj(s)
          k <- str(s, "name")
          codata <- bool(s, "codata")
          mentions <- bool(s, "mentions")
          carries <- bool(s, "carries")
          cells <- optional(s, "cells")(number)
          slots <- optional(s, "slots")(text)
          words <- optional(s, "words")(text)
          fields <- listField(s, "fields") { case Value.Arr(ks) => traverse(ks.toList)(text); case _ => None }
        yield k -> Shape(codata, mentions, carries, cells, slots, words, fields)
      )
      of <- mapField(fs, "of")(number(_).flatMap(shapes.lift).map(_._1))
      if shapes.distinctBy(_._1).sizeIs == shapes.size && shapes.forall(_._2.cells.flatten.forall(_ >= 0))
    yield Shape.Names(of, shapes.toMap)

  /** What a place or a witness says besides, in Core that a link compiles. */
  private trait Exact extends CoreCodec:
    override protected def madeFor(w: Atom.StaticWitness): List[(String, Value)] =
      w.of.map("of" -> encodeCType(_)).toList ++ w.source.collect { case Type.PrimType(k) => "source" -> Value.Str(k) }
    override protected def encodeMost(p: Past): List[(String, Value)] = List("most" -> Value.Num(p.most))

  /** Writes each type as its number in `types`. */
  final private class Writer extends Exact:
    private val known = mutable.LinkedHashMap.empty[CType, (Int, Value)]
    def types: List[Value] = known.values.map(_._2).toList

    override protected def encodeCType(t: CType): Value =
      def each(ts: List[CType]) = Value.Arr(ts.map(encodeCType))
      val (at, _) = known.getOrElse(
        t, {
          val whole = t match
            case CType.Words(ts)                          => tagged("words", "types" -> each(ts))
            case CType.Flat(form, spare, variants, words) =>
              tagged(
                "flat",
                "form" -> encodeForm(form),
                "spare" -> numbers(List(spare.at, spare.first, spare.free)),
                "variants" -> Value.Arr(variants.map(each)),
                "words" -> each(words)
              )
            case _ => super.encodeCType(t)
          known(t) = (known.size, whole)
          known(t)
        }
      )
      Value.Num(at)

  /** Reads types of `types`, by number. */
  final private class Reader(types: Vector[CType]) extends Exact:
    override protected def decodeCType(v: Value): Option[CType] = number(v).flatMap(types.lift)

    /** A type of the table, whose parts are before it there. */
    def whole(v: Value): Option[CType] =
      asObj(v).flatMap(fs =>
        str(fs, "kind").flatMap {
          case "words" => listField(fs, "types")(decodeCType).map(CType.Words(_))
          case "flat"  =>
            for
              form <- fs.get("form").flatMap(decodeForm)
              spare <- ints(fs, "spare").collect { case List(at, first, free) => Spare(at, first, free) }
              variants <- listField(fs, "variants")(items(_)(decodeCType))
              words <- listField(fs, "words")(decodeCType)
              if words.nonEmpty && fits(form, variants)
            yield CType.Flat(form, spare, variants, words)
          case _ => super.decodeCType(v)
        }
      )

  /** Whether `form` can be that of a value with `variants`. */
  private def fits(form: Form, variants: List[List[CType]]): Boolean = form match
    case Form.Numbers(firsts)      => firsts.sizeIs == variants.size
    case Form.Among(large, firsts) => variants.indices.contains(large) && firsts.sizeIs == variants.size
    case Form.TagWord(places)      => places.map(_.size) == variants.map(_.size)
    case Form.TagByte | Form.Cell  => variants.nonEmpty

  private def items[A](v: Value)(f: Decoder[A]): Option[List[A]] = listField(Map("items" -> v), "items")(f)
  private def numbers(ns: List[Int]): Value = Value.Arr(ns.map(Value.Num(_)))
  private def number(v: Value): Option[Int] = v match
    case Value.Num(n) if n.isValidInt => Some(n.toInt)
    case _                            => None
  private def text(v: Value): Option[String] = v match
    case Value.Str(s) => Some(s)
    case _            => None
  private def ints(fs: Fields, k: String): Option[List[Int]] = listField(fs, k)(number)

  private def encodeForm(f: Form): Value = f match
    case Form.Numbers(firsts)      => tagged("numbers", "firsts" -> numbers(firsts))
    case Form.Among(large, firsts) => tagged("among", "large" -> Value.Num(large), "firsts" -> numbers(firsts))
    case Form.TagWord(places)      => tagged("tagWord", "places" -> Value.Arr(places.map(numbers)))
    case Form.TagByte              => tagged("tagByte")
    case Form.Cell                 => tagged("cell")

  private def decodeForm(v: Value): Option[Form] =
    asObj(v).flatMap(fs =>
      str(fs, "kind").flatMap {
        case "numbers" => ints(fs, "firsts").map(Form.Numbers(_))
        case "among"   => for l <- int(fs, "large"); firsts <- ints(fs, "firsts") yield Form.Among(l, firsts)
        case "tagWord" =>
          listField(fs, "places")(p => ints(Map("at" -> p), "at")).map(Form.TagWord(_))
        case "tagByte" => Some(Form.TagByte)
        case "cell"    => Some(Form.Cell)
        case _         => None
      }
    )
