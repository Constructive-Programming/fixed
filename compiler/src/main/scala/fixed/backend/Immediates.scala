package fixed.backend

import scala.collection.mutable

import fixed.core.{SymbolId, Type, render}

/** Which data types are immediates (`spec/compilation_model.md` Rule CM3.5, provisional): a type
  * whose fields hold no reference and whose tag (one byte when it has more than one variant) plus
  * the fields of its largest variant, each at its rest width (Rule CM3.6), fit 8 bytes. A field
  * whose declared type mentions a type parameter takes its width from the type argument: in code
  * that knows the arguments (a clone, a monomorphic function), and only with [[paramImmediates]],
  * the instance (`Tuple of (u32, u32)`, `Maybe of u8`) is classified at them; elsewhere it is a cell.
  * A baseline version holding `Maybe of A` would need `A`'s width, which the witnesses `imm` and
  * `ref` do not carry (the witnesses `imm1` to `imm8` and the accessors of Rule CM3.7 are not
  * built), so it treats every instance as a cell: [[Specialise]] keeps [[paramImmediates]] on only
  * for a program whose code reached from `main` has no baseline version, where every instance's
  * layout is the one its arguments give it (Rule CM3.4). An instance is keyed by its arguments with
  * every tuple spelled as `Tuple of (..)`, so that `(u8, u8)` and `Tuple of (u8, u8)` agree. An
  * instance that holds an instance of its own data type, however deep (`Maybe of Maybe of u8`), is a
  * cell, as a recursive type is: conservative, and the same wherever the instance is classified from.
  */
private[backend] trait Immediates:
  this: Lower =>

  /** Each data type, or instance at known arguments, classified so far: its layout if it is an
    * immediate, and why.
    */
  private val classified = mutable.LinkedHashMap.empty[(SymbolId, List[Type]), (Option[CType.Imm], String)]

  /** Whether an instance was made an immediate at its arguments, which only [[paramImmediates]] allows. */
  def widened: Boolean = classified.exists { case ((_, args), (imm, _)) => args.nonEmpty && imm.isDefined }

  /** The types and instances being classified, outermost first: a cell to those they reach, which
    * makes every recursive type one; and the shallowest of them that a classification under way met
    * again. A result that met one above itself depends on where it was reached from, and is not kept.
    */
  private val classifying = mutable.ArrayBuffer.empty[(SymbolId, List[Type])]
  private val met = mutable.ArrayBuffer.empty[Int]

  /** The data types and instances classified, by name, each with its layout if it is an immediate and why. */
  def immediates: List[(String, Option[CType.Imm], String)] =
    classified.toList.map { case ((d, args), (imm, why)) =>
      (if args.isEmpty then symbols(d).name else symbols.render(Type.TypeRef(d, args)), imm, why)
    }.sortBy(_._1)

  /** The immediate layout of `t`, if `t` is a data type (a tuple too, not an unfold layer) that is an immediate. */
  protected def immediate(t: Type): Option[CType.Imm] =
    t match
      case _: Type.Layer => None
      case _             =>
        dataOf(t).flatMap { (d, args) =>
          val at = if paramImmediates && parameterised(d) && known(t) then args.map(tuplesNamed) else Nil
          classify(d, at)._1
        }

  /** `t` as a data type with its arguments if its values are cells: not an immediate. */
  protected def cellData(t: Type): Option[(SymbolId, List[Type])] = dataOf(t).filter(_ => immediate(t).isEmpty)

  /** Whether a field of `d` has a declared type that mentions a type parameter. */
  private def parameterised(d: SymbolId): Boolean =
    symbols.variantsOf(d).exists(v => symbols.fieldsOf(v.id).exists(f => typeParamsIn(f.info).nonEmpty))

  /** `t` with every tuple type spelled as the prelude's `Tuple`. */
  private def tuplesNamed(t: Type): Type =
    t match
      case Type.TupleType(ts) => dataOf(t).fold(t)((d, _) => Type.TypeRef(d, ts.map(tuplesNamed)))
      case _                  => t.mapChildren(tuplesNamed)

  private def classify(d: SymbolId, args: List[Type]): (Option[CType.Imm], String) =
    classified.getOrElse(
      (d, args), {
        val depth = classifying.size
        classifying += d -> args
        met += Int.MaxValue
        val c = layout(d, args)
        classifying.remove(depth)
        val shallowest = met.remove(depth)
        if shallowest >= depth then classified((d, args)) = c
        else if depth > 0 then met(depth - 1) = met(depth - 1).min(shallowest)
        c
      }
    )

  /** Whether data type `e` is being classified (at any arguments, so that classifying stops), noted in [[met]]. */
  private def again(e: SymbolId): Boolean =
    val i = classifying.indexWhere(_._1 == e)
    if i >= 0 then met(met.size - 1) = met.last.min(i)
    i >= 0

  /** `d`'s layout at `args`, known; with none, at its own parameters, whose fields' widths are unknown. */
  private def layout(d: SymbolId, args: List[Type]): (Option[CType.Imm], String) =
    val variants = symbols.variantsOf(d).toList
    val own = symbols.typeParamsOf(d).toSet
    def mentions(t: Type, p: SymbolId => Boolean): Boolean =
      t match
        case Type.TypeRef(s, _) if p(s) => true
        case Type.SelfType(_)           => p(d)
        case _                          => t.children.exists(mentions(_, p))
    val fields = variants.map(v => symbols.fieldsOf(v.id).toList.zip(fieldTypes(d, args, v.id)))

    /** A field's rest width in bytes, or why it has none. */
    def width(name: String, declared: Type, t: Type): Either[String, Int] =
      if mentions(declared, _ == d) || dataOf(t).exists((e, _) => again(e)) then Left("recursive")
      else if args.isEmpty && mentions(declared, own) then Left(s"field `$name` takes its layout from a type argument")
      else Scalars.scalar(t).orElse(immediate(t)).flatMap(Layout.width).toRight(s"field `$name` holds a reference")
    if variants.isEmpty then (None, "no variants")
    else if variants.size > 256 then (None, "more than 256 variants: the tag is one byte")
    else
      val tag = if variants.size > 1 then 1 else 0
      val widths = fields.map(_.map((f, t) => width(f.name, f.info, t)))
      val whys = widths.flatten.collect { case Left(why) => why }
      whys.find(_ == "recursive").orElse(whys.headOption) match
        case Some(why) => (None, why)
        case None      =>
          val size = tag + widths.map(_.map(_.getOrElse(0)).sum).max
          def bytes(n: Int) = if n == 1 then "1 byte" else s"$n bytes"
          if size > 8 then (None, s"${bytes(size)}, more than 8")
          else
            val w = List(1, 2, 4, 8).find(_ >= size).getOrElse(8)
            (Some(CType.Imm(w, tag == 1)), s"${bytes(size)}: tag $tag, fields ${size - tag}")
