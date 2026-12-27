package fixed.backend

import scala.collection.mutable

import fixed.core.{SymbolId, Type, TypeF, render}
import fixed.util.Span

/** Which data types are immediates (`spec/compilation_model.md` Rule CM3.5, provisional): a type
  * whose fields hold no reference and whose tag (one byte when it has more than one variant) plus
  * the fields of its largest variant, each at its rest width (Rule CM3.6), fit 8 bytes. A field
  * whose declared type mentions a type parameter takes its width from the type argument: in code
  * that knows the arguments (a clone, a monomorphic function), the instance (`Tuple of (u32, u32)`,
  * `Maybe of u8`) is classified at them. Where an argument mentions a type parameter of the code
  * (`Maybe of A` in a baseline version), the instance is [[openData]] if some arguments could make
  * it an immediate: its layout is then the one its arguments' witnesses give it at run time
  * ([[Accessors]], Rule CM3.7), by the same rule, so clones and baseline versions agree (Rule CM3.4).
  * An instance is keyed by its arguments with every tuple spelled as `Tuple of (..)`, so that
  * `(u8, u8)` and `Tuple of (u8, u8)` agree. A data type that its own fields' declared types reach
  * ([[recursive]]) is a cell at any arguments; a type that is not, nested in itself (`Maybe of Maybe
  * of u8`), is classified at each level, as its witnesses would be.
  */
private[backend] trait Immediates:
  this: Lower =>

  /** Each data type, or instance at known arguments, classified so far: its layout if it is an
    * immediate, and why.
    */
  private val classified = mutable.LinkedHashMap.empty[(SymbolId, List[Type]), (Option[CType.Imm], String)]

  /** The types and instances being classified, outermost first: a cell to those they reach, which
    * makes every recursive type one; and the shallowest of them that a classification under way met
    * again. A result that met one above itself depends on where it was reached from, and is not kept.
    */
  private val classifying = mutable.ArrayBuffer.empty[(SymbolId, List[Type])]
  private val met = mutable.ArrayBuffer.empty[Int]

  /** The data types and instances classified, by name, each with its layout (`imm1` to `imm8`,
    * `cell`, or `witness` for a type whose arguments' witnesses decide it, [[openData]]) and why; and each built-in
    * array type lowered, a `cell` with its fields' offsets ([[Arrays]]).
    */
  def immediates: List[(String, String, String)] =
    (classified.toList.map { case ((d, args), (imm, why)) =>
      val open = args.isEmpty && parameterised(d) &&
        least(d, symbols.typeParamsOf(d).toList.map(Type.TypeRef(_, Nil))).exists(_ <= 8)
      val layout = imm.fold(if open then "witness" else "cell")(i => s"imm${i.width}")
      (if args.isEmpty then symbols(d).name else symbols.render(Type.TypeRef(d, args)), layout, why)
    } ++ arrayLayouts.map((t, why) => (t, "cell", why))).sortBy(_._1)

  /** The immediate layout of `t`, if `t` is a data type (a tuple too, not an unfold layer) that is an immediate. */
  protected def immediate(t: Type): Option[CType.Imm] =
    t match
      case _: Type.Layer => None
      case _             =>
        dataOf(t).flatMap { (d, args) =>
          val at = if parameterised(d) && known(t) then args.map(tuplesNamed) else Nil
          classify(d, at)._1
        }

  /** The field each variable a `match`'s decision tree loads holds: its name in the source, and the cell's variable. */
  private[backend] val fieldOf = mutable.HashMap.empty[String, (String, Atom)]

  /** A variable of `fns` as a diagnostic names it: the constructor that binds it (`Pair.P`), else, for a field a `match`
    * loaded, the field of its cell (`the field `l` of `b``) with its type, else a value of its typer type; none for a
    * variable lowering did not type.
    */
  def described(fns: List[Fn]): String => Option[String] =
    val built = fns.flatMap(f => Core.lets(f.body).collect { case (x, Rhs.Con(tag, _)) => x.name -> tag }).toMap
    def cell(a: Atom): String =
      a match
        case Atom.Var(n, _) =>
          val base = n.takeWhile(_ != '.')
          fieldOf.get(n) match
            case Some((f, of))            => s"the field `$f` of ${cell(of)}"
            case None if Cases.made(base) => "a cell"
            case None                     => s"`$base`"
        case _ => "a cell"
    v =>
      types.get(v).orElse(fipTypes.get(v)).map { t =>
        val product = (t, productFields(t)) match
          case (Type.CapRef(c, _, _), Some((ctor, _))) if built.contains(v) =>
            Some(s"the constructor `${symbols(c).name}.$ctor`")
          case _ => None
        val ctor = built.get(v).zip(dataOf(t)).flatMap { case (tag, (d, _)) =>
          symbols.variantsOf(d).toList.lift(tag).map(c => s"the constructor `${symbols(d).name}.${c.name}`")
        }.orElse(product)
        val field = fieldOf.get(v).map((f, of) => s"the field `$f` of ${cell(of)}, ")
        ctor.getOrElse(field.getOrElse("") + s"a value of type `${symbols.render(t)}`")
      }

  /** A variable as a message about the value it holds names it: "a value of type `T`"; none where lowering did not
    * type it.
    */
  def valued(v: String): Option[String] =
    types.get(v).orElse(fipTypes.get(v)).map(t => s"a value of type `${symbols.render(t)}`")

  /** The counted fields, by payload slot and name, of the cell in Core variable `v`: of its variant `tag`, or of its
    * one variant where `tag` is empty; of a product capability's auto-flat struct, its fields; of the closure that
    * its code receives in `v`, the captures it holds; none for a value that is not a cell with fields (a scalar, an
    * immediate, a string). What the end of a cell a `match` takes apart must have moved (Rule MM18.1(2)). Left, why
    * they are not known: no type recorded for `v`, no variant for a cell of several, or a type with no known layout.
    */
  def countedFields(v: String, tag: Option[Int]): Either[String, List[(Int, String)]] =
    types.get(v).orElse(fipTypes.get(v)) match
      case None    => closureFields(v).toRight("no type recorded")
      case Some(t) => cellFields(t, tag)

  private def cellFields(t: Type, tag: Option[Int]): Either[String, List[(Int, String)]] =
    def counted(types: List[Type], names: List[String]) =
      val cts = types.map(ctype(_, Span.NoSpan))
      Layout.slots(cts).zip(cts).zip(names).flatMap { case ((slot, c), name) =>
        c.words.zipWithIndex.collect { case (w, i) if w.counted => (slot + i) -> name }
      }
    if immediate(t).isDefined || flatOf(t).isDefined || isByteBuffer(t) || !ctype(t, Span.NoSpan).counted then
      Right(Nil)
    else
      (dataOf(t), productFields(t)) match
        case (Some((data, args)), _) =>
          val variants = symbols.variantsOf(data).toList
          tag.fold(Option.when(variants.sizeIs == 1)(variants.head))(variants.lift).toRight("no variant known").map {
            variant => counted(fieldTypes(data, args, variant.id), symbols.fieldsOf(variant.id).map(_.name).toList)
          }
        case (_, Some((_, fields))) =>
          val types = fields.map((_, f) => represent(f))
          types.find(unlaid).map(f => s"no cell layout known for a field of type `${symbols.render(f)}`")
            .toLeft(counted(types, fields.map(_._1)))
        case _ => Left(s"no cell layout known for a value of type `${symbols.render(t)}`")

  /** A type a capability bound gives that no data type or auto-flat struct represents: its layout is not known here. */
  private def unlaid(t: Type): Boolean =
    t match
      case _: Type.IsBound => true
      case c: Type.CapRef  => productFields(c).isEmpty
      case _               => false

  /** The counted captures, by slot and name, of the closure whose code receives it in `v`; none if `v` is not that. */
  private def closureFields(v: String): Option[List[(Int, String)]] =
    fns.values.find(f => f.name.startsWith("lambda.") && f.params.headOption.exists(_.name == v)).map { f =>
      Core.lets(f.body).collect {
        case (x, Rhs.Field(Atom.Var(`v`, _), slot)) if x.ctype.counted => slot -> x.name.takeWhile(_ != '.')
      }
    }

  /** `t` as a data type with its arguments if its values are cells: not an immediate, nor an open instance. */
  protected def cellData(t: Type): Option[(SymbolId, List[Type])] =
    dataOf(t).filter(_ => immediate(t).isEmpty && openData(t).isEmpty && flatOf(t).isEmpty)

  private val flats = mutable.HashMap.empty[(SymbolId, List[Type]), Option[CType.Flat]]

  /** `t` as the words of its fields, where the build has flat values (`Mode.flat`) and `t` is a known data type with one
    * variant that does not contain itself, is no immediate and has at most [[Size.most]] words (Rule CM3.9).
    */
  protected def flatOf(t: Type): Option[CType.Flat] =
    t match
      case _: Type.Layer           => None
      case _ if !flat || !known(t) => None
      case _                       =>
        dataOf(t).flatMap { (d, args) =>
          flats.getOrElseUpdate(
            (d, args.map(tuplesNamed)),
            symbols.variantsOf(d).toList match
              case List(v) if !recursive(d) && immediate(t).isEmpty =>
                val fields = fieldTypes(d, args, v.id)
                if fields.exists(unlaid) then None
                else Some(new CType.Flat(fields.map(ctype(_, Span.NoSpan)))).filter(_.words.sizeIs <= Size.most)
              case _ => None
          )
        }

  /** Each function that handles a value whose words its type parameters decide ([[flatOf]] at some of them), with its type:
    * the code takes it for a cell, and other code need not (`docs/plans/flat-values.md`, 2c).
    */
  private[backend] val unsized = mutable.LinkedHashSet.empty[(String, Type)]

  /** Notes in [[unsized]] that `t` is laid out in the function being lowered. */
  protected def sized(t: Type): Unit =
    if flat && !known(t) && immediate(t).isEmpty &&
      dataOf(t).exists((d, _) => symbols.variantsOf(d).size == 1 && !recursive(d))
    then
      unsized += owner.value -> t

  /** The type of each word of a value of type `t`: `t`, or its fields' where it is flat. */
  private[backend] def wordTypes(t: Type): List[Type] =
    dataOf(t).filter(_ => flatOf(t).isDefined).fold(List(t))((d, args) =>
      fieldTypes(d, args, symbols.variantsOf(d).next().id).flatMap(wordTypes)
    )

  /** `t` as a parameterised data type with its arguments, every tuple spelled as `Tuple`, if an
    * argument mentions a type parameter and some arguments there would make `t` an immediate: its
    * layout is then decided at run time by the witnesses of its fields' types ([[Accessors]]).
    */
  protected def openData(t: Type): Option[(SymbolId, List[Type])] =
    t match
      case _: Type.Layer => None
      case _ if known(t) => None
      case _             =>
        dataOf(t).map((d, args) => (d, args.map(tuplesNamed))).filter((d, args) =>
          parameterised(d) && least(d, args).exists(_ <= 8)
        )

  /** The least size in bytes of `d` at `args` over every layout their type parameters can have, each
    * of which takes at least 1 byte; none where a field is always a reference or `d` is [[recursive]].
    */
  private def least(d: SymbolId, args: List[Type]): Option[Int] =
    val variants = symbols.variantsOf(d).toList
    if variants.isEmpty || variants.sizeIs > 256 || recursive(d) then None
    else
      val sums = variants.map(v => all(fieldTypes(d, args, v.id).map(leastWidth)).map(_.sum))
      all(sums).map(s => (if variants.sizeIs > 1 then 1 else 0) + s.max)

  /** The least rest width of a value of type `t`: 1 for a type parameter, else its width, if it can be an immediate. */
  private def leastWidth(t: Type): Option[Int] =
    if isTypeParam(t) then Some(1)
    else
      Scalars.scalar(
        t
      ).orElse(immediate(t)).flatMap(Layout.width).orElse(openData(t).flatMap(least.tupled).map(rounded))

  private def all[A](xs: List[Option[A]]): Option[List[A]] = Option.when(xs.forall(_.isDefined))(xs.flatten)

  /** The width of an immediate of `size` bytes: 1, 2, 4 or 8. */
  private def rounded(size: Int): Int = List(1, 2, 4, 8).find(_ >= size).getOrElse(8)

  /** Whether data type `d` is reached by the declared types of its own fields, through other data types too. */
  private def recursive(d: SymbolId): Boolean =
    def named(e: SymbolId): Set[SymbolId] =
      symbols.variantsOf(e).flatMap(v => symbols.fieldsOf(v.id)).flatMap(f => referenced(f.info, e)).toSet
    recursion.getOrElseUpdate(d, Core.fix(named(d))(seen => seen ++ seen.flatMap(named)).contains(d))
  private val recursion = mutable.Map.empty[SymbolId, Boolean]

  /** The type symbols `t` names, `Self` as `self`, a tuple as the prelude's `Tuple`. */
  private def referenced(t: Type, self: SymbolId): List[SymbolId] =
    val here = t match
      case Type.TypeRef(s, _) => List(s)
      case Type.SelfType(_)   => List(self)
      case Type.TupleType(_)  => dataOf(t).map(_._1).toList
      case _                  => Nil
    here ++ t.children.flatMap(referenced(_, self))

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

  /** Whether [[recursive]] data type `e` is being classified (at any arguments, so that classifying
    * stops), noted in [[met]]. A type that is not recursive reaches only types that do not reach it.
    */
  private def again(e: SymbolId): Boolean =
    val i = if recursive(e) then classifying.indexWhere(_._1 == e) else -1
    if i >= 0 then met(met.size - 1) = met.last.min(i)
    i >= 0

  /** `d`'s layout at `args`, known; with none, at its own parameters, whose fields' widths are unknown. */
  private def layout(d: SymbolId, args: List[Type]): (Option[CType.Imm], String) =
    val variants = symbols.variantsOf(d).toList
    val own = symbols.typeParamsOf(d).toSet
    def mentions(t: Type, p: SymbolId => Boolean): Boolean =
      t.any { case TypeF.TypeRefF(s, _) if p(s) => true; case TypeF.SelfTypeF(_) => p(d) }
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
