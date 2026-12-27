package fixed.backend

import fixed.backend.Atom.{UnitC, Var}
import fixed.backend.Expr.{Let, Ret}

/** Data types with several variants as words (`spec/compilation_model.md` Rule CM3.9): how a value says which variant it
  * is, and where that variant's fields are in its words. A small variant is a number in the spare patterns of the large
  * one, in a byte of a word, or a mark in the place of a reference; or a word of its own has the tag. The code is Core on
  * the words, which [[FlatValues]] has as variables; only the marks are the emitter's ([[Variants.mark]]).
  */
final private[backend] class Variants(fresh: (String, CType) => Var):
  import Variants.*

  private def let(base: String, t: CType, rhs: Rhs)(k: Atom => Expr): Expr =
    val x = fresh(base, t)
    Let(x, rhs, k(x))

  /** `w` as a word of type `t`: the same bits. */
  private def fitted(w: Atom, t: CType)(k: Atom => Expr): Expr =
    if w.tpe == t then k(w)
    else if t.immediate && w.tpe.immediate then let("bits", t, Rhs.Move(w))(k)
    else if t.immediate then let("bits", t, Rhs.Con(0, List(w)))(k)
    else let("part", t, Rhs.Field(w, 0))(k)

  /** What `e` gives, for `k`. */
  private def followed(e: Expr)(k: Atom => Expr): Expr =
    e match
      case Let(x, rhs, b) => Let(x, rhs, followed(b)(k))
      case Ret(a)         => k(a)
      case _              => e

  private def each[A](xs: List[A])(f: A => (Atom => Expr) => Expr)(k: List[Atom] => Expr): Expr =
    xs match
      case Nil       => k(Nil)
      case x :: rest => f(x)(a => each(rest)(f)(as => k(a :: as)))

  /** Number `n`, below 256, in the word of type `t`, at `byte` of it. */
  private def number(n: Atom, t: CType, byte: Int)(k: Atom => Expr): Expr =
    if t.counted then let("mark", CType.Boxed, Rhs.Call(mark, List(n), runtime = true))(k)
    else
      n match
        case Atom.IntC(v, _) => k(Atom.IntC(v << (8 * byte), t))
        case _               => let("bits", t, Rhs.Con(0, List.fill(byte)(UnitC) :+ n))(k)

  /** What a word of type `t` holds where no field uses it. */
  private def unused(t: CType)(k: Atom => Expr): Expr =
    t match
      case CType.Float(_) => k(Atom.FloatC(0, t))
      case CType.Bool     => k(Atom.BoolC(false))
      case CType.Unit     => k(UnitC)
      case _              => number(Atom.IntC(0, byteT), t, 0)(k)

  /** The words of variant `tag` of a `t`, whose fields have the words `fields`. */
  def built(t: CType.Flat, tag: Int, fields: List[List[Atom]])(k: List[Atom] => Expr): Expr =
    t.form match
      case Form.Among(`tag`, _) if packed(t) => let("bits", t.laid.head, Rhs.Con(0, fields.flatten))(w => k(List(w)))
      case Form.Among(`tag`, _)              => each(fields.flatten.zip(t.laid))(fitted(_, _))(k)
      case Form.TagWord(places)              =>
        val at = fields.zip(places(tag)).flatMap((ws, from) => ws.zipWithIndex.map((w, i) => from + i -> w)).toMap
        each(t.laid.tail.zipWithIndex)((c, i) => at.get(i + 1).fold(unused(c))(fitted(_, c)))(ws =>
          k(Atom.IntC(tag, t.laid.head) :: ws)
        )
      case form =>
        val from = t.spare.first + firsts(form)(tag)
        val on = (n: Atom) =>
          each(t.laid.zipWithIndex)((c, i) =>
            if i == t.spare.at / 8 then number(n, c, t.spare.at % 8) else unused(c)
          )(k)
        fields.flatten.filter(_.tpe != CType.Unit) match
          case List(v) =>
            byteOf(v)(b => let("number", byteT, Rhs.Prim(PrimOp.Add, List(b, Atom.IntC(from, byteT))))(on))
          case _ => on(Atom.IntC(from, byteT))

  /** `v`, a value of one byte, as a number. */
  private def byteOf(v: Atom)(k: Atom => Expr): Expr =
    fitted(v, CType.Imm(1, tagged = false))(b => let("byte", byteT, Rhs.Field(b, 0))(k))

  /** The words of field `i` of variant `tag` of the `t` with the words `ws`. */
  def field(of: CType, ws: List[Atom], tag: Int, i: Int)(k: List[Atom] => Expr): Expr =
    val t = of match
      case t: CType.Flat => t
      case _             => sys.error(s"internal: no variants of $of")
    val types = t.variants(tag)
    val words = types(i).words
    val taken = (at: Int) => each(ws.slice(at, at + words.size).zip(words))(fitted(_, _))(k)
    t.form match
      case Form.Among(`tag`, _) if packed(t) =>
        let("part", words.head, Rhs.Field(ws.head, Layout.offsets(types, tagged = false)(i)))(w => k(List(w)))
      case Form.Among(`tag`, _)          => taken(Layout.slots(types)(i))
      case Form.TagWord(places)          => taken(places(tag)(i))
      case _ if words.head == CType.Unit => k(List(UnitC))
      case form                          =>
        val from = Atom.IntC(t.spare.first + firsts(form)(tag), byteT)
        numbered(t, ws)(n =>
          let("small", byteT, Rhs.Prim(PrimOp.Sub, List(n, from)))(b =>
            let("bits", CType.Imm(1, tagged = false), Rhs.Con(0, List(b)))(b => fitted(b, words.head)(w => k(List(w))))
          )
        )

  /** The byte of the `t` with the words `ws` that has a small variant's number: of a mark, or of no use if a reference
    * is there ([[isMark]]).
    */
  private def numbered(t: CType.Flat, ws: List[Atom])(k: Atom => Expr): Expr =
    val w = ws(t.spare.at / 8)
    let(
      "number",
      byteT,
      if w.tpe.counted then Rhs.Call(markNumber, List(w), runtime = true) else Rhs.Field(w, 8 * (t.spare.at % 8))
    )(k)

  /** The variant of the `t` with the words `ws`, as an immediate with that tag. */
  def tag(t: CType.Flat, ws: List[Atom])(k: Atom => Expr): Expr =
    def constant(v: Int): Expr = Ret(Atom.IntC(v, tagT))
    val large = t.form match
      case Form.Among(v, _) => v
      case _                => -1
    val first = t.spare.first
    def when(cond: Rhs, yes: Expr, no: Expr)(k: Atom => Expr): Expr =
      let("is", CType.Bool, cond)(c => let("variant", tagT, Rhs.If(c, yes, no))(k))
    def below(n: Atom, m: Int): Rhs = Rhs.Prim(PrimOp.Lt, List(n, Atom.IntC(m, byteT)))

    /** Which of the small variants `vs`, each with its first number, has `n`: the numbers of one end where the next begin. */
    def among(n: Atom, vs: List[(Int, Int)]): Expr =
      vs match
        case (v, _) :: (next @ (_, from) :: _) => when(below(n, first + from), constant(v), among(n, next))(Ret(_))
        case last                              => constant(last.head._1)

    /** The variant of number `n` where each small one has one value: the numbers follow the variants but for the large one. */
    def counted(n: Atom): Expr =
      def shifted(by: Int): Expr =
        let("at", byteT, Rhs.Prim(PrimOp.Sub, List(n, Atom.IntC(by, byteT))))(v =>
          let("bits", CType.Imm(1, tagged = false), Rhs.Con(0, List(v)))(b => let("variant", tagT, Rhs.Move(b))(Ret(_)))
        )
      if large <= 0 then shifted(if large == 0 then first - 1 else first)
      else when(below(n, first + large), shifted(first), shifted(first - 1))(Ret(_))
    t.form match
      case Form.TagWord(_)         => k(ws.head)
      case _ if t.variants.isEmpty => k(Atom.IntC(0, tagT))

      /** The small variants have no value: no number is below 256. */
      case _ if first >= 256 => k(Atom.IntC(large, tagT))
      case form              =>
        val small = t.variants.indices.toList.zip(firsts(form)).filter(_._1 != large)
        val single = small.sizeIs > 2 && small.forall((v, _) => t.variants(v).forall(_ == CType.Unit))
        numbered(t, ws) { n =>
          val which = if single then counted(n) else among(n, small)
          val word = ws(t.spare.at / 8)
          val from = Atom.IntC(first, byteT)
          if large < 0 then followed(which)(k)
          else
            when(
              if word.tpe.counted then Rhs.Call(isMark, List(word, from), runtime = true)
              else Rhs.Prim(PrimOp.Ge, List(n, from)),
              which,
              constant(large)
            )(k)
        }

private[backend] object Variants:

  /** The static cell that marks number `n` in the place of a reference; the number of a mark; whether a reference is a
    * mark from number `n` on. The runtime has the 256 cells (`fx_marks`), and the emitter writes these in place.
    */
  val mark = "fx_mark"
  val markNumber = "fx_mark_number"
  val isMark = "fx_is_mark"
  val operations: Set[String] = Set(mark, markNumber, isMark)

  private val byteT = CType.Int(8, signed = false)
  private val tagT = CType.Imm(1, tagged = true)

  private def firsts(form: Form): List[Int] =
    form match
      case Form.Numbers(firsts)  => firsts
      case Form.Among(_, firsts) => firsts
      case _                     => Nil

  /** Whether the values of `t` are immediates. */
  private def packed(t: CType.Flat): Boolean = t.laid.sizeIs == 1 && t.laid.head.immediate
