package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.EmitLLVM.Label

/** The IR for values of unknown type, which a witness describes ([[CType.Slot]], `spec/compilation_model.md` Rules
  * CM3.7, CM4.1). Where values are `flat` (Rule CM3.9) such a value may be several words: its slot is then the address of
  * them, in the frame of the code that made it, and a cell, a result and the next turn of a loop get a copy
  * (`runtime/fixed_rt_shared.h`).
  */
private[backend] trait EmitSlots extends EmitWords:
  this: EmitLLVM =>

  /** Number `field` of the size of the values of witness `w`, an `i64`. */
  private def number(w: Atom, field: Int): String =
    val n = s"%sz.${ids.next()}"
    line(s"  $n.p = getelementptr inbounds %fx.witness, ptr ${operand(w)}, i32 0, i32 5, i32 $field")
    line(s"  $n = load i64, ptr $n.p")
    n

  /** The slots that values of witnesses `ws` take beside the first of each, an `i64` operand; none if there are none. */
  protected def beyond(ws: List[Atom]): Option[String] =
    ws.map { w =>
      val words = number(w, EmitSlots.count)
      line(s"  $words.b = add i64 $words, -1")
      s"$words.b"
    }.reduceOption(plus)

  private def plus(a: String, b: String): String =
    val n = s"%at.${ids.next()}"
    line(s"  $n = add i64 $a, $b")
    n

  /** Whether `t` is a value whose number of words a witness gives. */
  private def open(t: CType): Option[Atom] =
    t match
      case CType.Slot(w) if flat => Some(Var(w, CType.Witness))
      case _                     => None

  /** Define `%name` as the address of payload slot `slot` of `cell`, after the fields of unknown size `past`. */
  protected def slotAt(name: String, cell: Atom, slot: Int, past: List[Atom]): Unit =
    val base = s"getelementptr inbounds i8, ptr ${operand(cell)}, i64 ${header(cell) + 8 * slot}"
    beyond(past) match
      case None       => line(s"  %$name = $base")
      case Some(more) =>
        line(s"  %$name.k = $base")
        line(s"  %$name = getelementptr inbounds i64, ptr %$name.k, i64 $more")

  /** The bytes of a payload with `fields`, one slot for each word, as an `i64` operand. */
  protected def payload(fields: List[Atom]): String =
    beyond(fields.flatMap(a => open(a.tpe))).fold((8 * fields.size).toString) { more =>
      val n = s"%pay.${ids.next()}"
      line(s"  $n.w = add i64 $more, ${fields.size}")
      line(s"  $n = shl i64 $n.w, 3")
      n
    }

  /** The reference map of a cell with fields of `types`, one slot for each word, as an `i32` operand: the static bits of
    * its references, or'ed at run time with the references that the witness of each slot field says its value has, shifted
    * to that field's first bit (Rules CM3.4, PR3.1). The bits after a value of unknown size move by its words.
    */
  protected def refs(types: List[CType]): String =
    val start = types.indexWhere(open(_).nonEmpty)
    val (still, moving) = if start < 0 then (types, Nil) else types.splitAt(start)
    val first = still.zipWithIndex.foldLeft(Layout.refs(still).toString) {
      case (map, (CType.Slot(w), slot)) =>
        val kind = s"%kind.${ids.next()}"
        line(s"  $kind = load i64, ptr ${operand(Var(w, CType.Witness))}")
        merged(map, kind, slot.toString)
      case (map, _) => map
    }
    moving.zipWithIndex.foldLeft((first, still.size.toString)) { case ((map, at), (t, i)) =>
      val next = if moving.drop(i + 1).exists(_.counted) then after(t, at) else at
      open(t) match
        case Some(w)           => (merged(map, number(w, EmitSlots.map), at), next)
        case None if t.counted => (merged(map, "1", at), next)
        case None              => (map, next)
    }._1

  /** The slot after a field of type `t` at slot `at`. */
  private def after(t: CType, at: String): String = plus(at, open(t).fold("1")(number(_, EmitSlots.count)))

  /** `map` with `bits` from bit `at` on. */
  private def merged(map: String, bits: String, at: String): String =
    val n = s"%refs.${ids.next()}"
    line(s"  $n.s = shl i64 $bits, $at")
    line(s"  $n.b = trunc i64 $n.s to i32")
    line(s"  $n = or i32 $map, $n.b")
    n

  /** The end `f` of `cell`, whose fields `moved` names ([[Rc.places]]) the code took over. */
  protected def takenApart(x: Var, f: String, cell: Atom, moved: List[Atom]): Unit =
    val (still, placed) = Rc.places(moved)
    val mask = placed.foldLeft(still.toString) { case (map, (slot, ws)) =>
      merged(map, "1", beyond(ws).fold(slot.toString)(plus(slot.toString, _)))
    }
    val ret = if x.ctype == CType.Unit then "void" else "ptr"
    declared(f) = s"declare $ret @$f(ptr, i32)"
    val taken = s"call $ret @$f(ptr ${operand(cell)}, i32 $mask)"
    if ret == "void" then
      line(s"  $taken")
      aliases(x.name) = "0"
    else line(s"  %${x.name} = $taken")

  /** Store `v` at address `at`: one word, or all of a value of unknown size. */
  protected def storeAt(at: String, v: Atom): Unit =
    val bits = slotted(operand(v), v.tpe, ids.next().toString)
    open(v.tpe) match
      case None    => line(s"  store $bits, ptr $at")
      case Some(w) => line(s"  call void @fx_slot_store(ptr $at, $bits, ptr ${operand(w)})")

  /** Load `x` from the slot at `%x.p` (Rule CM3.3): a pointer as `ptr`, which reads the slot's low
    * bytes, the address itself on a little-endian target, so the truncation costs no instruction (as
    * `load i64` and `inttoptr` it cost `generic_sum` 8% of its instructions); any other type as its
    * 64 bits, narrowed; a value of unknown size copied.
    */
  protected def load(x: Var): Unit =
    val from = s"%${x.name}.p"
    if pointer(x.ctype) then line(s"  %${x.name} = load ptr, ptr $from")
    else
      open(x.ctype) match
        case Some(w) =>
          line(s"  %${x.name}.s = call i64 @fx_slot_load(ptr $from, ptr ${operand(w)}, ptr ${reserved(Size.most)})")
        case None => line(s"  %${x.name}.s = load i64, ptr $from")
      narrow(x, s"%${x.name}.s")

  /** `x = f(as)`, a read or a write of an array's element in a slot ([[Arrays.inSlot]]): one read is copied, as [[load]]
    * copies a cell's field.
    */
  protected def slotInArray(x: Var, f: String, as: List[Atom]): Unit =
    def typed(a: Atom) =
      if pointer(a.tpe) then s"ptr ${operand(a)}" else slotted(operand(a), a.tpe, ids.next().toString)
    val args = as.map(typed).mkString(", ")
    if x.ctype == CType.Unit then
      line(s"  call void @$f($args)")
      aliases(x.name) = "0"
    else
      line(s"  %${x.name}.s = call i64 @$f($args, ptr ${if flat then reserved(Size.most) else "null"})")
      narrow(x, s"%${x.name}.s")

  /** The storage for a result of type `t` from code that may not know the type: none is needed for one word. */
  protected def placeFor(t: CType): String =
    t match
      case CType.Words(ts)       => address(reserved(ts.size))
      case t if open(t).nonEmpty => onward.value.getOrElse(address(reserved(Size.most)))
      case _                     => "0"

  /** The storage of this function's own result, for a call whose result that is ([[handed]]). */
  protected val onward: scala.util.DynamicVariable[Option[String]] = scala.util.DynamicVariable(None)

  /** Whether `x`, what the call `r` gives, is a value of unknown size of which `body` does nothing but return it. The
    * witness may then be one that only the callee has: an adapter ([[Exports.floor]]) and the caller of another package's
    * function do not know it.
    */
  protected def handed(x: Var, r: Rhs, body: Expr): Boolean =
    def returned(e: Expr): Boolean =
      e match
        case Expr.Dup(y, b)  => y != x && returned(b)
        case Expr.Drop(y, b) => y != x && returned(b)
        case _               => e == Expr.Ret(x)
    val calls = r match
      case Rhs.Call(f, _, runtime)              => !runtime || Exports.imported(f)
      case _: (Rhs.CallClosure | Rhs.CallTable) => true
      case _                                    => false
    calls && open(x.ctype).nonEmpty && returned(body)

  /** Define `x` from `slot`, what code gave that wrote words, if they are several, to `place`. */
  protected def received(x: Var, slot: String, place: Option[String]): Unit =
    narrow(x, place.filter(_ => x.ctype.words.sizeIs > 1).getOrElse(slot))

  /** Whether `fn` has storage for its result as its last argument: where nobody knows how many words that is, and as code
    * that is called without being known, whose caller may not know it.
    */
  protected def placing(fn: Fn): Boolean = flat && (entries(fn.name) || fn.ret.slot)

  /** What a function returns where its result `v`, of type `t`, is a slot: words of unknown number in the caller's storage.
    * A constant, which is dead code's after an abort, stays as it is.
    */
  protected def returned(v: String, t: CType): String =
    t match
      case CType.Words(ts)       => giveWords(v, ts)
      case t if open(t).nonEmpty =>
        val n = s"%ret.${ids.next()}"
        line(s"  $n.p = inttoptr i64 $resultAt to ptr")
        line(s"  $n = call i64 @fx_slot_copy(i64 $v, ptr ${operand(open(t).get)}, ptr $n.p)")
        s"i64 $n"
      case t => slotted(v, t, s"ret.${ids.next()}")

  /** The arguments `args` of a jump back to the start of a function with parameters `params`, each value of unknown size
    * in storage of its parameter's own: that of the turn before may be what the next one writes to. All are copied before
    * any gets there, since one may be another's now.
    */
  protected def carried(params: List[Var], args: List[Atom]): List[String] =
    val moved = params.zip(args).map((p, a) =>
      a match
        case v: Var if v != p => open(v.ctype)
        case _                => None
    )
    def copy(v: String, w: Option[Atom]) = w.fold(v) { w =>
      val n = s"%next.${ids.next()}"
      line(s"  $n = call i64 @fx_slot_copy(i64 $v, ptr ${operand(w)}, ptr ${reserved(Size.most)})")
      n
    }
    val values = args.map(a => zeroIfUnit(operand(a), a.tpe))
    val first = if moved.count(_.isDefined) > 1 then values.zip(moved).map(copy) else values
    first.zip(moved).map(copy)

  /** `dup` or `drop` the variable of `e`, starting in block `label`; the block emission continues
    * in. A reference directly; a slot as its witness says (Rule CM4.1), by a call
    * made only where the witness's `kind` says the slot holds a reference: an immediate's `dup` and
    * `drop` do nothing, so they are not called.
    */
  protected def count(e: Expr.Dup | Expr.Drop, label: Label): Label =
    val (x, op, field) = e match
      case Expr.Dup(x, _)  => (x, "dup", EmitSlots.dup)
      case Expr.Drop(x, _) => (x, "drop", EmitSlots.drop)
    Core.witnessOf(x) match
      case None =>
        line(s"  call void @fx_$op(ptr ${operand(x)})")
        label
      case Some(w) =>
        val n = ids.next()
        line(s"  %wop.$n.k = load i64, ptr ${operand(w)}")
        line(s"  %wop.$n.r = icmp ne i64 %wop.$n.k, 0")
        line(s"  br i1 %wop.$n.r, label %wref.$n, label %wend.$n")
        line(s"wref.$n:")
        if flat then line(s"  call void @fx_slot_$op(i64 ${operand(x)}, ptr ${operand(w)})")
        else
          line(s"  %wop.$n.p = getelementptr inbounds %fx.witness, ptr ${operand(w)}, i32 0, i32 $field")
          line(s"  %wop.$n = load ptr, ptr %wop.$n.p")
          line(s"  call void %wop.$n(i64 ${operand(x)})")
        line(s"  br label %wend.$n")
        line(s"wend.$n:")
        Label(s"wend.$n")

  /** The test, in a checked build, that parameter `p` has what [[Frames.framed]] says every call gives it. */
  protected def framed(p: Var): Unit =
    Core.witnessOf(p) match
      case None =>
        declared("fx_framed") = "declare void @fx_framed(ptr)"
        line(s"  call void @fx_framed(ptr ${operand(p)})")
      case Some(w) =>
        declared("fx_slot_framed") = "declare void @fx_slot_framed(i64, ptr)"
        line(s"  call void @fx_slot_framed(i64 ${operand(p)}, ptr ${operand(w)})")

  /** The tag of `v`, a slot of an instance whose layout its witness `w` decides (Rule CM3.7): the runtime's answer where
    * values are flat, else its low byte if the witness is an immediate's, or the `i16` of the cell it points to.
    */
  protected def openTag(v: Atom, w: String, n: String): String =
    val witness = operand(Var(w, CType.Witness))
    if flat then line(s"  %tag.$n = call i32 @fx_data_tag(i64 ${operand(v)}, ptr $witness)")
    else
      line(s"  %otk.$n = load i64, ptr $witness")
      line(s"  %otr.$n = icmp ne i64 %otk.$n, 0")
      line(s"  br i1 %otr.$n, label %otc.$n, label %oti.$n")
      line(s"oti.$n:")
      line(s"  %oti.$n.t = and i64 ${operand(v)}, 255")
      line(s"  %oti.$n.v = trunc i64 %oti.$n.t to i32")
      line(s"  br label %otj.$n")
      line(s"otc.$n:")
      line(s"  %otc.$n.c = inttoptr i64 ${operand(v)} to ptr")
      line(s"  %otc.$n.p = getelementptr inbounds i8, ptr %otc.$n.c, i64 ${header(v) - 8}")
      line(s"  %otc.$n.h = load i16, ptr %otc.$n.p")
      line(s"  %otc.$n.v = zext i16 %otc.$n.h to i32")
      line(s"  br label %otj.$n")
      line(s"otj.$n:")
      line(s"  %tag.$n = phi i32 [ %oti.$n.v, %oti.$n ], [ %otc.$n.v, %otc.$n ]")
    s"%tag.$n"

  /** `x = c`, a call of an accessor that takes slots ([[EmitLLVM.slotted]]), starting in block
    * `label`; the block emission continues in.
    */
  protected def accessor(x: Var, c: Rhs.Call, label: Label): Label =
    val n = ids.next()
    if flat then
      flatAccessor(x, c)
      label
    else
      val args = c.args.zip(EmitLLVM.slotted(c.fn)).zipWithIndex.map { case ((a, slot), i) =>
        if slot then slotted(operand(a), a.tpe, s"$n.$i") else s"ptr ${operand(a)}"
      }
      val end =
        if c.fn == Accessors.openGet then
          openField(x, args, c.args, n)
          Label(s"ofj.$n")
        else
          line(s"  %${x.name}.s = call i64 @${c.fn}(${args.mkString(", ")})")
          label
      narrow(x, s"%${x.name}.s")
      end

  /** `x = fx_w_data(as)`: the number of variants, then for each that of its fields and the witnesses of their types. The
    * runtime keeps what each place in the program, by a number, asked for last.
    */
  protected def instanceOf(x: Var, as: List[Atom]): Unit =
    declared(Accessors.instance) = s"declare ptr @${Accessors.instance}(i64, i64, ptr, i64)"
    val sig = as.tail
    val to = listed(sig)
    val place = sig.map { case Var(n, _) => n; case a => a.toString }.hashCode & 63
    line(
      s"  %${x.name} = call ptr @${Accessors.instance}(i64 $place, i64 ${operand(as.head)}, ptr $to, i64 ${sig.size})"
    )

  /** The address of storage that holds `as`, each in a slot. */
  private def listed(as: List[Atom]): String =
    val to = reserved(as.size)
    as.zipWithIndex.foreach { (a, i) =>
      val v = slotted(operand(a), a.tpe, ids.next().toString)
      val at = s"%list.${ids.next()}"
      line(s"  $at = getelementptr inbounds i64, ptr $to, i64 $i")
      line(s"  store $v, ptr $at")
    }
    to

  /** [[accessor]] where values are flat ([[Accessors.placed]]). */
  private def flatAccessor(x: Var, c: Rhs.Call): Unit =
    def bits(a: Atom) = slotted(operand(a), a.tpe, ids.next().toString)
    val s = s"%${x.name}.s"
    (c.fn, c.args) match
      case (Accessors.openGet, List(obj, w, Atom.IntC(tag, _), i, _)) =>
        val to = reserved(Size.most)
        val (f, at) = if tag < 0 then ("fx_unfit", "") else ("fx_data_get", s"i64 $tag, ")
        line(s"  $s = call i64 @$f(${bits(obj)}, ptr ${operand(w)}, $at${bits(i)}, ptr $to)")
      case (Accessors.fit, List(v, w, most)) =>
        line(s"  $s = call i64 @fx_fit(${bits(v)}, ptr ${operand(w)}, ${bits(most)})")
      case (Accessors.build, w :: tag :: fields) =>
        val from = if fields.isEmpty then "null" else listed(fields)
        val to = reserved(Size.most)
        line(s"  $s = call i64 @fx_data_new(ptr ${operand(w)}, ${bits(tag)}, ptr $from, ptr $to)")
      case _ => sys.error(s"internal: a call of ${c.fn} that is no accessor of flat values")
    narrow(x, s)

  /** `%x.s = fx_open_get(obj, w, at, width, slot)` (`args` as typed operands, `atoms` as given): the
    * field of `width` bytes at byte `at` of the slot, zero-extended, if the witness `w` is an
    * immediate's, else payload slot `slot` of the cell, past its header ([[header]]).
    */
  private def openField(x: Var, args: List[String], atoms: List[Atom], n: String): Unit =
    val List(obj, w, at, width, _) = args: @unchecked
    val slot = atoms(4) match
      case Atom.IntC(v, _) => v.toInt
      case a               => sys.error(s"internal: a field read of an open instance at slot $a")
    line(s"  %ofk.$n = load i64, ${w}")
    line(s"  %ofr.$n = icmp ne i64 %ofk.$n, 0")
    line(s"  br i1 %ofr.$n, label %ofc.$n, label %ofi.$n")
    line(s"ofi.$n:")
    line(s"  %ofi.$n.a = shl ${at}, 3")
    line(s"  %ofi.$n.s = lshr ${obj}, %ofi.$n.a")
    line(s"  %ofi.$n.w = shl ${width}, 3")
    line(s"  %ofi.$n.u = sub i64 64, %ofi.$n.w")
    line(s"  %ofi.$n.m = lshr i64 -1, %ofi.$n.u")
    line(s"  %ofi.$n.v = and i64 %ofi.$n.s, %ofi.$n.m")
    line(s"  br label %ofj.$n")
    line(s"ofc.$n:")
    line(s"  %ofc.$n.c = inttoptr ${obj} to ptr")
    line(s"  %ofc.$n.p = getelementptr inbounds i8, ptr %ofc.$n.c, i64 ${header(atoms.head) + 8 * slot}")
    line(s"  %ofc.$n.v = load i64, ptr %ofc.$n.p")
    line(s"  br label %ofj.$n")
    line(s"ofj.$n:")
    line(s"  %${x.name}.s = phi i64 [ %ofi.$n.v, %ofi.$n ], [ %ofc.$n.v, %ofc.$n ]")

  /** The runtime's witness record `name`: one it has, or one of the numbers that `name` gives ([[Size.name]]), for a type
    * whose values are several words or have spare patterns. `printer` prints a value of the type, whose parameter has the
    * type given with it.
    */
  protected def witnessRecord(name: String, printer: Option[(String, CType)]): (String, Option[String]) =
    val size = name.split(FlatValues.witness, 2).lift(1).map(_.split('.').toList.map(BigInt(_)))
    val symbol = if name.contains(':') then s"@\"fx_w_$name\"" else s"@fx_w_$name"
    if size.isEmpty && printer.isEmpty then symbol -> None
    else
      val numbers = size.getOrElse(List[BigInt](0, 1, 1, 0, 0, 256))
      val List(bytes, words, map) = numbers.take(3): @unchecked
      val (dup, drop) =
        if words > 1 then ("many_dup", "many_drop")
        else if map != 0 then ("ref_dup", "ref_drop")
        else ("imm_keep", "imm_keep")
      val wrap = printer.fold("null")(_ => s"@\"fx_diag_wrap_$name\"")
      val shown = printer.fold("") { (f, param) =>
        val nowhere = List("", s"define internal void $wrap(i64 %slot) {", "entry:").mkString("\n")
        val (as, body) = printed(param)
        s"$nowhere\n$body  %r = call ${EmitLLVM.llType(CType.Unit)} ${EmitLLVM.user(f)}($as)\n  ret void\n}\n"
      }
      symbol -> Some(
        s"$symbol = private unnamed_addr constant %fx.witness " +
          s"{ i64 ${if map == 0 then 0 else 1}, ptr @fx_$dup, ptr @fx_$drop, i64 ${
              if bytes == 0 then 8 else bytes
            }, " +
          s"ptr $wrap, [6 x i64] [${numbers.map(n => s"i64 $n").mkString(", ")}] }$shown"
      )

  /** The operands of a printer whose parameter is of type `t`, or whose parameters are its words, and the code that gets
    * them out of `%slot`.
    */
  private def printed(t: CType): (String, String) =
    val at = out.length
    val p: Var = Var(s"shown.${ids.next()}", t)
    t match
      case CType.Words(ts) =>
        line("  %words = inttoptr i64 %slot to ptr")
        val ws = ts.zipWithIndex.map { (w, i) =>
          val v: Var = Var(s"${p.name}.$i", w)
          line(s"  %${v.name}.a = getelementptr inbounds i64, ptr %words, i64 $i")
          line(s"  %${v.name}.l = load i64, ptr %${v.name}.a")
          narrow(v, s"%${v.name}.l")
          s"${EmitLLVM.llType(w)} ${operand(v)}"
        }
        (ws.mkString(", "), taken(at))
      case _ =>
        narrow(p, "%slot")
        (s"${EmitLLVM.llType(t)} ${operand(p)}", taken(at))

private[backend] object EmitSlots:

  /** Where a size has the number of its words and their map (`fx_size`), and a witness its functions (`fx_witness`). */
  private val (count, map) = (1, 2)
  private val (dup, drop) = (1, 2)

  val declarations: List[String] = List(
    "declare i64 @fx_slot_load(ptr, ptr, ptr)",
    "declare i64 @fx_array_get_slot(ptr, i64, ptr, ptr)",
    "declare void @fx_array_put_slot(ptr, i64, i64, ptr)",
    "declare void @fx_slot_store(ptr, i64, ptr)",
    "declare i64 @fx_slot_copy(i64, ptr, ptr)",
    "declare void @fx_slot_dup(i64, ptr)",
    "declare void @fx_slot_drop(i64, ptr)",
    "declare i64 @fx_unfit(i64, ptr, i64, ptr)",
    "declare i64 @fx_fit(i64, ptr, i64)",
    "declare i64 @fx_data_new(ptr, i64, ptr, ptr)",
    "declare i64 @fx_data_get(i64, ptr, i64, i64, ptr)",
    "declare i32 @fx_data_tag(i64, ptr)",
    "declare ptr @fx_alloc_fit(ptr, i32, i32, i64)",
    "declare void @fx_imm_keep(i64)",
    "declare void @fx_many_dup(i64)",
    "declare void @fx_many_drop(i64)"
  )
