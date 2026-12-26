package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.EmitLLVM.Label

/** Core to textual LLVM IR (slice §4.1). Opaque pointers only; no target triple, so the driver's
  * target applies (`clang`'s host default, or `ship --target`). User functions are `@fx_u_<name>`;
  * the C runtime (`runtime/fixed_rt.c`) defines `main`, which calls `@fx_u_main`. A unit value is
  * an `i8` 0.
  *
  * `placed` gives the area of each cell and of each call's result ([[Frames]]); a function that builds its result in
  * its caller's area has that area as its last parameter, `%fx.dest`. A function with cells in its own area marks it
  * on entry and resets it before it returns, before it jumps back to `loop`, or as soon as nothing that follows
  * uses them ([[scope]]). A bare variable holds a cell without a count word: descriptor at offset 0 and payload at 8,
  * not at 8 and 16. With `internal` off, every function keeps external linkage ([[linkage]]).
  *
  * A checked integer operation ([[PrimOp.Checked]]) branches to `fx_panic_arith` where a check
  * fails, or, where `arithmetic` gives the ids of `Overflow` and `DivideByZero` (code that `main`
  * reaches installs a handler of one), to `fx_abort_arith`, after which the operation's result is
  * a wrapped value that the test [[Aborts]] put after it discards.
  *
  * A hole's marker is read only by a drop on the way out of an abort before the hole is filled
  * (`spec/memory_management.md` §7.1), so a function of `unmarked`, proved unable to abort
  * ([[Aborts.total]]), writes none: no `fx_hole()`, no store of it, and a fill is a plain store.
  *
  * A closure's payload slots 0 and 1 hold its exclusive and its shared code pointer, and its
  * captures follow from slot 2; a capability table is an array of `%fx.codes` pairs. A slot is 64
  * bits on every target, so the IR names every slot by its byte offset `8 * i` past the header and
  * the same text builds for a 32-bit target as well.
  */
final class EmitLLVM(
    placed: Frames,
    internal: Boolean,
    arithmetic: Option[(Long, Long)] = None,
    unmarked: Set[String] = Set.empty,
    diagWitnesses: Map[String, (String, CType)] = Map.empty,
    diagNames: Map[String, String] = Map.empty,
    diagActive: Boolean = false,
    exports: Map[String, String] = Map.empty,
    failureKeys: Map[BigInt, String] = Map.empty,
    lanes: Map[String, Lanes.Loop] = Map.empty,
    offers: Map[String, String] = Map.empty
):
  private val out = new StringBuilder
  private val ids = Iterator.from(1)
  private val aliases = mutable.Map.empty[String, String]

  /** The `fx_hole()` results left out of the function being emitted ([[unmarked]]). */
  private val unset = mutable.Set.empty[String]
  private val strings = mutable.LinkedHashMap.empty[String, String]
  private val declared = mutable.LinkedHashMap.empty[String, String]
  private val statics = mutable.LinkedHashMap.from(offers)
  private val entries = mutable.Set.empty[String]
  private val signatures = mutable.Map.empty[String, Fn]

  /** The function being emitted. */
  private val emitting = scala.util.DynamicVariable("")

  /** Where the emitted function resets its own area before it returns; none if it has none, or closed it. */
  private val scope = scala.util.DynamicVariable(Option.empty[Frames.Scope])

  /** The jumps back to the emitted function's `loop` block: each one's own block, and what it passes to the phis. */
  private val jumps = mutable.ListBuffer.empty[(Label, List[String])]

  /** The loops LLVM unrolls ([[LoopHints.short]]). */
  private val short = mutable.Map.empty[String, Int]
  private val inlined = mutable.Map.empty[String, String].withDefaultValue("")

  def program(fns: List[Fn]): String =
    short ++= LoopHints.short(fns)
    if internal then inlined ++= LoopHints.inlined(fns)
    entries ++= Core.indirectEntries(fns)
    signatures ++= fns.map(f => f.name -> f)
    val bodies =
      fns.map(f => emitting.withValue(f.name)(scope.withValue(placed.scope(f))(function(f)))).mkString("\n")
    val diagEntries = if diagActive then fns.flatMap(f => displayOf(f.name).map(d => (f.name, d))) else Nil
    if diagEntries.nonEmpty then
      val entries = diagEntries.map { (fn, d) =>
        val sn = strings.getOrElseUpdate(d, s"str.${strings.size + 1}")
        s"%fx.diagfn { ptr ${EmitLLVM.user(fn)}, ptr @$sn }"
      }.mkString(", ")
      statics("fx_diag_fn_table") =
        s"@fx_diag_fn_table = global [${diagEntries.size} x %fx.diagfn] [ $entries ]\n" +
          s"@fx_diag_fn_count = global i64 ${diagEntries.size}\n"
    val globals = strings.map((s, name) => stringGlobal(name, s)).mkString + statics.values.mkString
    val decls = (EmitLLVM.always ++ declared.values).mkString("\n")
    s"${InstanceIds.lines(failureKeys)}${EmitLLVM.types}$globals\n$decls\n\n$bodies${LoopHints.nodes(short.values)}"

  /** Emit `fn`. When it is an indirect entry ([[Core.indirectEntries]]), a closure's code or a table entry, every parameter
    * after the closure or table, and the result, is an `i64` slot (Rule CM3.3(3)), so it narrows its parameters on entry
    * and widens its result. Otherwise a call of `fn` in tail position in its own body is a jump to the `loop` block,
    * whose phis take the new parameters: the native stack stays bounded however often `fn` calls itself so (a derived
    * `unfold` or `map` of linear data, `Generated.inOrder`, and a derived `fold` or `para` of it, `Generated.foldDown`).
    */
  private def function(fn: Fn): String =
    val slots = entries(fn.name)
    out.clear()
    aliases.clear()
    unset.clear()
    jumps.clear()
    line("entry:")
    if scope.value.isDefined then
      if placed.takes(fn.name) then line("  %fx.own = call ptr @fx_frame_own(ptr %fx.dest)")
      line(s"  %fx.mark = load ptr, ptr $own")
    val inSlot = fn.params.zipWithIndex.map((p, i) => p -> (slots && i > 0)).toMap
    fn.params.filter(inSlot).foreach(p => narrow(p, s"%${p.name}.s"))
    if !slots then line("  br label %loop\nloop:")
    val loopAt = out.length
    val (result, end) = value(fn.body, Label(if slots then "entry" else "loop"), Some(fn))
    val retType = if slots then "i64" else EmitLLVM.llType(fn.ret)
    if end.nonEmpty then leave(fn, result)
    val renamed = if jumps.isEmpty then "" else ".in"
    val params = fn.params.zipWithIndex.map { (p, i) =>
      val alone = if i == 0 && LoopHints.fresh(fn) then " noalias" else ""
      if inSlot(p) then s"i64 %${p.name}.s" else s"${EmitLLVM.llType(p.ctype)}$alone %${p.name}$renamed"
    } ++ Option.when(placed.takes(fn.name))("ptr %fx.dest")
    val phis = fn.params.zipWithIndex.map { (p, i) =>
      val from = jumps.map((l, as) => s"[ ${as(i)}, %${l.name} ]").mkString(", ")
      s"  %${p.name} = phi ${EmitLLVM.llType(p.ctype)} [ %${p.name}.in, %entry ], $from\n"
    }
    if jumps.nonEmpty then out.insert(loopAt, phis.mkString)
    val name = EmitLLVM.user(fn.name)
    val types = fn.params.map(p => if inSlot(p) then "i64" else EmitLLVM.llType(p.ctype))
    val exported = exports.get(fn.name).fold("")(Exports.entry(_, name, types, retType, placed.takes(fn.name)))
    s"${exported}define ${linkage(fn)}$retType $name(${params.mkString(", ")})${inlined(fn.name)} {\n$out}\n"

  /** Close the scope if it is open and return `result` from `fn`, in a slot from an indirect entry. */
  private def leave(fn: Fn, result: String): Unit =
    reset()
    val ret = zeroIfUnit(result, fn.ret)
    val slot = entries(fn.name)
    line(s"  ret ${if slot then slotted(ret, fn.ret, s"ret.${ids.next()}") else s"${EmitLLVM.llType(fn.ret)} $ret"}")

  /** Emit `e`, starting in block `label`; its result operand and the block it ends in, none where it
    * ends in a jump back to `loop` or has returned. `tail`: the function, if `e`'s result is its result.
    */
  private def value(e: Expr, label: Label, tail: Option[Fn]): (String, Option[Label]) =
    e match
      case Expr.Ret(a)            => (if a.tpe == CType.Unit then "0" else operand(a), Some(label))
      case d @ Expr.Dup(_, body)  => value(body, count(d, label), tail)
      case d @ Expr.Drop(_, body) => value(body, count(d, label), tail)

      /** A self call whose arguments are not in its parameters' form stays a call. */
      case Expr.Let(x, Rhs.Call(f, args, false), Expr.Ret(y))
          if y == x &&
            tail.exists(fn => fn.name == f && !entries(f) && fn.params.map(_.ctype) == args.map(_.tpe)) =>
        jumps += label -> args.map(a => zeroIfUnit(operand(a), a.tpe))
        reset()
        line(s"  br label %loop${LoopHints.named(short.get(f))}")
        ("", None)

      /** The scope closes here, and what follows returns by itself. */
      case _: Expr.Let if tail.isDefined && scope.value.exists(_.closes(e)) =>
        reset()
        scope.withValue(None):
          val (result, end) = value(e, label, tail)
          tail.filter(_ => end.nonEmpty).foreach(leave(_, result))
        ("", None)

      /** Where every branch of `r` jumped back to `loop` or returned, `body` is `Ret(x)` (`tail` holds only then). */
      case Expr.Let(x, r, body) =>
        if scope.value.exists(_.resets(x.name)) then reset()
        rhs(x, r, label, tail.filter(_ => body == Expr.Ret(x))).fold(("", None))(value(body, _, tail))

  /** `dup` or `drop` the variable of `e`, starting in block `label`; the block emission continues
    * in. A reference directly; a slot through its witness's entry (Rule CM4.1), an indirect call
    * made only where the witness's `kind` says the slot holds a reference: an immediate's `dup` and
    * `drop` do nothing, so they are not called.
    */
  private def count(e: Expr.Dup | Expr.Drop, label: Label): Label =
    val (x, op, field) = e match
      case Expr.Dup(x, _)  => (x, "dup", EmitLLVM.witnessDup)
      case Expr.Drop(x, _) => (x, "drop", EmitLLVM.witnessDrop)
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
        line(s"  %wop.$n.p = getelementptr inbounds %fx.witness, ptr ${operand(w)}, i32 0, i32 $field")
        line(s"  %wop.$n = load ptr, ptr %wop.$n.p")
        line(s"  call void %wop.$n(i64 ${operand(x)})")
        line(s"  br label %wend.$n")
        line(s"wend.$n:")
        Label(s"wend.$n")

  /** Emit `x = r`, starting in block `label`; the block emission continues in, none where every branch
    * of `r` jumped back to `loop` or returned. `tail`: as for [[value]], for the branches of `r`.
    */
  private def rhs(x: Var, r: Rhs, label: Label, tail: Option[Fn]): Option[Label] =
    r match
      case Rhs.Move(a)                                              => move(x, a); Some(label)
      case Rhs.Prim(op, args)                                       => Some(prim(x, op, args, label))
      case c @ Rhs.Call(f, _, true) if EmitLLVM.slotted.contains(f) => Some(accessor(x, c, label))
      case c: Rhs.Call                                              => call(x, c); Some(label)
      case Rhs.Catch(f, args) => call(x, Rhs.Call(f, args, runtime = false)); Some(label)
      case Rhs.If(c, t, f)    =>
        val n = ids.next()
        line(s"  br i1 ${operand(c)}, label %then.$n, label %else.$n")
        join(x, Label(s"join.$n"), List(Label(s"then.$n") -> t, Label(s"else.$n") -> f), tail)

      /** Never reached: a type with no variant (Rule 7.1.a), an arm a `match`'s tests exclude ([[Lower.never]]). */
      case rhs @ (Rhs.Switch(_, Nil) | Rhs.Panic(_, _)) =>
        val n = ids.next()
        rhs match
          case Rhs.Switch(_, Nil) =>
            declared("fx_unreachable") = "declare void @fx_unreachable()"
            line("  call void @fx_unreachable()")
          case Rhs.Panic(message, _) =>
            declared("fx_panic_message") = "declare void @fx_panic_message(ptr) cold noreturn"
            line(s"  call void @fx_panic_message(ptr ${operand(Atom.StrC(message))})")
          case _ => ()
        line("  unreachable")
        line(s"dead.$n:")
        aliases(x.name) = "poison"
        Some(Label(s"dead.$n"))
      case Rhs.Switch(v, cases) =>
        val n = ids.next()

        /** Pointer or immediate: the scrutinee's Core type. An immediate's tag is its low byte, or
          * 0 with one variant (Rule CM3.5); a cell's is the `i16` after its count ([[tag16]]); a
          * slot's is either, as its witness says ([[openTag]]).
          */
        val tag = v.tpe match
          case CType.Imm(_, true) =>
            line(s"  %tagb.$n = trunc i64 ${operand(v)} to i8")
            line(s"  %tag.$n = zext i8 %tagb.$n to i32")
            s"%tag.$n"
          case CType.Imm(_, false) => "0"
          case CType.Slot(w)       => if cases.sizeIs == 1 then "0" else openTag(v, w, n)
          case _                   =>
            line(s"  %tagp.$n = getelementptr inbounds i8, ptr ${operand(v)}, i64 ${header(v) - 8}")
            line(s"  %tagh.$n = load i16, ptr %tagp.$n")
            line(s"  %tag.$n = zext i16 %tagh.$n to i32")
            s"%tag.$n"
        val labelled = cases.zipWithIndex.map { case ((tag, c), i) => (tag, Label(s"case.$n.$i"), c) }
        val branches = labelled.init.map((tag, l, _) => s"i32 $tag, label %${l.name}").mkString(" ")
        line(s"  switch i32 $tag, label %${labelled.last._2.name} [ $branches ]")
        join(x, Label(s"join.$n"), labelled.map((_, l, c) => l -> c), tail)
      case c: Rhs.Con if x.ctype.immediate => pack(x, c); Some(label)
      case Rhs.Con(tag, Nil)               =>
        val name = s"nullary.$tag"
        statics(name) =
          s"@$name = private unnamed_addr constant <{ i64, i16, i16, i32 }> <{ i64 -1, i16 ${tag16(tag)}, i16 0, i32 0 }>, align 8\n"
        aliases(x.name) = s"@$name"
        Some(label)
      case c @ Rhs.Con(_, fields) =>
        allocate(x, c)
        store(x, fields.zip(Layout.slots(fields.map(_.tpe))))
        Some(label)
      case Rhs.Reuse(token, tag, fields, _) =>
        val types = fields.map(_.tpe)
        val size = 8 * fields.size
        val map = refs(types, 0)
        line(s"  %${x.name} = call ptr @fx_alloc_at(ptr ${operand(token)}, i32 ${tag16(tag)}, i32 $map, i64 $size)")
        store(x, fields.zip(Layout.slots(types)))
        Some(label)
      case f @ Rhs.Field(obj, slot) =>
        /** Pointer or immediate: `obj`'s Core type. An immediate's field is at bit offset `slot`;
          * a table's captured argument is at pointer index `slot`, after its entries.
          */
        obj.tpe match
          case _: CType.Imm => unpack(x, f)
          case CType.Table  =>
            line(s"  %${x.name}.p = getelementptr inbounds ptr, ptr ${operand(obj)}, i64 $slot")
            load(x)
          case _ =>
            line(s"  %${x.name}.p = getelementptr inbounds i8, ptr ${operand(obj)}, i64 ${header(obj) + 8 * slot}")
            load(x)
        Some(label)
      case Rhs.Hole(cell, slot) =>
        line(s"  %${x.name} = getelementptr inbounds i8, ptr ${operand(cell)}, i64 ${header(cell) + 8 * slot}")
        Some(label)
      case Rhs.Fill(hole, v) =>
        fill(hole, v)
        aliases(x.name) = "0"
        Some(label)
      case c @ Rhs.Closure(code, Nil, _) =>
        val name = s"closure.$code"
        val slots = codes(c).map(p => s"%fx.code { ptr $p, [0 x i64] zeroinitializer }")
        statics(name) = s"@\"$name\" = private unnamed_addr constant <{ i64, i16, i16, i32, %fx.code, %fx.code }> " +
          s"<{ i64 -1, i16 ${tag16(Layout.closureTag)}, i16 0, i32 0, ${slots.mkString(", ")} }>, align 8\n"
        aliases(x.name) = s"@\"$name\""
        Some(label)
      case c @ Rhs.Closure(_, captures, _) =>
        allocate(x, c)
        codes(c).zipWithIndex.foreach((p, slot) => put(x, slot, slotted(p, CType.Boxed, s"cd.${ids.next()}")))
        store(x, captures.zip(Layout.slots(captures.map(_.tpe), first = Layout.closureCode)))
        Some(label)
      case c: Rhs.CallClosure => indirect(x, c); Some(label)
      case c: Rhs.CallTable   => indirect(x, c); Some(label)

  /** `x = call`: call the code pointer `call` selects in its closure or table (its exclusive or shared
    * entry), with that closure or table and its arguments as `i64` slots, and narrow the slot it returns
    * into `x` (Rule CM3.3(3)). A closure holds its code pointers in payload slots 0 and 1; a table
    * is an array of `%fx.codes` pairs.
    */
  private def indirect(x: Var, call: Rhs.CallClosure | Rhs.CallTable): Unit =
    val n = ids.next()
    val code: Var = Var(s"code.$n", CType.Boxed)
    val (self, args) = call match
      case Rhs.CallClosure(c, args, exclusive) =>
        val at = header(c) + (if exclusive then 0 else 8)
        line(s"  %code.$n.p = getelementptr inbounds i8, ptr ${operand(c)}, i64 $at")
        (c, args)
      case Rhs.CallTable(t, entry, args, exclusive) =>
        val which = if exclusive then 0 else 1
        line(s"  %code.$n.p = getelementptr inbounds %fx.codes, ptr ${operand(t)}, i32 $entry, i32 $which")
        (t, args)
    load(code)
    callIndirect(x, operand(code), self, args)

  /** Call `code` with `self` (a closure or a table) and `args` as `i64` slots, and narrow the slot
    * it returns into `x` (Rule CM3.3(3)).
    */
  private def callIndirect(x: Var, code: String, self: Atom, args: List[Atom]): Unit =
    val n = ids.next()
    val argList = (s"ptr ${operand(self)}" :: args.zipWithIndex.map((a, i) => slotted(operand(a), a.tpe, s"$n.$i")))
      .mkString(", ")
    line(s"  %${x.name}.s = call i64 $code($argList)")
    narrow(x, s"%${x.name}.s")

  /** A closure's code pointers, in the order of its slots: the exclusive entry, then the shared one. */
  private def codes(c: Rhs.Closure): List[String] =
    List(EmitLLVM.user(orCode(c.exclusive, c.code)), EmitLLVM.user(c.code))

  /** `x = a`: an alias, or a conversion where exactly one of them is a slot (Rule CM3.3), or
    * where a value travels as an abort payload's pointer-sized field and back (`Lower.operation`).
    */
  private def move(x: Var, a: Atom): Unit =
    (x.ctype, a.tpe) match
      case (_: CType.Slot, _: CType.Slot) => aliases(x.name) = operand(a)
      case (_: CType.Slot, from) => aliases(x.name) = slotted(operand(a), from, s"mv.${ids.next()}").stripPrefix("i64 ")
      case (_, _: CType.Slot) | (CType.Boxed, _: CType.Imm) | (CType.Boxed, CType.Int(64, _)) => narrow(x, operand(a))
      case (to, CType.Boxed) if to != CType.Boxed                                             =>
        narrow(x, slotted(operand(a), CType.Boxed, s"mv.${ids.next()}").stripPrefix("i64 "))
      case _ => aliases(x.name) = operand(a)

  /** `v` of type `t` as an `i64` operand in slot form: a pointer as its address, else [[widen]]. */
  private def slotted(v: String, t: CType, n: String): String =
    if pointer(t) then
      line(s"  %wd.$n = ptrtoint ptr $v to i64")
      s"i64 %wd.$n"
    else widen(v, t, n)

  /** Whether a value of type `t` is a pointer in a slot: a reference, a witness, a table or a position. */
  private def pointer(t: CType): Boolean =
    t match
      case CType.Boxed | CType.Witness | CType.Table | CType.Position => true
      case _                                                          => false

  /** The reference map of a cell whose slots from `first` hold `types`, as an `i32` operand: the
    * static bits of its references, or'ed at run time with the `kind` (at offset 0) of each slot
    * field's witness, shifted to that field's bit (Rules CM3.4, PR3.1).
    */
  private def refs(types: List[CType], first: Int): String =
    types.zip(Layout.slots(types, first)).foldLeft(Layout.refs(types, first).toString) {
      case (map, (CType.Slot(w), slot)) =>
        val n = ids.next()
        line(s"  %kind.$n.w = load i64, ptr ${operand(Var(w, CType.Witness))}")
        line(s"  %kind.$n.b = trunc i64 %kind.$n.w to i32")
        line(s"  %kind.$n.s = shl i32 %kind.$n.b, $slot")
        line(s"  %kind.$n = or i32 $map, %kind.$n.s")
        s"%kind.$n"
      case (map, _) => map
    }

  /** A closure's exclusive entry: `code` itself where no exclusive version was built. */
  private def orCode(exclusive: String, code: String): String = if exclusive.isEmpty then code else exclusive

  /** Emit each branch in its own block and join their results with a phi in block `at`; that block, or
    * none where every branch jumped back to `loop` or returned.
    */
  private def join(x: Var, at: Label, branches: List[(Label, Expr)], tail: Option[Fn]): Option[Label] =
    val results = branches.flatMap { (l, e) =>
      line(s"${l.name}:")
      val (v, end) = value(e, l, tail)
      end.map { e =>
        line(s"  br label %${at.name}")
        s"[ ${zeroIfUnit(v, x.ctype)}, %${e.name} ]"
      }
    }
    Option.when(results.nonEmpty) {
      line(s"${at.name}:")
      line(s"  %${x.name} = phi ${EmitLLVM.llType(x.ctype)} ${results.mkString(", ")}")
      at
    }

  /** The tag of `v`, a slot of an instance whose layout its witness `w` decides (Rule CM3.7): its
    * low byte if the witness is an immediate's, else the `i16` of the cell it points to.
    */
  private def openTag(v: Atom, w: String, n: Int): String =
    line(s"  %otk.$n = load i64, ptr ${operand(Var(w, CType.Witness))}")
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

  /** `x = c`, an immediate, built from variant `c.tag`'s `c.fields` (Rule CM3.5): the tag in the low byte if
    * `x`'s type is tagged, then each field zero-extended from its own type (an immediate field is
    * already zero above its width) and shifted to its offset ([[Layout.offsets]]), all or'ed. Every
    * bit above the fields stays zero.
    */
  private def pack(x: Var, c: Rhs.Con): Unit =
    val Rhs.Con(tag, fields) = c
    val tagged = x.ctype match
      case CType.Imm(_, t) => t
      case _               => false
    val placed = fields.zip(Layout.offsets(fields.map(_.tpe), tagged)).filter(_._1.tpe != CType.Unit)
    val parts = placed.map { (a, at) =>
      val n = ids.next()
      val bits = a.tpe match
        case CType.Int(64, _) | _: CType.Imm => operand(a)
        case CType.Float(64)                 =>
          line(s"  %pk.$n.b = bitcast double ${operand(a)} to i64")
          s"%pk.$n.b"
        case CType.Float(_) =>
          line(s"  %pk.$n.b = bitcast float ${operand(a)} to i32")
          line(s"  %pk.$n.z = zext i32 %pk.$n.b to i64")
          s"%pk.$n.z"
        case t =>
          line(s"  %pk.$n.z = zext ${EmitLLVM.llType(t)} ${operand(a)} to i64")
          s"%pk.$n.z"
      if at == 0 then bits
      else
        line(s"  %pk.$n = shl i64 $bits, $at")
        s"%pk.$n"
    }
    val all = Option.when(tagged && tag != 0)(tag.toString).toList ++ parts
    aliases(x.name) = all.reduceOption { (a, b) =>
      val n = ids.next()
      line(s"  %pk.$n = or i64 $a, $b")
      s"%pk.$n"
    }.getOrElse("0")

  /** `x = f`, the field at bit offset `f.slot` of an immediate (Rule CM3.5): shifted down, then narrowed
    * to `x`'s type, a narrower immediate masked to its width.
    */
  private def unpack(x: Var, f: Rhs.Field): Unit =
    val (v, at) = (operand(f.obj), f.slot)
    val n = ids.next()
    val shifted =
      if at == 0 then v
      else
        line(s"  %up.$n = lshr i64 $v, $at")
        s"%up.$n"
    x.ctype match
      case CType.Imm(w, _) if w < 8 =>
        line(s"  %${x.name} = and i64 $shifted, ${(BigInt(1) << (8 * w)) - 1}")
      case _ => narrow(x, shifted)

  /** The area of the emitted function's own cells: the first, or the one its destination does not use. */
  private def own: String = if placed.takes(emitting.value) then "%fx.own" else "@fx_frame_a"

  /** Reset that area to the mark taken on entry, if the function has a [[scope]] and it is not closed yet. */
  private def reset(): Unit =
    if scope.value.isDefined then line(s"  call void @fx_frame_reset(ptr $own, ptr %fx.mark)")

  /** The bytes before the payload of the cell `a` holds: 8 if it is bare, else 16. */
  private def header(a: Atom): Int =
    a match
      case Var(n, _) if placed.bare.get(emitting.value).exists(_(n)) => 8
      case _                                                         => 16

  /** Allocate the cell of `x = c`, a data value or a closure with captures. */
  private def allocate(x: Var, c: Rhs.Con | Rhs.Closure): Unit =
    val (tag, map, slots) = c match
      case Rhs.Con(tag, fields)        => (tag, refs(fields.map(_.tpe), 0), fields.size)
      case Rhs.Closure(_, captures, _) =>
        (Layout.closureTag, refs(captures.map(_.tpe), Layout.closureCode), captures.size + Layout.closureCode)
    val on = placed.area(emitting.value, x.name) match
      case None                   => "fx_alloc("
      case Some(Frames.Area.Dest) => "fx_dest_alloc(ptr %fx.dest, "
      case Some(Frames.Area.Own)  => s"fx_frame_alloc${if header(x) == 8 then "_bare" else ""}(ptr $own, "
    line(s"  %${x.name} = call ptr @${on}i32 ${tag16(tag)}, i32 $map, i64 ${8 * slots})")

  /** A cell's tag, which its header holds in 16 bits, beside the size of its block (`fixed_rt.c`):
    * a variant index, or the closure tag -1.
    */
  private def tag16(tag: Int): Int =
    require(tag >= -1 && tag < 0x10000, s"the tag $tag does not fit a cell's 16 bits")
    tag

  private def store(x: Var, fields: List[(Atom, Int)]): Unit =
    fields.filterNot((a, _) => unset(operand(a))).foreach { (a, slot) =>
      put(x, slot, slotted(operand(a), a.tpe, ids.next().toString))
    }

  /** Store `v`, an `i64` operand in slot form, into payload slot `slot` of `x`'s cell. */
  private def put(x: Var, slot: Int, v: String): Unit =
    val n = ids.next()
    line(s"  %st.$n = getelementptr inbounds i8, ptr %${x.name}, i64 ${header(x) + 8 * slot}")
    line(s"  store $v, ptr %st.$n")

  /** Write `v` into `hole`: a reference through the runtime's `fx_fill`, which a checked build
    * verifies is filled once, any other value, and a reference where the hole holds no marker
    * ([[unmarked]]), as a constructor stores it.
    */
  private def fill(hole: Atom, v: Atom): Unit =
    if v.tpe.boxed && !unmarked(emitting.value) then
      declared("fx_fill") = "declare void @fx_fill(ptr, ptr)"
      line(s"  call void @fx_fill(ptr ${operand(hole)}, ptr ${operand(v)})")
    else line(s"  store ${slotted(operand(v), v.tpe, ids.next().toString)}, ptr ${operand(hole)}")

  /** The value `v` of type `t` in its canonical slot form (Rule CM3.3), as a typed operand: a
    * narrower integer sign- or zero-extended, `bool` 0 or 1, a float its bits (`f32` zero-extended),
    * `()` 0. `n` makes the names of the instructions it emits unique.
    */
  private def widen(v: String, t: CType, n: String): String =
    val ty = EmitLLVM.llType(t)
    t match
      case CType.Int(64, _) | _: CType.Slot | _: CType.Imm => s"i64 $v"
      case CType.Unit                                      => "i64 0"
      case CType.Float(64)                                 =>
        line(s"  %wd.$n = bitcast double $v to i64")
        s"i64 %wd.$n"
      case CType.Float(_) =>
        line(s"  %wb.$n = bitcast float $v to i32")
        line(s"  %wd.$n = zext i32 %wb.$n to i64")
        s"i64 %wd.$n"
      case t =>
        val ext = t match
          case CType.Int(_, true) => "sext"
          case _                  => "zext"
        line(s"  %wd.$n = $ext $ty $v to i64")
        s"i64 %wd.$n"

  /** Load `x` from the slot at `%x.p` (Rule CM3.3): a pointer as `ptr`, which reads the slot's low
    * bytes, the address itself on a little-endian target, so the truncation costs no instruction (as
    * `load i64` and `inttoptr` it cost `generic_sum` 8% of its instructions); any other type as its
    * 64 bits, narrowed.
    */
  private def load(x: Var): Unit =
    if pointer(x.ctype) then line(s"  %${x.name} = load ptr, ptr %${x.name}.p")
    else
      line(s"  %${x.name}.s = load i64, ptr %${x.name}.p")
      narrow(x, s"%${x.name}.s")

  /** Define `x` from `slot`, an `i64` in canonical slot form (Rule CM3.3), narrowed to `x`'s type. */
  private def narrow(x: Var, slot: String): Unit =
    val v = s"%${x.name}"
    x.ctype match
      case CType.Int(64, _) | _: CType.Slot | _: CType.Imm            => aliases(x.name) = slot
      case CType.Boxed | CType.Witness | CType.Table | CType.Position => line(s"  $v = inttoptr i64 $slot to ptr")
      case CType.Float(64)                                            => line(s"  $v = bitcast i64 $slot to double")
      case CType.Float(_)                                             =>
        line(s"  $v.b = trunc i64 $slot to i32")
        line(s"  $v = bitcast i32 $v.b to float")
      case t => line(s"  $v = trunc i64 $slot to ${EmitLLVM.llType(t)}")

  private def call(x: Var, c: Rhs.Call): Unit =
    val Rhs.Call(f, args, runtime) = c
    require(runtime || !entries(f), s"$f takes slots and must be called through its closure or table")
    if !runtime then direct(x, c)
    else if f == "fx_hole" && unmarked(emitting.value) then unset += operand(x)
    else
      val params = runtimeParams(f)
      val imported = f.contains("::")
      def abi(t: CType): String = if imported then EmitLLVM.llType(t) else parameter(t)
      val argList = args.zip(params).map((a, t) => argument(a, t, abi)).mkString(", ")
      val ret = if !imported && x.ctype == CType.Unit then "void" else EmitLLVM.llType(x.ctype)
      val sym = if f.exists(c => c == ':' || c == '.' || c == '$') then s"\"$f\"" else f
      if !offers.contains(f) && !EmitLLVM.always.exists(_.contains(s" @$sym(")) then
        declared(f) = s"declare $ret @$sym(${params.map(abi).mkString(", ")})"
      if ret == "void" then
        line(s"  call void @$sym($argList)")
        aliases(x.name) = "0"
      else line(s"  %${x.name} = call $ret @$sym($argList)")

  /** `x = c`, a call of an accessor that takes slots ([[EmitLLVM.slotted]]), starting in block
    * `label`; the block emission continues in.
    */
  private def accessor(x: Var, c: Rhs.Call, label: Label): Label =
    val n = ids.next()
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

  /** `%x.s = fx_open_get(obj, w, at, width, slot)` (`args` as typed operands, `atoms` as given): the
    * field of `width` bytes at byte `at` of the slot, zero-extended, if the witness `w` is an
    * immediate's, else payload slot `slot` of the cell, past its header ([[header]]).
    */
  private def openField(x: Var, args: List[String], atoms: List[Atom], n: Int): Unit =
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

  /** `x = c`, a call of a user function. A baseline version takes and returns a value of parameter
    * type as a slot (Rule CM3.3(1)): an argument of known type is widened into it, and a result
    * narrowed out of it, as for a closure. A cell it returns has a count word: a bare `x` starts behind it.
    */
  private def direct(x: Var, c: Rhs.Call): Unit =
    val Rhs.Call(f, args, _) = c
    lazy val n = ids.next()
    val params = signatures.get(f).fold(args.map(_.tpe))(_.params.map(_.ctype))
    require(params.size == args.size, s"$f takes ${params.size} arguments, called with ${args.size}")
    val argList = args.zip(params).zipWithIndex.map { case ((a, p), i) =>
      if p.slot then slotted(operand(a), a.tpe, s"$n.$i")
      else if a.tpe == CType.Unit then argument(a, p)
      else
        /** LLVM accepts a call whose argument types differ from the callee's, and its behaviour is undefined. */
        require(EmitLLVM.llType(a.tpe) == EmitLLVM.llType(p), s"$f's parameter $i is $p, given $a")
        s"${EmitLLVM.llType(a.tpe)} ${operand(a)}"
    } ++ Option.when(placed.takes(f)):
      s"ptr ${placed.area(emitting.value, x.name).fold("null")(a => if a == Frames.Area.Own then own else "%fx.dest")}"
    val ret = signatures.get(f).fold(x.ctype)(_.ret)
    require(ret.slot || EmitLLVM.llType(ret) == EmitLLVM.llType(x.ctype), s"$f returns $ret into $x")
    val to: Var = if header(x) == 8 then Var(s"${x.name}.w", x.ctype) else x
    val loop = lanes.get(f).filter(_ => f != emitting.value)
    if loop.isDefined then
      val site = Lanes.call(x.name, EmitLLVM.user(f), loop.get, argList, n)
      statics(s"lanes.$n") = site.globals
      declared("fx_lanes") = Lanes.declarations
      site.lines.foreach(line)
    else if ret.slot then
      line(s"  %${x.name}.s = call i64 ${EmitLLVM.user(f)}(${argList.mkString(", ")})")
      narrow(to, s"%${x.name}.s")
    else line(s"  %${to.name} = call ${EmitLLVM.llType(x.ctype)} ${EmitLLVM.user(f)}(${argList.mkString(", ")})")
    if to != x then line(s"  %${x.name} = getelementptr inbounds i8, ptr %${to.name}, i64 8")

  private def prim(x: Var, op: PrimOp, args: List[Atom], label: Label): Label =
    val t = args.head.tpe
    val ty = EmitLLVM.llType(t)
    val ops = args.map(operand).mkString(", ")
    def emit(instr: String): Label =
      line(s"  %${x.name} = $instr")
      label
    (op, t) match
      case (c: (PrimOp.Checked | PrimOp.Saturating), _: CType.Int)            => checkedOp(x, c, args, label)
      case (c @ PrimOp.Checked(PrimOp.Truncate, _, true, _), _)               => checkedOp(x, c, args, label)
      case (PrimOp.Saturating(inner, _), _)                                   => prim(x, inner, args, label)
      case (PrimOp.Checked(inner, _, _, _), _)                                => prim(x, inner, args, label)
      case (PrimOp.Exact(conversion @ (PrimOp.ToFloat | PrimOp.Truncate)), _) =>
        emit(s"${if conversion == PrimOp.ToFloat then "sitofp" else "fptosi"} $ty $ops to ${EmitLLVM.llType(x.ctype)}")
      case (PrimOp.Exact(inner), CType.Int(_, signed)) =>
        emit(s"${Instructions.instruction(inner, t)} ${if signed then "nsw" else "nuw"} $ty $ops")
      case (PrimOp.Div | PrimOp.Rem, CType.Int(_, signed)) =>
        val name = if op == PrimOp.Div then "div" else "rem"
        emit(s"${if signed then "s" else "u"}$name $ty $ops")
      case (PrimOp.Neg, CType.Float(_))                                       => emit(s"fneg $ty $ops")
      case (_, CType.Float(bits)) if Instructions.floatIntrinsic.contains(op) =>
        /** LLVM's intrinsics: `sqrt`, `fabs` and `floor` every target lowers to instructions; `sin`,
          * `cos`, `exp` and `log` become calls into the maths library the link has (`-lm`).
          */
        val name = s"${Instructions.floatIntrinsic(op)}.f$bits"
        declared(name) = s"declare $ty @llvm.$name($ty)"
        emit(s"call $ty @llvm.$name($ty $ops)")
      case (PrimOp.ToFloat, _) =>
        val to = EmitLLVM.llType(x.ctype)
        (t, x.ctype) match
          case (CType.Float(a), CType.Float(b)) if a == b => aliases(x.name) = ops; label
          case (CType.Float(a), CType.Float(b)) => emit(s"${if a < b then "fpext" else "fptrunc"} $ty $ops to $to")
          case (Instructions.u64, to)           => emit(Instructions.unsigned(t, ops, to))
          case (CType.Int(_, signed), _)        => emit(s"${if signed then "si" else "ui"}tofp $ty $ops to $to")
          case _                                => emit(s"uitofp $ty $ops to $to")
      case (PrimOp.Truncate, _)                                => emit(Instructions.truncated(t, ops, x.ctype))
      case (PrimOp.Neg, _)                                     => emit(s"sub $ty 0, $ops")
      case (PrimOp.Not, _)                                     => emit(s"xor i1 $ops, true")
      case (PrimOp.Widen, CType.Float(_))                      => emit(s"fpext $ty $ops to ${EmitLLVM.llType(x.ctype)}")
      case (PrimOp.Convert | PrimOp.Widen, CType.Int(from, s)) =>
        x.ctype match
          case CType.Int(`from`, _) => aliases(x.name) = ops; label
          case to => emit(s"${Instructions.conversion(from, s, to)} $ty $ops to ${EmitLLVM.llType(to)}")
      case (PrimOp.Eq | PrimOp.Ne, CType.Unit) => emit(s"icmp ${if op == PrimOp.Eq then "eq" else "ne"} i8 0, 0")
      case _                                   => emit(s"${Instructions.instruction(op, t)} $ty $ops")

  /** `x = c(args)` on integers, starting in block `label`; the block emission continues in. A checked
    * operation has the checks `overflow` (Rule E3.6.b: the result is out of range, `MIN / -1`, a narrowing
    * `fromI64`) and `zero` (a zero divisor); each failure branches to the abort with kind 0 or 1 and
    * position `at` (none: the last argument's, a table entry's position, Rule CM4.6). A saturating one
    * has no overflow check, its result out of range being the nearest bound instead (Rule E3.6.i),
    * but a zero divisor still aborts.
    */
  private def checkedOp(x: Var, c: PrimOp.Checked | PrimOp.Saturating, args: List[Atom], label: Label): Label =
    val checked: (PrimOp.Checked, Boolean) = c match
      case c: PrimOp.Checked            => (c, false)
      case PrimOp.Saturating(inner, at) => (PrimOp.Checked(inner, at, false, inner == PrimOp.Div), true)
    val (PrimOp.Checked(op, at, overflow, zero), saturate) = checked

    /** The integer type checked: the operands', or the result's for a float truncated to it. */
    val CType.Int(bits, signed) = (if op == PrimOp.Truncate then x.ctype else args.head.tpe): @unchecked
    val n = ids.next()
    val ty = s"i$bits"
    val (operands, where) =
      if at.isEmpty && (overflow || zero) then (args.init, args.last) else (args, Atom.StrC(at))
    val List(a, b) = (operands.map(operand) :+ "").take(2): @unchecked
    val min = if signed then -(BigInt(1) << (bits - 1)) else BigInt(0)
    val max = (BigInt(1) << (bits - 1)) - 1
    val blocks = mutable.ListBuffer(label)
    def guard(cond: String, kind: Int): Unit =
      val k = ids.next()
      line(s"  br i1 $cond, label %fail.$k, label %ok.$k")
      line(s"fail.$k:")
      arithmetic match
        case None =>
          line(s"  call void @fx_panic_arith(i32 $kind, ptr ${operand(where)})")
          line("  unreachable")
        case Some((o, z)) =>
          line(s"  call void @fx_abort_arith(i64 ${if kind == 0 then o else z}, i32 $kind, ptr ${operand(where)})")
          line(s"  br label %ok.$k")
      line(s"ok.$k:")
      blocks += Label(s"ok.$k")

    op match
      case PrimOp.Truncate =>
        /** In range when `lo < a < hi` before truncation toward zero: `lo` is `-1` for an unsigned
          * type, `-2^(bits-1) - 1` for a signed one, as the nearest float above it (`>=` `-2^(bits-1)`);
          * `hi` is `2^bits` or `2^(bits-1)`. Both are powers of two, exact in either float type. NaN
          * compares false (`ordered`), so it overflows.
          */
        val fty = EmitLLVM.llType(args.head.tpe)
        val hi = math.pow(2, if signed then bits - 1 else bits)
        val (loCmp, lo) = if signed then ("oge", -hi) else ("ogt", -1.0)
        line(s"  %lo.$n = fcmp $loCmp $fty $a, ${EmitLLVM.hexDouble(lo)}")
        line(s"  %hi.$n = fcmp olt $fty $a, ${EmitLLVM.hexDouble(hi)}")
        line(s"  %in.$n = and i1 %lo.$n, %hi.$n")
        line(s"  %ovf.$n = xor i1 %in.$n, true")
        guard(s"%ovf.$n", 0)
        line(s"  %${x.name} = ${Instructions.truncated(args.head.tpe, a, x.ctype)}")
      case PrimOp.Add | PrimOp.Sub | PrimOp.Mul | PrimOp.Neg if saturate =>
        /** LLVM's saturating intrinsics; a negation is `0 - a`, a product a fixed-point one of scale 0. */
        val s = if signed then "s" else "u"
        val (name, operands) = op match
          case PrimOp.Mul => (s"${s}mul.fix.sat.$ty", (s"$ty $a, $ty $b, i32 0", s"$ty, $ty, i32"))
          case PrimOp.Neg => (s"${s}sub.sat.$ty", (s"$ty 0, $ty $a", s"$ty, $ty"))
          case _          => (s"$s${op.toString.toLowerCase}.sat.$ty", (s"$ty $a, $ty $b", s"$ty, $ty"))
        declared(name) = s"declare $ty @llvm.$name(${operands._2})"
        line(s"  %${x.name} = call $ty @llvm.$name(${operands._1})")
      case PrimOp.Add | PrimOp.Sub | PrimOp.Mul if overflow =>
        val name = s"${if signed then "s" else "u"}${op.toString.toLowerCase}.with.overflow.$ty"
        declared(name) = s"declare { $ty, i1 } @llvm.$name($ty, $ty)"
        line(s"  %ov.$n = call { $ty, i1 } @llvm.$name($ty $a, $ty $b)")
        line(s"  %${x.name} = extractvalue { $ty, i1 } %ov.$n, 0")
        line(s"  %ovf.$n = extractvalue { $ty, i1 } %ov.$n, 1")
        guard(s"%ovf.$n", 0)
      case PrimOp.Neg if overflow =>
        line(s"  %ovf.$n = icmp ${if signed then "eq" else "ne"} $ty $a, $min")
        guard(s"%ovf.$n", 0)
        line(s"  %${x.name} = sub $ty 0, $a")
      case PrimOp.Div | PrimOp.Rem =>
        line(s"  %zero.$n = icmp eq $ty $b, 0")
        if zero then guard(s"%zero.$n", 1)
        if signed then
          line(s"  %min.$n = icmp eq $ty $a, $min")
          line(s"  %m1.$n = icmp eq $ty $b, -1")
          line(s"  %ovf.$n = and i1 %min.$n, %m1.$n")
        if overflow && signed then guard(s"%ovf.$n", 0)

        /** Divide by 1 where `MIN / -1` is not checked (`wrappingDiv`: `MIN`), and after an abort
          * that returns (`fx_abort_arith`), whose result is discarded.
          */
        val returns = arithmetic.isDefined
        val bad = Option.when(signed && (!overflow || returns))(s"%ovf.$n").toList ++
          Option.when(zero && returns)(s"%zero.$n")
        val divisor = if bad.isEmpty then b else s"%d.$n"
        if bad.nonEmpty then
          if bad.sizeIs == 2 then line(s"  %bad.$n = or i1 ${bad.mkString(", ")}")
          line(s"  %d.$n = select i1 ${if bad.sizeIs == 2 then s"%bad.$n" else bad.head}, $ty 1, $ty $b")
        val name = if op == PrimOp.Div then "div" else "rem"
        val result = if saturate && signed then s"%q.$n" else s"%${x.name}"
        line(s"  $result = ${if signed then "s" else "u"}$name $ty $a, $divisor")
        if saturate && signed then line(s"  %${x.name} = select i1 %ovf.$n, $ty $max, $ty $result")
      case PrimOp.Convert if overflow =>
        x.ctype match
          case CType.Int(to, true) if signed =>
            line(s"  %${x.name} = trunc $ty $a to i$to")
            line(s"  %back.$n = sext i$to %${x.name} to $ty")
            line(s"  %ovf.$n = icmp ne $ty %back.$n, $a")
            guard(s"%ovf.$n", 0)
          case CType.Int(to, toSigned) =>
            val most = (BigInt(1) << (if toSigned then to - 1 else to)) - 1
            line(s"  %ovf.$n = icmp ${if to >= bits && signed then s"slt $ty $a, 0" else s"ugt $ty $a, $most"}")
            guard(s"%ovf.$n", 0)
            blocks += prim(x, op, operands, blocks.last)
          case _ => blocks += prim(x, op, operands, label)
      case _ => blocks += prim(x, op, operands, label)
    blocks.last

  /** The linkage of program function `fn`: external if it is part of the package's interface, else
    * `internal`, so that the optimiser may inline, specialise and delete it (its symbol stays in the
    * executable's symbol table while it has code). Today a program is one unit linked into an
    * executable, and its interface is the entry `main`, the one function the runtime calls; when
    * packages are built, the exported versions of `pub` functions will be too
    * (`spec/compilation_model.md` §6–§8). Not `private`, which would drop the symbol that `perf`
    * and `objdump` name.
    */
  private def linkage(fn: Fn): String = if !internal || fn.name == "main" then "" else "internal "

  /** A unit operand used at another type is dead code after an abort or a call of a `-> !`
    * function (`value` returns every unit result as `0`): a zero of that type.
    */
  private def zeroIfUnit(v: String, t: CType): String =
    if v != "0" then v
    else
      t match
        case CType.Boxed | CType.Witness | CType.Table | CType.Position | CType.Hole => "null"
        case CType.Float(_)                                                          => "0.0"
        case CType.Bool                                                              => "false"
        case _                                                                       => v

  /** `a` as an argument of type `t`, with its type: a unit where `t` is not one is dead code after
    * an abort or a call of a `-> !` function, passed as the zero of `t`, as [[zeroIfUnit]] makes it
    * for a join or a return (whose unit operand is `0`, where an argument's is a variable).
    */
  private def argument(a: Atom, t: CType, abi: CType => String = parameter): String =
    s"${abi(t)} ${if a.tpe == CType.Unit then zeroIfUnit("0", t) else operand(a)}"

  /** A parameter of type `t` as a runtime function declares it. The C ABI has the caller extend a
    * `bool` argument (`zeroext`); without it the callee may read the register's other bits, which
    * an `i1` narrowed from an immediate's bits ([[unpack]]) leaves holding its other fields.
    */
  private def parameter(t: CType): String = if t == CType.Bool then "i1 zeroext" else EmitLLVM.llType(t)

  /** The parameter types of each runtime function: at each position, the first type that is not a
    * unit among its calls' arguments there. Read once `program` has filled `signatures`.
    */
  private lazy val runtimeParams: Map[String, List[CType]] =
    (for
      fn <- signatures.values.toList
      case (_, Rhs.Call(f, as, true)) <- Core.lets(fn.body)
    yield f -> as.map(_.tpe)).groupMapReduce(_._1)(_._2) { (a, b) =>
      require(a.size == b.size, "a runtime function called with different numbers of arguments")
      a.zip(b).map((x, y) => if x == CType.Unit then y else x)
    }

  /** The `name @ file:line` of a function or closure code, following copies and clones to their origin. */
  private def displayOf(fn: String): Option[String] =
    diagNames.get(fn)
      .orElse(diagNames.collectFirst { case (k, v) if "[#@".exists(c => fn.startsWith(s"$k$c")) => v })

  private def operand(a: Atom): String =
    a match
      case Var(name, _)                     => aliases.getOrElse(name, s"%$name")
      case Atom.IntC(v, CType.Int(bits, _)) => EmitLLVM.twosComplement(v, bits).toString
      case Atom.IntC(v, _)                  => v.toString
      case Atom.FloatC(v, CType.Float(32))  => EmitLLVM.hexDouble(v.toFloat.toDouble)
      case Atom.FloatC(v, _)                => EmitLLVM.hexDouble(v.toDouble)
      case Atom.BoolC(b)                    => b.toString
      case Atom.UnitC                       => "0"
      case Atom.StrC(s)                     => "@" + strings.getOrElseUpdate(s, s"str.${strings.size + 1}")
      case Atom.StaticWitness(name)         =>
        diagWitnesses.get(name) match
          case Some((printer, param)) =>
            val wrap = s"fx_diag_wrap_$name"
            val arg = if EmitLLVM.llType(param) == "ptr" then "%p" else "%slot"
            statics(s"w.$name") =
              s"@fx_w_$name = private unnamed_addr constant ${EmitLLVM.witnessRecord} " +
                s"{ i64 1, ptr @fx_ref_dup, ptr @fx_ref_drop, ptr @fx_ref_copy, i64 8, ptr @$wrap }\n" +
                s"define internal void @$wrap(i64 %slot) {\n" +
                "  %p = inttoptr i64 %slot to ptr\n" +
                s"  %r = call ${EmitLLVM.llType(CType.Unit)} ${EmitLLVM.user(printer)}(${EmitLLVM.llType(param)} $arg)\n" +
                "  ret void\n}\n"
            s"@fx_w_$name"
          case None =>
            declared(s"fx_w_$name") = s"@fx_w_$name = external constant ${EmitLLVM.witnessRecord}"
            s"@fx_w_$name"
      case Atom.StaticTable(key, es) =>
        val name = s"@\"fx_t_$key\""
        val code = (f: String) => if f.isEmpty then "null" else EmitLLVM.user(f)
        val ptrs = es.map((sh, ex) => s"%fx.codes { ptr ${code(orCode(ex, sh))}, ptr ${code(sh)} }")
        statics(name) = s"$name = private unnamed_addr constant [${es.size} x %fx.codes] [${ptrs.mkString(", ")}]\n"
        name
      case Atom.DynTable(layout, captures) =>
        declared("fx_table") = "declare ptr @fx_table(ptr, i64, i64, ...)"
        val args =
          (s"ptr ${operand(layout)}" :: s"i64 ${layout.entries.size}" :: s"i64 ${captures.size}" ::
            captures.map(c => s"ptr ${operand(c)}")).mkString(", ")
        val n = ids.next()
        line(s"  %dt.$n = call ptr (ptr, i64, i64, ...) @fx_table($args)")
        s"%dt.$n"

  /** A string constant: a static heap object (`rc = -1`, never counted or freed). Layout as `fx_string`. */
  private def stringGlobal(name: String, s: String): String =
    val bytes = s.getBytes("UTF-8")
    val body =
      bytes.map(b => if b >= 0x20 && b < 0x7f && b != '"' && b != '\\' then b.toChar.toString else f"\\$b%02X").mkString
    s"@$name = private unnamed_addr constant <{ i64, i16, i16, i32, i64, [${bytes.length + 1} x i8] }> " +
      s"<{ i64 -1, i16 0, i16 0, i32 0, i64 ${bytes.length}, [${bytes.length + 1} x i8] c\"$body\\00\" }>, align 8\n"

  private def line(s: String): Unit =
    val _ = out.append(s).append('\n')

object EmitLLVM:

  /** A basic block's label: `name:` starts the block, `%name` branches to it. */
  final private case class Label(name: String)

  /** The module's named struct types. A table is an array of code pairs, whose fields are `ptr`, so
    * the target lays them out, and a witness's code pointers are read by field index for the same
    * reason. `%fx.code` is a code pointer in a 64-bit slot of a static closure: the empty `i64`
    * array aligns and pads it to 8 bytes on every target, the padding zero, as a slot's upper half
    * is on a 32-bit target (Rule CM3.3).
    */
  private val types =
    "%fx.codes = type { ptr, ptr }\n" +
      "%fx.code = type { ptr, [0 x i64] }\n" +
      "%fx.witness = type { i64, ptr, ptr, ptr, i64, ptr }\n" +
      "%fx.diagfn = type { ptr, ptr }\n"

  /** The runtime's value witness record `fx_witness`: `kind`, then the `dup`, `drop` and `copy`
    * code pointers, which are pointer-width, and `width`.
    */
  private val witnessRecord = "%fx.witness"
  private val (witnessDup, witnessDrop) = (1, 2)

  private val always = List(
    "declare void @fx_dup(ptr)",
    "declare void @fx_drop(ptr)",
    "declare void @fx_panic_arith(i32, ptr) cold noreturn",
    "declare void @fx_abort_arith(i64, i32, ptr) cold",
    "declare void @fx_ref_dup(i64)",
    "declare void @fx_ref_drop(i64)",
    "declare i64 @fx_ref_copy(i64)",
    "declare ptr @fx_alloc(i32, i32, i64)",
    "declare ptr @fx_alloc_at(ptr, i32, i32, i64)",
    "declare ptr @fx_dest_alloc(ptr, i32, i32, i64)",
    "declare ptr @fx_frame_own(ptr)",
    "declare ptr @fx_frame_alloc(ptr, i32, i32, i64)",
    "declare ptr @fx_frame_alloc_bare(ptr, i32, i32, i64)",
    "declare void @fx_frame_reset(ptr, ptr)",
    s"declare i64 @${Accessors.immPut}(i64, i64, i64, i64)",
    s"@fx_frame_a = external ${Lanes.threadLocal}global { ptr, ptr, ptr }"
  ) ++ Instructions.declarations

  /** The accessors of Rule CM3.7 that take and return slots: each argument but a witness is widened
    * into its slot and the result narrowed out of one ([[Accessors.immPut]], and [[Accessors.openGet]], which
    * is emitted inline).
    */
  private val slotted =
    Map(Accessors.immPut -> List(true, true, true, true), Accessors.openGet -> List(true, false, true, true, true))

  /** A user function's LLVM name, quoted: instance names carry type arguments. */
  private[backend] def user(name: String): String = s"@\"fx_u_$name\""

  private[backend] def llType(t: CType): String =
    t match
      case CType.Int(bits, _)                                                      => s"i$bits"
      case CType.Float(32)                                                         => "float"
      case CType.Float(_)                                                          => "double"
      case CType.Bool                                                              => "i1"
      case CType.Unit                                                              => "i8"
      case CType.Slot(_) | _: CType.Imm                                            => "i64"
      case CType.Boxed | CType.Witness | CType.Table | CType.Position | CType.Hole => "ptr"

  /** `v` as the signed decimal LLVM expects for an `i<bits>` constant (wrapping, slice §7.6). */
  private def twosComplement(v: BigInt, bits: Int): BigInt =
    val m = v.mod(BigInt(1) << bits)
    if m >= (BigInt(1) << (bits - 1)) then m - (BigInt(1) << bits) else m

  /** LLVM's exact hexadecimal form of a floating-point constant. */
  private def hexDouble(d: Double): String = f"0x${java.lang.Double.doubleToRawLongBits(d)}%016X"
