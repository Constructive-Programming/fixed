package fixed.backend

/** The signature of each function of the C runtime (`runtime/fixed_rt.c`, `fixed_rt_decimal.h`, `fixed_rt_size.h`): which of its arguments
  * it takes over (`owns`), and whether it builds a fresh heap value (`fresh`: a string, a table). It borrows every other
  * argument (`spec/memory_management.md` Rule PR8.2.b), as a compiled function borrows what it only reads: it neither
  * keeps nor releases it, and the caller releases it after its last use. One it owns has a reason: the result may be that
  * argument, or a part of it, or its memory is reused. A function this table does not list owns all it is given and
  * builds what it returns, so that a runtime function added later is refused under `fip` until it has a signature
  * (`FipSuite` walks the runtime's exports).
  */
object RuntimeCalls:

  /** `what` the call builds, if `fresh`; the arguments it `owns`; and `by`, the operation as a program writes it. */
  final case class Call(fresh: Boolean, owns: Set[Int], what: String, by: String):
    /** The value it builds, as a message names it. */
    def built: String = if by.isEmpty then s"a $what" else s"a $what with $by"

  /** The runtime functions with no effect and no shared state; any other, a new one included, is impure. */
  val pure: Set[String] =
    Set(
      "fx_show_bool",
      "fx_show_char",
      "fx_show_f64",
      "fx_show_i64",
      "fx_show_u64",
      "fx_str_cmp",
      "fx_str_concat",
      "fx_str_eq",
      "fx_bytes_empty",
      "fx_bytes_cons",
      "fx_bytes_tail",
      "fx_bytes_len",
      "fx_bytes_is_empty",
      "fx_bytes_head"
    ) ++ Accessors.runtime ++ Variants.operations

  private def builds(what: String, by: String = "", owns: Set[Int] = Set.empty) = Call(fresh = true, owns, what, by)
  private def reads(by: String = "") = Call(fresh = false, Set.empty, "", by)
  private def takes(argument: Int, by: String = "") = Call(fresh = false, Set(argument), "", by)

  /** The runtime's functions, by what their calls do. A cell's own allocation, reuse and count operations, and the
    * frame's, are the code generator's and [[Rc]]'s, which the two halves of the check read where they are made.
    */
  val table: Map[String, Call] =
    List("fx_show_i64", "fx_show_u64", "fx_show_bool", "fx_show_f64", "fx_show_char", "fx_dec_show")
      .map(_ -> builds("string", "`show`")).toMap ++
      Map(
        "fx_read_line" -> builds("string", "`readLine`"),
        "fx_read_bytes" -> builds("byte buffer", "`readBytes`"),
        "fx_read_all" -> builds("byte buffer", "`readAll`"),
        "fx_str_from_utf8" -> takes(1, "`fromUtf8`"),
        "fx_bytes_empty" -> builds("byte buffer", "`Bytes.empty`"),
        "fx_bytes_cons" -> builds("byte buffer", "`Bytes.cons`"),
        "fx_bytes_tail" -> builds("byte buffer", "`Bytes.tail`"),
        "fx_bytes_len" -> reads("`Bytes.length`"),
        "fx_bytes_is_empty" -> reads("`Bytes.head`"),
        "fx_bytes_head" -> reads("`Bytes.head`"),
        "fx_table" -> builds("capability table"),
        "fx_alloc" -> builds("cell"),
        "fx_alloc_at" -> builds("cell"),
        "fx_alloc_fit" -> builds("cell"),
        "fx_dest_alloc" -> builds("cell"),
        "fx_str_concat" -> builds("string", "`concat`"),
        "fx_str_trim" -> builds("string", "`trim`", Set(0)),
        "fx_str_trim_ascii" -> builds("string", "`trimAscii`", Set(0)),
        "fx_str_eq" -> reads("`==` on strings"),
        "fx_str_cmp" -> reads("the order of strings"),
        "fx_print_line" -> reads("`printLine`"),
        "fx_write_byte" -> reads(),
        "fx_parse_int" -> reads("`parse`"),
        "fx_parse_f64" -> reads("`parse`"),
        "fx_parse_f32" -> reads("`parse`"),
        "fx_dec_parse" -> reads("`parse`"),
        "fx_dec_compare" -> reads("the order of decimals"),
        "fx_dec_is_integer" -> reads("a decimal's test for an integer"),
        "fx_suppressed_entry" -> builds("suppressed failure", "`Fail.suppressed()`"),
        "fx_suppressed_effect" -> reads("`effect` of a suppressed failure"),
        "fx_suppressed_is" -> reads("`payload` of a suppressed failure"),
        "fx_suppressed_payload" -> reads("`payload` of a suppressed failure"),
        "fx_array_new" -> builds("array", "`tabulate`"),
        Arrays.Own -> builds("array", "`set`", Set(0)),
        Arrays.Alone -> builds("array", "`set`", Set(0)),
        "fx_array_len" -> reads(),
        "fx_array_u16le" -> reads(),
        "fx_array_f32le" -> reads(),
        "fx_ev_get" -> builds("handler clause"),
        "fx_ev_snapshot" -> builds("evidence snapshot"),
        "fx_ev_restore" -> reads(),
        "fx_prompt_next" -> reads(),
        "fx_yield_start" -> takes(1),
        "fx_yield_start_op" -> reads(),
        "fx_yield_op" -> reads(),
        "fx_yield_arg" -> reads(),
        "fx_yield_put" -> takes(0),
        "fx_yield_take" -> builds("continuation"),
        "fx_yield_clause" -> builds("handler clause"),
        "fx_yielding" -> reads(),
        "fx_yield_catch" -> reads(),
        "fx_kframe_mark" -> reads(),
        "fx_kframe_alloc" -> takes(0, "a continuation frame"),
        "fx_kframe_reset" -> reads(),
        "fx_array_get_u16le" -> reads(),
        "fx_array_get_f32le" -> reads()
      ) ++
      Arrays.suffixes.flatMap(s =>
        List(
          s"fx_array_get_$s" -> reads(),
          s"fx_array_put_$s" -> reads()
        )
      ) ++
      List(
        "fx_drop_moved",
        "fx_reuse",
        "fx_reuse_excl",
        "fx_reuse_moved",
        "fx_reuse_excl_moved",
        "fx_reuse_open",
        "fx_reuse_excl_open",
        "fx_drop",
        "fx_clone",
        "fx_panic_message"
      ).map(_ -> takes(0)) ++
      List("fx_ev_put" -> takes(2), "fx_ev_leave" -> takes(0)) ++
      Map(
        FlatValues.join -> Call(fresh = false, (0 until Size.most).toSet, "", ""),
        FlatValues.word -> reads(),
        "fx_slot_fit" -> builds("value", owns = Set(0))
      ) ++
      Variants.operations.map(_ -> reads()) ++
      Map(
        Accessors.build -> builds("value", owns = (2 to 1024).toSet),
        Accessors.fit -> builds("cell", owns = Set(0))
      ) ++
      List("fx_fill", "fx_abort", "fx_abort_owned", Accessors.immPut).map(_ -> takes(1)) ++
      List(
        "fx_hole",
        "fx_lanes",
        "fx_fork",
        "fx_dup",
        "fx_panic_arith",
        "fx_panic_decode",
        "fx_unreachable",
        "fx_frame_alloc",
        "fx_frame_alloc_bare",
        "fx_frame_reset",
        "fx_frame_own",
        "fx_w_size",
        "fx_max",
        "fx_u64_to_f64",
        "fx_u64_to_f32",
        "fx_f64_to_u64",
        "fx_f32_to_u64",
        "fx_w_fit",
        Accessors.instance,
        Accessors.fits,
        Accessors.openGet,
        "fx_slot_load",
        "fx_slot_store",
        "fx_slot_copy",
        "fx_slot_dup",
        "fx_slot_drop",
        "fx_unfit",
        "fx_data_get",
        "fx_data_tag",
        "fx_imm_keep",
        "fx_imm_copy",
        "fx_many_dup",
        "fx_many_drop",
        "fx_many_copy",
        "fx_aborting",
        "fx_abort_arith",
        "fx_abort_decode",
        "fx_abort_catch",
        "fx_abort_payload",
        "fx_abort_suspend",
        "fx_abort_resume",
        "fx_abort_rejoin",
        "fx_ev_now",
        "fx_ev_enter",
        "fx_ev_rest",
        "fx_abort_caught_depth",
        "fx_abort_caught_end",
        "fx_abort_suppressed_count",
        "fx_abort_suppressed_effect",
        "fx_abort_suppressed_payload",
        "fx_abort_suppressed_witness",
        "fx_abort_obligations",
        "fx_obligation_more",
        "fx_obligation_is",
        "fx_obligation_take",
        "fx_obligation_drop",
        "fx_obligation_orphan",
        "fx_ref_dup",
        "fx_ref_drop",
        "fx_ref_copy",
        "fx_panic_begin",
        "fx_panic_end",
        "fx_diag_text",
        "fx_diag_string",
        "fx_diag_int",
        "fx_diag_bool",
        "fx_diag_char",
        "fx_diag_f64",
        "fx_diag_raw",
        "fx_diag_witness",
        "fx_diag_closure",
        "fx_parse_ok",
        "fx_parse_out_of_range",
        "fx_dec_push",
        "fx_dec_load_int",
        "fx_dec_load_split",
        "fx_dec_load_large",
        "fx_dec_kind",
        "fx_dec_value",
        "fx_dec_exponent",
        "fx_dec_negative",
        "fx_dec_count",
        "fx_dec_digit"
      ).map(_ -> reads())

  /** What a call of runtime function `f` with `args`, whose result is `result`, does. */
  def apply(f: String, args: List[Atom], result: CType): Call =
    table.getOrElse(f, Call(result.counted, args.indices.toSet, "value", s"`$f`"))

  /** Whether runtime function `f` only borrows its argument `i`. */
  def lent(f: String)(i: Int): Boolean = table.get(f).exists(!_.owns(i))

  /** The arguments `as` of a call of runtime function `f`: those it borrows, and those it takes over. */
  def args(f: String, as: List[Atom]): (List[Atom], List[Atom]) = split(as, lent(f))

  /** The arguments `as` of a call: those it borrows, as `lent` says, and those it takes over. */
  def split(as: List[Atom], lent: Int => Boolean): (List[Atom], List[Atom]) =
    val (borrowed, owned) = as.zipWithIndex.partition((_, i) => lent(i))
    (borrowed.map(_._1), owned.map(_._1))

/** Per function, the variables that always hold a string literal, a static value (Rule PR3.2.a), whose release by
  * the runtime ([[RuntimeCalls]]) counts nothing: one bound to a literal, to such a variable, to a branch whose every
  * result is one, or to the result of a function that always returns one (the derived `show` of an enumeration).
  */
object StaticStrings:

  def apply(fns: List[Fn]): Map[String, Set[String]] =
    Core.fix((Set.empty[String], Map.empty[String, Set[String]])) { (returning, _) =>
      val next = fns.map(f => f.name -> holding(f, returning)).toMap
      val all = fns.collect { case f if FipHeap.tails(f.body).forall(static(next(f.name))) => f.name }.toSet
      (all, next)
    }._2

  private def static(vars: Set[String])(a: Atom): Boolean =
    a match
      case _: Atom.StrC => true
      case v: Atom.Var  => vars(v.name)
      case _            => false

  /** The variables of `f` that always hold a literal, given the functions `returning` that always return one. */
  private def holding(f: Fn, returning: Set[String]): Set[String] =
    val lets = Core.lets(f.body)
    Core.fix(Set.empty[String]) { vars =>
      lets.collect {
        case (x, Rhs.Move(a)) if static(vars)(a)        => x.name
        case (x, Rhs.Call(g, _, false)) if returning(g) => x.name
        case (x, b @ (_: Rhs.If | _: Rhs.Switch)) if Core.branches(b).flatMap(FipHeap.tails).forall(static(vars)) =>
          x.name
      }.toSet
    }
