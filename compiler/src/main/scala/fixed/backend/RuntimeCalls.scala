package fixed.backend

/** What each function of the C runtime (`runtime/fixed_rt.c`, `fixed_rt_decimal.h`) does that the `fip` contract
  * counts (Rule MM18.1; the coordinator's queue, item 68): whether it builds a fresh heap value (`fresh`: a string, a
  * table), and whether it releases the counted values it is given (`consumes`: the string operations drop their
  * operands). A function this table does not list is taken to do both, as
  * far as its call can: fresh where it returns a counted value, consuming where it is given one, so that a runtime
  * function added later is refused under `fip` until it is classified (`FipSuite` walks the runtime's exports).
  */
object RuntimeCalls:

  /** Runtime functions that borrow their counted arguments: they neither keep nor release them. */
  def borrows(f: String): Boolean = DiagnosticRuntime.isRuntime(f) || Arrays.borrows(f)

  /** `what` the call builds, if `fresh`, and `by`, the operation as a program writes it. */
  final case class Call(fresh: Boolean, consumes: Boolean, what: String, by: String):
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
    ) ++ Accessors.runtime

  private def builds(what: String, by: String = "") = Call(fresh = true, consumes = false, what, by)
  private def takes(by: String) = Call(fresh = false, consumes = true, "", by)
  private def both(by: String) = Call(fresh = true, consumes = true, "string", by)
  private val neither = Call(fresh = false, consumes = false, "", "")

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
        "fx_str_from_utf8" -> Call(fresh = false, consumes = true, "", "`fromUtf8`"),
        "fx_bytes_empty" -> builds("byte buffer", "`Bytes.empty`"),
        "fx_bytes_cons" -> Call(fresh = true, consumes = true, "byte buffer", "`Bytes.cons`"),
        "fx_bytes_tail" -> Call(fresh = true, consumes = true, "byte buffer", "`Bytes.tail`"),
        "fx_bytes_len" -> takes("`Bytes.length`"),
        "fx_bytes_is_empty" -> takes("`Bytes.head`"),
        "fx_bytes_head" -> takes("`Bytes.head`"),
        "fx_table" -> builds("capability table"),
        "fx_alloc" -> builds("cell"),
        "fx_alloc_at" -> builds("cell"),
        "fx_dest_alloc" -> builds("cell"),
        "fx_str_concat" -> both("`concat`"),
        "fx_str_trim" -> both("`trim`"),
        "fx_str_trim_ascii" -> both("`trimAscii`"),
        "fx_str_eq" -> takes("`==` on strings"),
        "fx_str_cmp" -> takes("the order of strings"),
        "fx_print_line" -> takes("`printLine`"),
        "fx_write_byte" -> neither,
        "fx_parse_int" -> takes("`parse`"),
        "fx_parse_f64" -> takes("`parse`"),
        "fx_parse_f32" -> takes("`parse`"),
        "fx_dec_parse" -> takes("`parse`"),
        "fx_dec_compare" -> takes("the order of decimals"),
        "fx_dec_is_integer" -> takes("a decimal's test for an integer"),
        "fx_suppressed_entry" -> builds("suppressed failure", "`Fail.suppressed()`"),
        "fx_suppressed_effect" -> takes("`effect` of a suppressed failure"),
        "fx_suppressed_is" -> takes("`payload` of a suppressed failure"),
        "fx_suppressed_payload" -> takes("`payload` of a suppressed failure"),
        "fx_array_new" -> builds("array", "`tabulate`"),
        "fx_array_own" -> Call(fresh = true, consumes = true, "array", "`set`"),
        "fx_array_len" -> neither,
        "fx_array_u16le" -> neither,
        "fx_array_f32le" -> neither,
        "fx_array_get_u16le" -> neither,
        "fx_array_get_f32le" -> neither
      ) ++
      Arrays.suffixes.flatMap(s =>
        List(
          s"fx_array_get_$s" -> neither,
          s"fx_array_put_$s" -> neither
        )
      ) ++
      List(
        "fx_hole",
        "fx_fill",
        "fx_lanes",
        "fx_fork",
        "fx_drop_moved",
        "fx_reuse",
        "fx_reuse_excl",
        "fx_reuse_moved",
        "fx_reuse_excl_moved",
        "fx_reuse_open",
        "fx_reuse_excl_open",
        "fx_dup",
        "fx_drop",
        "fx_clone",
        "fx_panic_arith",
        "fx_panic_decode",
        "fx_panic_message",
        "fx_unreachable",
        "fx_frame_alloc",
        "fx_frame_alloc_bare",
        "fx_frame_reset",
        "fx_frame_own",
        "fx_w_size",
        "fx_max",
        "fx_w_fit",
        "fx_imm_put",
        Accessors.openGet,
        "fx_abort",
        "fx_abort_owned",
        "fx_aborting",
        "fx_abort_arith",
        "fx_abort_decode",
        "fx_abort_catch",
        "fx_abort_payload",
        "fx_abort_suspend",
        "fx_abort_resume",
        "fx_abort_rejoin",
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
        "fx_diag_fn_count",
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
      ).map(_ -> neither)

  /** What a call of runtime function `f` with `args`, whose result is `result`, does. */
  def apply(f: String, args: List[Atom], result: CType): Call =
    table.getOrElse(f, Call(result.counted, args.exists(Core.countedVar(_).isDefined), "value", s"`$f`"))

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
