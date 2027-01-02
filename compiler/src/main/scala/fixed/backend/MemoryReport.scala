package fixed.backend

import fixed.ast.Trees
import fixed.source.Span

/** `fixed compile --explain-memory [--format json]` (`spec/memory_management.md` §19): per function,
  * its `fip` contract, each parameter's demand and escape, each allocation's class with its escapes
  * and reasons and where the generated code places it ([[Frames]]; on the heap with `frames` off in the build mode),
  * the calls whose result the callee builds in this function's frame, fork facts,
  * the copies made of it ([[copies]]) and the folds of a fresh producer's structure left unfused,
  * with why ([[Fusion]]);
  * then each `handle`'s kind, each `unfold` that is no loop and each `para` that builds functions. Positions are `line:column`,
  * after `path:` in a library file (the prelude's code).
  * Every function except a clone also gives its baseline size and its
  * clone candidates on both axes, built or not (`spec/compilation_model.md` Rule CM5.8). Last,
  * each data type lowered: `imm1` to `imm8` if it is an immediate of that width, else `cell`, and
  * why (Rule CM3.5).
  */
object MemoryReport:

  /** One reported item: its fields in order, each a value rendered later as text or JSON. */
  private type Fields = List[(String, Value)]

  private enum Value:
    case Str(s: String)
    case Num(n: BigDecimal)
    case Bool(b: Boolean)
    case Arr(vs: List[Value])
    case Obj(fs: Fields)

  /** The copies of function `f` the build made ([[Regions]], [[Lending]], [[Kept]]): each a version of `f` (`h#b[...]`
    * for a region, `F#lend` the borrowing copy of a `fip fn`, `F#kept[...]` the one for sources callers keep), the
    * parameters it borrows and the `fip fn`s whose regions run it (Rule MM18.1.b; the owner's ruling 62-5: B). They
    * are not clones: no budget, no candidates.
    */
  private def copies(built: Regions.Built, f: String): List[Value] =
    built.fns.map(_.name).filter(n => n != f && (Regions.origin(n) == f || Kept.origin(n) == f)).sorted.map { n =>
      val regions = built.members.getOrElse(n, List(n)).flatMap(m =>
        if m.contains("#in[") then Some(m.drop(m.indexOf("#in[") + 4).dropRight(1))
        else Option.when(Consume.lending(m))(m)
      ).distinct.sorted
      Value.Obj(
        List(
          "version" -> Value.Str(n),
          "borrows" -> Value.Arr(built.borrowed.getOrElse(n, Set.empty).toList.sorted.map(i => Value.Num(i))),
          "regions" -> Value.Arr(regions.map(Value.Str(_)))
        )
      )
    }

  /** Each call of a `para` that builds a function for each recursive field of each value it folds, by its variable, and
    * why ([[Generated.derivedFold]]): a callback that [[Steps]] did not find at the call is still a parameter of the
    * code called, `onV` for variant `V`; else a callback keeps the function. Of the functions that `main` reaches,
    * if there is one.
    */
  private def paras(a: Analysed): List[(String, String)] =
    val run = Core.running(a.fns)
    val built = a.fns.filter(_.name.contains(".para[")).map { f =>
      f.name -> (f, Core.lets(f.body).flatMap((x, _) => a.closures.built.get(x.name)).toSet)
    }.toMap.filter((_, made) => made._2.nonEmpty)
    for
      f <- a.fns if run(f.name)
      case (x, Rhs.Call(g, _, false)) <- Core.lets(f.body)
      (para, codes) <- built.get(g) if !codes(Steps.origin(f.name))
    yield
      val unknown = para.params.map(_.name).filter(_.startsWith("on")).map(n => s"`${n.drop(2).takeWhile(_ != '.')}`")
      x.name ->
        (if unknown.isEmpty then "a callback does more with the function of a field than call it"
         else s"the callback for ${unknown.mkString(" and ")} is not known where `para` is called")

  def text(unit: Checked, a: Analysed, mode: Mode = Mode.Default): String = render(model(unit, a, mode), 0)

  def json(unit: Checked, a: Analysed, mode: Mode = Mode.Default): String = toJson(model(unit, a, mode))

  private def model(unit: Checked, a: Analysed, mode: Mode): Value =
    val prepared = Lending(a, mode.frames, loans = mode.loans, frameReuse = mode.frameReuse)
    val placed = prepared.placed
    val (forked, lanes) = (Forks.calls(prepared), Lanes.calls(prepared))
    def where(f: String, x: String) =
      placed.area(f, x) match
        case Some(Frames.Area.Own) =>
          s"Frame($f)${if placed.bare.getOrElse(f, Set.empty)(x) then ", no count word" else ""}"
        case Some(Frames.Area.Dest) => "Dest(result): the area the caller gives, or the heap"
        case None                   => "Heap"
    val renamed = placed.fns.map(f => f.name -> f).toMap
    val place = (sp: Span) =>
      Option.when(sp != Span.NoSpan) {
        val (l, c) = sp.file.getOrElse(unit.source).lineColumn(sp.start)
        sp.file.fold("")(_.path + ":") + s"$l:$c"
      }
    val at = (sp: Span) => Value.Str(place(sp).getOrElse("-"))
    val fork = (loop: String, sp: Span, refused: Option[String], why: String) =>
      Value.Obj(
        List(
          "loop" -> Value.Str(loop),
          "at" -> at(sp),
          "fork" -> Value.Bool(refused.isEmpty),
          "reason" -> Value.Str(refused.getOrElse(why))
        )
      )
    val fns = a.fns.map { f =>
      val demands = a.demands.params.getOrElse(f.instance, Nil)
      val escapes = a.memory.escapes.getOrElse(f.name, Nil)
      val params = f.params.zipWithIndex.map { (p, i) =>
        val n = demands.lift(i).map(n =>
          if Kept.borrows(f.name)(i) || Forks.lane(f.name) then n.shared.copy(root = Demand.Read) else n
        ).getOrElse(Need.zero)
        Value.Obj(
          List(
            "name" -> Value.Str(p.name),
            "demand" -> Value.Str(n.root.show),
            "parts" -> Value.Obj(n.parts.toList.sortBy(_._1).map((k, d) => s"${k._1}#${k._2}" -> Value.Str(d.show))),
            "escape" -> Value.Str(escapes.lift(i).fold("none")(escape))
          )
        )
      }
      val allocations = a.memory.allocations.getOrElse(f.name, Nil).map { x =>
        Value.Obj(
          List(
            "name" -> Value.Str(x.name),
            "at" -> at(x.span),
            "class" -> Value.Str(x.cls.show),
            "placed" -> Value.Str(where(f.name, x.name)),
            "escapes" -> Value.Arr(x.escapes.toList.map(show).sorted.map(Value.Str(_))),
            "reasons" -> Value.Arr(x.reasons.map(Value.Str(_)))
          )
        )
      }
      val forks = a.memory.forks.getOrElse(f.name, Nil).collect {
        case k if !k.tree => fork(k.loop, k.span, Some(k.reason), "")
      } ++
        List(
          forked -> "its calls of itself",
          Forks.lanes(prepared) -> "the lanes of the `par`",
          lanes -> "fills an array; its steps",
          Reductions.calls(prepared) ->
            "adds up what its steps give, by an associative operation, or takes the first of the highest; its steps"
        ).flatMap((sites, what) =>
          sites.getOrElse(f.name, Nil).map(s =>
            val unless =
              s.open.fold("")(why => s"; in order where a type given at run time is a reference, since it then $why")
            val by = s.by.flatMap(x => place(a.spans(x))).fold("")(", at " + _)
            fork(s.loop, a.spans(s.x), s.refused.map(_ + by), s"$what only read what they share, and only abort$unless")
          )
        )
      val frameCalls = renamed.get(f.name).toList.flatMap(g => Core.lets(g.body)).collect {
        case (x, Rhs.Call(g, _, false)) if placed.area(f.name, x.name).contains(Frames.Area.Own) =>
          Value.Obj(List("call" -> Value.Str(g), "into" -> Value.Str(x.name)))
      }
      val unfused = (if f.name == f.instance then a.unfused.getOrElse(f.name, Nil) else Nil).map { (x, why) =>
        Value.Obj(List("at" -> at(a.spans(x)), "reason" -> Value.Str(why)))
      }
      Value.Obj(
        List(
          "function" -> Value.Str(f.name),
          "fip" ->
            Value.Str(a.fips.get(f.name).fold("none")(l => if l == Trees.Fip.Strict then "fip(strict)" else "fip")),
          "params" -> Value.Arr(params),
          "allocations" -> Value.Arr(allocations),
          "frame_calls" -> Value.Arr(frameCalls),
          "forks" -> Value.Arr(forks),
          "copies" -> Value.Arr(copies(prepared.built, f.name)),
          "unfused" -> Value.Arr(unfused)
        ) ++
          (if f.name == f.instance && !a.typeClones.contains(f.name) then
             specialisation(f, a.candidates.getOrElse(f.name, Nil))
           else Nil)
      )
    }
    val handlers = unit.tree.toList.flatMap(Trees.subtrees).collect { case h: Trees.HandleExpr =>
      unit.quantities.flatMap(_.handler(h)).map(k => Value.Obj(List("at" -> at(h.span), "kind" -> Value.Str(kind(k)))))
    }.flatten
    val unfolds = unit.tree.toList.flatMap(Trees.subtrees).collect {
      case Trees.Ascribed(_, b: Trees.Built, called) if b.why.nonEmpty =>
        Value.Obj(
          List("at" -> at(called), "form" -> Value.Str("one call for each level"), "because" -> at(b.span)) :+
            "reason" -> Value.Str(b.why)
        )
    }
    val folded = paras(a).map((x, why) => at(a.spans(x)) -> why).distinct.map((where, why) =>
      Value.Obj(
        List("at" -> where, "form" -> Value.Str("one function for each recursive field"), "reason" -> Value.Str(why))
      )
    )
    val data = a.immediates.map { (name, layout, why) =>
      Value.Obj(List("type" -> Value.Str(name), "layout" -> Value.Str(layout), "why" -> Value.Str(why)))
    }
    Value.Obj(List(
      "functions" -> Value.Arr(fns),
      "handlers" -> Value.Arr(handlers),
      "unfolds" -> Value.Arr(unfolds),
      "paras" -> Value.Arr(folded),
      "data" -> Value.Arr(data)
    ))

  /** Rule CM5.8: the baseline size, the clones built and the candidates not built. A version has
    * as many `let`s as the baseline it was walked from, so `f`'s own body gives the size. A body
    * with no `let` (its only site a witness `drop`) has its score divided by 1 instead of 0.
    */
  private def specialisation(f: Fn, candidates: List[Candidate]): Fields =
    val size = Core.lets(f.body).size
    def item(c: Candidate, last: (String, Value)) =
      val score = BigDecimal(c.removed * c.weight) / size.max(1)
      Value.Obj(
        List(
          "key" -> Value.Str(c.key),
          "removed" -> Value.Num(c.removed),
          "weight" -> Value.Num(c.weight),
          "score" -> Value.Num(score.setScale(4, BigDecimal.RoundingMode.HALF_UP)),
          last
        )
      )
    val (built, rejected) = candidates.partition(_.reason.isEmpty)
    List(
      "baseline_size" -> Value.Num(size),
      "clones" -> Value.Arr(built.map(c => item(c, "charge" -> Value.Num(if c.charged then size else 0)))),
      "candidates" -> Value.Arr(rejected.map(c => item(c, "reason" -> Value.Str(c.reason))))
    )

  private def kind(k: fixed.qtt.HandlerKind): String =
    k match
      case fixed.qtt.HandlerKind.TailResumptive    => "tail-resumptive"
      case fixed.qtt.HandlerKind.Abortive          => "abortive"
      case fixed.qtt.HandlerKind.CapturingLocal    => "capturing, local"
      case fixed.qtt.HandlerKind.CapturingEscaping => "capturing, escaping"

  private def escape(e: ParamEscape): String =
    e match
      case ParamEscape.None       => "none"
      case ParamEscape.IntoResult => "into-result"
      case ParamEscape.Unbounded  => "unbounded"

  private def show(e: Escape): String =
    e match
      case Escape.Result       => "result"
      case Escape.Field(b)     => s"field($b)"
      case Escape.Closure(c)   => s"closure($c)"
      case Escape.Carried(l)   => s"carried($l)"
      case Escape.Filled(h)    => s"filled($h)"
      case Escape.Unbounded(_) => "unbounded"

  /** Indented text: an object's fields one per line, an array's items as `-` entries. */
  private def render(v: Value, depth: Int): String =
    val pad = "  " * depth
    v match
      case Value.Obj(fs) =>
        fs.map {
          case (k, Value.Arr(Nil))                         => s"$pad$k: -"
          case (k, Value.Obj(Nil))                         => s"$pad$k: -"
          case (k, nested @ (_: Value.Arr | _: Value.Obj)) => s"$pad$k:\n${render(nested, depth + 1)}"
          case (k, leaf)                                   => s"$pad$k: ${render(leaf, 0)}"
        }.mkString("\n")
      case Value.Arr(vs) =>
        vs.map {
          case x @ (_: Value.Arr | _: Value.Obj) => s"$pad-\n${render(x, depth + 1)}"
          case leaf                              => s"$pad- ${render(leaf, 0)}"
        }.mkString("\n")
      case Value.Str(s)  => s
      case Value.Num(n)  => n.bigDecimal.stripTrailingZeros.toPlainString
      case Value.Bool(b) => if b then "yes" else "no"

  private def toJson(v: Value): String =
    v match
      case Value.Obj(fs) => fs.map((k, x) => s"${quote(k)}:${toJson(x)}").mkString("{", ",", "}")
      case Value.Arr(vs) => vs.map(toJson).mkString("[", ",", "]")
      case Value.Str(s)  => quote(s)
      case Value.Num(n)  => n.bigDecimal.stripTrailingZeros.toPlainString
      case Value.Bool(b) => b.toString

  private def quote(s: String): String =
    val escaped = s.flatMap {
      case '"'          => "\\\""
      case '\\'         => "\\\\"
      case '\n'         => "\\n"
      case c if c < ' ' => f"\\u${c.toInt}%04x"
      case c            => c.toString
    }
    s"\"$escaped\""
