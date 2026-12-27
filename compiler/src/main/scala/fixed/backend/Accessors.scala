package fixed.backend

import scala.collection.mutable

import fixed.ast.Tree
import fixed.backend.Atom.Var
import fixed.backend.Expr.{Let, Ret}
import fixed.core.{SymbolId, Type, render}

/** Width witnesses and accessors (`spec/compilation_model.md` Rules CM3.7, CM4.1): how code that
  * does not know the arguments of an instance of a parameterised type whose layout they decide
  * (`Maybe of A` in a baseline version, [[Immediates.openData]]) holds, builds and reads it.
  *
  * Such a value is a slot ([[CType.Slot]]) named by the instance's witness, a variable `w.of.<n>`
  * that the function computes on entry, once the witnesses it depends on are bound
  * ([[bindWitnesses]]): Rule CM3.5 applied to the witnesses of its fields' types, whose sizes the
  * runtime's `fx_w_size` gives (the width of an immediate, 9 for a reference), the largest variant
  * plus its tag, and `fx_w_fit` picks the immediate of that size or `ref`. The value is then
  * handled through that witness as a value of a type parameter is (`dup`, `drop`, reference map).
  * A constructor becomes a branch on the witness: an immediate's bits built by `fx_imm_put`, or the
  * cell built as before ([[construct]]). A field read becomes `fx_open_get`, which reads either
  * ([[read]]). A `match` reads the tag from whichever the witness says (`EmitLLVM`). The accessors
  * are runtime functions inlined where the runtime is linked as bitcode, not entry points per type.
  *
  * Where values are flat (Rule CM3.9) each such value is a slot whose witness knows the form of the type too
  * (`fx_w_data`), and the runtime builds it (`fx_data_new`) and reads its fields and tag by that form.
  */
private[backend] trait Accessors:
  this: Lower =>

  /** The witness variable of each open instance met, by the instance with its tuples named; and the reverse. */
  private val openWitnesses = mutable.LinkedHashMap.empty[(SymbolId, List[Type]), Var]
  private val openNamed = mutable.HashMap.empty[String, (SymbolId, List[Type])]

  /** The functions [[opened]] has made, which it leaves as they are. */
  private val done = java.util.Collections.newSetFromMap[Fn](java.util.IdentityHashMap())

  /** The witness variable of `t`, an open instance ([[Immediates.openData]]). */
  protected def instanceWitness(t: Type): Var =
    val key = openData(t).getOrElse(sys.error(s"internal: no layout witness for a type not open: $t"))
    openWitnesses.getOrElseUpdate(
      key, {
        val w: Var = Var(s"w.of.${openWitnesses.size + 1}", CType.Witness)
        openNamed(w.name) = key
        w
      }
    )

  /** `vs` with the witnesses that the open-instance witnesses among them are computed from, transitively. */
  protected def openDeps(vs: Set[Var]): Set[Var] =
    Core.fix(vs)(acc => acc ++ acc.filter(v => openNamed.contains(v.name)).flatMap(v => definition(v).freeVars))

  /** `vs` with each open-instance witness that is computed from one of `bound` as what it is computed from: a function
    * lifted out of its creator computes it itself.
    */
  @annotation.tailrec
  final protected def outside(vs: Set[Var], bound: Set[Var]): Set[Var] =
    val (own, others) = vs.partition(v => openNamed.contains(v.name) && openDeps(Set(v)).exists(bound))
    if own.isEmpty then others else outside(others ++ own.flatMap(definition(_).freeVars) -- bound, bound)

  /** The variables `e` uses but does not bind, with each open-instance witness among them replaced
    * by the witnesses it is computed from.
    */
  protected def freeWitnessed(e: Expr): Set[Var] =
    openDeps(e.freeVars).filterNot(v => openNamed.contains(v.name)) -- Core.lets(e).map(_._1)

  /** `f` with its open instances' constructors and field reads through the accessors, and the
    * witnesses of those instances bound. Idempotent.
    */
  protected def opened(f: Fn): Fn =
    if done.contains(f) then f
    else
      val g = f.copy(body = bindWitnesses(f, expand(f.body, Map.empty)))
      val _ = done.add(g)
      g

  /** Whether `t` is the slot of an open instance. */
  protected def isOpen(t: CType): Boolean = openOf(t).isDefined

  /** The instance whose witness is `t`'s, with that witness, if `t` is the slot of an open instance. */
  private def openOf(t: CType): Option[(Var, Instance)] =
    t match
      case CType.Slot(w) => openNamed.get(w).map((d, args) => (Var(w, CType.Witness), Instance(d, args)))
      case _             => None

  /** `e` with each constructor and field read of an open instance through the accessors; `tags`
    * holds the variant each scrutinee is known to be in, inside a `Switch` branch.
    */
  private def expand(e: Expr, tags: Map[String, Int]): Expr =
    e match
      case Let(x, Rhs.Switch(s, cases), b) =>
        val inBranch = (tag: Int) =>
          s match
            case v: Var => tags.updated(v.name, tag)
            case _      => tags
        Let(x, Rhs.Switch(s, cases.map((t, c) => (t, expand(c, inBranch(t))))), expand(b, tags))
      case Let(x, rhs: Rhs.If, b) => Let(x, rhs.mapBranches(expand(_, tags)), expand(b, tags))
      case Let(x, c: Rhs.Con, b) if openOf(x.ctype).isDefined                  => construct(x, c)(expand(b, tags))
      case Let(y, f @ Rhs.Field(o: Var, _, _), b) if openOf(o.ctype).isDefined =>
        read(y, f, tags.get(o.name))(expand(b, tags))
      case Let(x, rhs, b)  => Let(x, rhs, expand(b, tags))
      case Expr.Dup(x, b)  => Expr.Dup(x, expand(b, tags))
      case Expr.Drop(x, b) => Expr.Drop(x, expand(b, tags))
      case Ret(_)          => e

  /** Data type `d` at `args`: its variants' field types, and whether it has a tag byte. */
  private case class Instance(d: SymbolId, args: List[Type]):
    val variants: List[List[Type]] = variantTypes(d, args)
    val tagged: Boolean = variants.sizeIs > 1

  /** The lets of an expression being built, in order, and the fresh variables they bind. */
  final private class Code:
    val lets: mutable.ListBuffer[(Var, Rhs)] = mutable.ListBuffer.empty
    def let(base: String, t: CType, rhs: Rhs): Var =
      val v = fresh(base, t)
      lets += v -> rhs
      v
    def runtime(base: String, t: CType, fn: String, args: Atom*): Var =
      let(base, t, Rhs.Call(fn, args.toList, runtime = true))
    def plus(a: Atom, b: Atom): Atom =
      (a, b) match
        case (Atom.IntC(x, _), Atom.IntC(y, _)) => int(x + y)
        case _                                  => let("at", i64, Rhs.Prim(PrimOp.Add, List(a, b)))

    /** The bytes a value of type `t` takes inside an immediate: constant where `t` is known. */
    def size(t: Type): Atom =
      witnessAtom(t) match
        case Atom.StaticWitness(_) => int(Layout.width(ctype(t, fixed.util.Span.NoSpan)).getOrElse(9))
        case w                     => runtime("sz", i64, "fx_w_size", w)

    /** The bytes the tag of `inst` and fields of types `fs` take. */
    def offset(inst: Instance, fs: List[Type]): Atom = fs.map(size).foldLeft(int(if inst.tagged then 1 else 0))(plus)
    def in(body: Expr): Expr = lets.foldRight(body)((l, acc) => Let(l._1, l._2, acc))

  private val i64 = CType.Int(64, signed = true)
  private def int(n: BigInt): Atom = Atom.IntC(n, i64)

  /** The lets that compute open-instance witness `w` from the witnesses of its fields' types, ending in `Ret(w)`. */
  private def definition(w: Var): Expr =
    val (d, args) = openNamed(w.name)
    val inst = Instance(d, args)
    val code = Code()
    if flat then
      val fields = inst.variants.flatMap(fs => int(fs.size) :: fs.map(witnessAtom))
      Let(w, Rhs.Call(Accessors.instance, int(inst.variants.size) :: fields, runtime = true), Ret(w))
    else closed(w, inst, code)

  private def closed(w: Var, inst: Instance, code: Code): Expr =
    val sizes = inst.variants.map(fs => code.offset(inst, fs))
    val size = sizes.reduce((a, b) => code.runtime("most", i64, "fx_max", a, b))
    code.lets += w -> Rhs.Call("fx_w_fit", List(size), runtime = true)
    code.in(Ret(w))

  /** `x = c`, a constructor of the open instance `x` holds, before `rest`: its bits, each field
    * narrowed to its size at its offset after the tag (Rule CM3.5), if the instance's witness is an
    * immediate's; else the cell.
    */
  private def construct(x: Var, c: Rhs.Con)(rest: Expr): Expr =
    val (Some((w, inst)), Rhs.Con(tag, fs)) = (openOf(x.ctype), c): @unchecked
    if flat then Let(x, Rhs.Call(Accessors.build, w :: int(tag) :: fs, runtime = true), rest)
    else fitted(x, c, w, inst)(rest)

  private def fitted(x: Var, c: Rhs.Con, w: Var, inst: Instance)(rest: Expr): Expr =
    val Rhs.Con(tag, fs) = c
    val test = Code()
    val small =
      test.let("small", CType.Bool, Rhs.Prim(PrimOp.Le, List(test.runtime("sz", i64, "fx_w_size", w), int(8))))
    val bits = Code()
    val start: (Atom, Atom) = (int(if inst.tagged then tag else 0), int(if inst.tagged then 1 else 0))
    val (packed, _) = fs.zip(inst.variants(tag)).foldLeft(start) { case ((acc, at), (f, t)) =>
      val sz = bits.size(t)
      (bits.runtime("bits", i64, Accessors.immPut, acc, f, at, sz), bits.plus(at, sz))
    }
    val imm = bits.let("imm", x.ctype, Rhs.Move(packed))
    val cell = fresh("cell", CType.Boxed)
    types.get(x.name).foreach(types(cell.name) = _)
    spans.get(x.name).foreach(spans(cell.name) = _)
    val boxed = fresh("boxed", x.ctype)
    val built = Let(cell, Rhs.Con(tag, fs), Let(boxed, Rhs.Move(cell), Ret(boxed)))
    test.in(Let(x, Rhs.If(small, bits.in(Ret(imm)), built), rest))

  /** `y = f`, a field read `Field(o, slot)` of the open instance `o` holds, before `rest`: in variant `known` if a
    * `Switch` branch says so, else one whose fields up to `slot` have the types of every other's.
    */
  private def read(y: Var, f: Rhs.Field, known: Option[Int])(rest: Expr): Expr =
    val Rhs.Field(o, slot, _) = f
    val Some((w, inst)) = openOf(o.tpe): @unchecked
    if flat then
      val (tag, i) = Layout.inVariant(slot)
      Let(y, Rhs.Call(Accessors.openGet, List(o, w, int(tag), int(i), int(slot)), runtime = true), rest)
    else
      val having = inst.variants.filter(_.sizeIs > slot)
      val variant = known.map(inst.variants).getOrElse(having.headOption.getOrElse(Nil))
      if known.isEmpty && having.map(_.take(slot + 1)).distinct.sizeIs > 1 then
        report(s"a field read of ${symbols(inst.d).name} whose variant is not known")
      val code = Code()
      val at = code.offset(inst, variant.take(slot))
      val sz = variant.lift(slot).fold(int(8))(code.size)
      code.in(Let(y, Rhs.Call(Accessors.openGet, List(o, w, at, sz, int(slot)), runtime = true), rest))

  /** `body` with the witness of each open instance it uses, and of those they are computed from,
    * bound as soon as what each is computed from is: on entry, or after the lets that load a
    * closure's captures or a table's arguments.
    */
  private def bindWitnesses(f: Fn, body: Expr): Expr =
    val params = f.params
    val binders = params ++ Core.lets(body).map(_._1)
    val bound = binders.map(_.name).toSet
    val used = body.freeVars ++ binders.flatMap(Core.witnessOf)
    val needed = openDeps(used).filter(v => openNamed.contains(v.name) && !bound(v.name))

    /** Each needed witness after those it is computed from. */
    def ordered(todo: List[Var], out: List[Var]): List[Var] =
      todo match
        case Nil     => out
        case v :: vs =>
          if out.contains(v) then ordered(vs, out)
          else
            val deps = definition(v).freeVars.filter(u => openNamed.contains(u.name) && !bound(u.name)).toList
            ordered(vs, ordered(deps, out) :+ v)
    val defs = ordered(needed.toList.sortBy(_.name), Nil).map(v => v -> definition(v))

    def place(e: Expr, pending: List[(Var, Expr)], have: Set[String]): Expr =
      val (ready, waiting) = pending.partition((_, d) => d.freeVars.forall(u => have(u.name)))
      if ready.nonEmpty then
        ready.foldRight(place(e, waiting, have ++ ready.map(_._1.name)))((r, acc) => splice(r._2, acc))
      else if pending.isEmpty then e
      else
        e match
          case Let(x, rhs, b)  => Let(x, rhs, place(b, pending, have + x.name))
          case Expr.Dup(x, b)  => Expr.Dup(x, place(b, pending, have))
          case Expr.Drop(x, b) => Expr.Drop(x, place(b, pending, have))
          case Ret(_)          =>
            val missing = pending.flatMap((_, d) => d.freeVars).filterNot(u => have(u.name)).map(_.name)
            report(
              s"`${f.name}` uses the layout witnesses ${pending.map(_._1.name).mkString(", ")}, computed from ${missing.distinct.mkString(", ")}, which it does not bind"
            )
            e
    place(body, defs, params.map(_.name).toSet)

  /** `defn`, lets ending in `Ret`, followed by `rest`. */
  private def splice(defn: Expr, rest: Expr): Expr =
    defn match
      case Let(x, rhs, b) => Let(x, rhs, splice(b, rest))
      case _              => rest

  /** A list literal: `Cons` cells built from the last element back, ending in the static `Nil`. */
  private[backend] def listOf(elems: List[Atom], listType: Type, t: Tree)(k: K): Expr =
    dataOf(listType) match
      case Some((list, _)) =>
        val cons = symbols.variantsOf(list).indexWhere(_.name == "Cons")
        val nil = fresh("nil", CType.Boxed)
        val cells = elems.foldRight((List.empty[(Var, Rhs)], nil: Atom)) { case (e, (lets, next)) =>
          val cell = fresh("cell", CType.Boxed)
          ((cell, Rhs.Con(cons, List(e, next))) :: lets, cell)
        }
        val (lets, head) = cells
        Expr.Let(
          nil,
          Rhs.Con(symbols.variantsOf(list).indexWhere(_.name == "Nil"), Nil),
          lets.reverse.foldRight(k(head))((l, acc) => Expr.Let(l._1, l._2, acc))
        )
      case None => unsupported(t.span, s"a list literal of type ${symbols.render(listType)}", k)

private[backend] object Accessors:

  /** The accessors of `spec/compilation_model.md` Rule CM3.7 for an instance whose layout its
    * witness decides (the trait): `fx_imm_put(bits, v, at, width)`, a runtime function, stores
    * slot `v` into an immediate's bits, and `fx_open_get(obj, w, at, width, slot)`, which `EmitLLVM`
    * emits inline, reads a field of an immediate or a cell, as `w` says (`slot` a constant). It
    * borrows `obj` as a `Field` read does: reference counting, frame placement and escape analysis
    * treat it as one, demand and ownership analyses as a read whose result is shared.
    */
  val immPut = "fx_imm_put"
  val openGet = "fx_open_get"

  /** Where values are flat: the witness of an instance, from the number of its variants and, for each, the number of its
    * fields and their witnesses; and `fx_data_new(w, tag, fields...)`, which builds a value. A field is then read by
    * `fx_open_get(obj, w, tag, i, slot)`.
    */
  val instance = "fx_w_data"
  val build = "fx_data_new"

  /** A value of unknown size where a cell, or an abort payload, has room for `most` words only: `fits` gives its witness
    * there from its own, `fit(v, w, most)` puts it there, in a cell of its own if it has more, and [[unfit]] reads it, as
    * `fx_open_get` reads a field: `obj` keeps it.
    */
  val fits = "fx_w_fitted"
  val fit = "fx_fit"
  def unfit(obj: Atom, w: Atom, most: Int): Rhs =
    Rhs.Call(openGet, List(obj, w) ++ List(-1, most, 0).map(Atom.IntC(_, CType.Int(64, signed = true))), runtime = true)

  /** The calls the emitter writes with their arguments in slots and, where the result needs one, a place for its words. */
  val placed: Set[String] = Set(openGet, build, fit)

  /** What the result of a call on values of unknown size may be a part of, or hold: the value read ([[openGet]]), the
    * fields built ([[build]]), the value given a cell of its own ([[fit]]).
    */
  object Held:
    def unapply(rhs: Rhs): Option[List[Atom]] =
      rhs match
        case Rhs.Call(`openGet` | `fit`, a :: _, true) => Some(List(a))
        case Rhs.Call(`build`, _ :: _ :: fields, true) => Some(fields)
        case _                                         => None

  /** A field read: of a cell (`Rhs.Field`), or of an open instance ([[openGet]]), with its object and slot. */
  object Read:
    def unapply(rhs: Rhs): Option[(Atom, Int)] =
      rhs match
        case Rhs.Field(o, slot, _)                                           => Some((o, slot))
        case Rhs.Call(`openGet`, List(o, _, _, _, Atom.IntC(slot, _)), true) => Some((o, slot.toInt))
        case _                                                               => None

  /** Whether `f` builds a value whose layout its witness decides, or reads a field of one. */
  def whole(f: String): Boolean = f == build || f == openGet || f == immPut

  /** The runtime functions behind the accessors: pure, so `Memory` treats calls of them as it does arithmetic. */
  val runtime: Set[String] = Set("fx_w_size", "fx_max", "fx_w_fit", immPut, openGet, fits)
