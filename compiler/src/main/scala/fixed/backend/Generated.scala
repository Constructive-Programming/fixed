package fixed.backend

import fixed.backend.Atom.Var
import fixed.core.{SymbolId, Type, render}
import fixed.source.Span
import fixed.typer.Paras.Form
import fixed.typer.Unfolding

/** Members the compiler derives or generates as Core functions: Rule 7.4.a `fold` (through functors
  * per Rule 7.4.a.1) and Rule 7.4.g `para`, Rule 7.4.b `unfold`, Rule 7.4.c `map`, and for list-shaped data
  * `Folding.fold`, `size` and `find`: one baseline version per data type, at its own parameters,
  * and clones at known arguments ([[member]]). The derived `show`, `eq` and `compare` are built at known
  * arguments, and at a data type's own parameters for a table built at run time.
  * Arguments that are type parameters make a polymorphic member with hidden witness parameters
  * ([[hidden]]).
  */
private[backend] trait Generated:
  this: Lower =>

  protected type K = Atom => Expr

  /** A field transform for [[rebuild]]: for a field that changes, how to make its replacement. */
  private type Transform = (Type, Var) => Option[Cleanups.Step]

  /** What the code of a derived member is made with: the place it is for, whether it may leave no holes, as its callback
    * may capture, and the evidence it takes ([[Cleanups.cleanupParams]]), by which it cleans what it has built where a
    * callback aborts.
    */
  final protected case class Making(span: Span, noHoles: Boolean = false, evidence: List[(String, Var)] = Nil):
    val sc: Scope = Scope(Map.empty, Map.empty, Map.empty, evidence = evidence.toMap)
    val params: List[Var] = evidence.map(_._2)

  /** The leading hidden parameters (witnesses and tables) of function `f`; `None` while `f` is a
    * generated member still being built, which has no parameters yet (a function lowered from
    * source has its signature from the start, `Lower.code`).
    */
  protected def hiddenParams(f: String): Option[List[Var]] =
    Option(functionNamed(f).params).filter(_.nonEmpty).map(_.takeWhile(p =>
      p.ctype == CType.Witness || p.ctype == CType.Table
    ))

  /** Rule 7.4.a: `x.fold(onV1, ..., onVn)`, recursive fields folded first; Rule 7.4.a.1: a field
    * `F of ... Self` is mapped through `F`'s derived `map`, so the callback receives `F of ... R`.
    * Linear data folds in two loops ([[foldDown]]). With `para`, Rule 7.4.g: each field `fold`
    * would fold is passed twice: first as it is, then the function that folds it, or what it is folded to ([[Paras]]).
    */
  protected def derivedFold(
      data: SymbolId,
      args: List[Type],
      r: Type,
      span: Span,
      form: Form,
      noHoles: Boolean
  ): String =
    val para = form != Form.Fold
    val name = generatedName(data, args, form.method, shown(r))
    val ws = hidden(args :+ r)
    val making = makingOf(name, List(r), span, noHoles)
    if !para then fusible(name, Fusion.Kind.Fold, data, making)
    if form != Form.Eager then derived(args, name)
    instance(name) {
      val x = typed(fresh("x", ctype(Type.TypeRef(data, args), span)), Type.TypeRef(data, args), span)
      val callbacks = foldCallbacks(data)
      val rt = ctype(r, span)
      if linear(data) && form != Form.Lazy then
        Fn(
          name,
          ws ++ making.params ++ (x :: callbacks),
          rt,
          enterLoop(data, foldDown(Type.TypeRef(data, args), r, span, para), ws ++ (x :: callbacks), rt)
        )
      else
        val recurse =
          recursive(
            data,
            t => Part(t, r, v => bound(Rhs.Call(name, ws ++ making.params ++ (v :: callbacks), runtime = false), rt))
          )
        val branches = perVariant(data, args, x, span) { (tag, loaded) =>
          val declared = declaredFields(data)(tag)
          val folded: Transform =
            if form == Form.Lazy then
              (t, v) =>
                part(declared(loaded.indexWhere(_._2 == v)), t, recurse, making).map(p =>
                  Cleanups.Step(p.out, span, closure(Nil, p.build(v)(Expr.Ret(_)), ctype(p.out, span))(_), quiet = true)
                )
            else fieldTransform(declared, loaded, recurse, making)
          rebuild(loaded, folded, making, keep = para)(as =>
            result(Rhs.CallClosure(callbacks(tag), as), rt)
          )
        }
        Fn(name, ws ++ making.params ++ (x :: callbacks), rt, switch(x, branches, rt))
    }

  /** What derived member `name` at `types` ([[Cleanups.cleanupParams]]) is made with. */
  private def makingOf(name: String, types: List[Type], span: Span, noHoles: Boolean): Making =
    Making(span, noHoles, cleanupParams(name, types))

  /** Let [[Fusion]] read a call of `name` as `kind`, where the member has nothing to clean on an abort; in one for all
    * types, a link may know that it has not ([[LinkFusion]]).
    */
  private def fusible(name: String, kind: Fusion.Kind, data: SymbolId, making: Making): Unit =
    (if making.params.isEmpty then derivedKinds else cleaningKinds) (name) = (kind, data)

  /** A fresh callback parameter per variant of `data`, for its `fold`. */
  private def foldCallbacks(data: SymbolId): List[Var] =
    symbols.variantsOf(data).toList.map(v => fresh(s"on${v.name}", CType.Boxed))

  /** Rule 7.4.a for linear data ([[linear]]) as two loops, so the native stack does not grow with
    * the data. `foldDown(x, callbacks, rev)` moves the cells of `x` onto `rev`, which starts as a
    * fresh cell of the first variant without fields, each rebuilt by `Rhs.Con` with its `Self`
    * field pointing back: the ownership passes reuse a cell after an `rc == 1` test and else
    * allocate one, so from the first shared cell on the value is copied and the original is left
    * unchanged. At the original last cell, a variant without a `Self` field, it applies that
    * variant's callback and hands the result to `foldUp`, which walks the reversed cells from the
    * original last to the first, applying each variant's callback to the value folded so far: the
    * order of the recursive form. Each step is a self call in tail position, which `EmitLLVM`
    * makes a jump.
    *
    * Rule 7.4.g (`para`): a cell's callback also needs its original rest, so the cells are not
    * reversed. `paraDown` pushes each original cell onto a stack of two-field frames (the cell,
    * the frames below), one allocation per cell; the frame's reference keeps the cell, and so its
    * rest, alive until `paraUp` pops it and applies the callback to the cell's fields, its rest as
    * it is and the value folded so far. The original is never written, so sharing does not matter.
    */
  private def foldDown(t: Type.TypeRef, r: Type, span: Span, para: Boolean): String =
    val Type.TypeRef(data, args) = t
    val ws = hidden(args :+ r)
    val rt = ctype(r, span)
    val member = if para then "para" else "fold"
    val (down, up) =
      (generatedName(data, args, s"${member}Down", shown(r)), generatedName(data, args, s"${member}Up", shown(r)))
    if member == "fold" then
      foldLoops ++= List(down, up)
      derived(args, down, up)
    val bottom = emptyTag(data)

    /** A frame's tag differs from that of the empty cell `enterLoop` passes, the bottom of the
      * stack, so `paraUp` can tell them apart; it may equal another variant's tag, which is harmless
      * because frames have no typer type.
      */
    val frameTag = if bottom == 0 then 1 else 0
    val List(cellSlot, belowSlot) = Layout.slots(List(CType.Boxed, CType.Boxed)): @unchecked

    /** The reversed cells are of type `t`; `para`'s stack of frames is of no typer type. */
    def reversed() = if para then fresh("rev", CType.Boxed) else typed(fresh("rev", CType.Boxed), t, span)
    instance(up) {
      val (rev, acc, cbs) = (reversed(), fresh("acc", rt), foldCallbacks(data))

      /** Applies the callback of `cell`'s variant, then continues with the next reversed cell (`fold`)
        * or with the frame below (`para`), read only then: until its callback returns, the frame holds the cell, and so
        * the rest that the callback is given (`spec/memory_management.md` Rule PR5.4.b).
        */
      def step(cell: Var) = perVariant(data, args, cell, span) { (tag, loaded) =>
        val i = recursiveField(data, tag)
        if i < 0 then Expr.Ret(acc)
        else
          val next = fresh("acc", rt)
          val as = loaded.zipWithIndex.flatMap((f, j) =>
            if j != i then List(f._2) else if para then List(f._2, acc) else List(acc)
          )
          val below = if para then fresh("below", CType.Boxed) else loaded(i)._2
          val again = result(Rhs.Call(up, ws ++ (below :: next :: cbs), runtime = false), rt)
          val rest = if para then Expr.Let(below, Rhs.Field(rev, belowSlot), again) else again
          Expr.Let(next, Rhs.CallClosure(cbs(tag), as), rest)
      }
      val body =
        if para then
          val cell = typed(fresh("cell", CType.Boxed), t, span)
          val pop = Expr.Let(cell, Rhs.Field(rev, cellSlot), switch(cell, step(cell), rt))
          switch(rev, List(bottom -> Expr.Ret(acc), frameTag -> pop), rt)
        else switch(rev, step(rev), rt)
      Fn(up, ws ++ (rev :: acc :: cbs), rt, body)
    }
    instance(down) {
      val (x, cbs, rev) = (typed(fresh("x", CType.Boxed), t, span), foldCallbacks(data), reversed())
      val branches = perVariant(data, args, x, span) { (tag, loaded) =>
        val i = recursiveField(data, tag)
        if i < 0 then
          val acc = fresh("acc", rt)
          val start = Rhs.Call(up, ws ++ (rev :: acc :: cbs), runtime = false)
          Expr.Let(acc, Rhs.CallClosure(cbs(tag), loaded.map(_._2)), result(start, rt))
        else
          val cell = if para then fresh("frame", CType.Boxed) else typed(fresh("cell", CType.Boxed), t, span)
          val built = if para then Rhs.Con(frameTag, List(x, rev))
          else Rhs.Con(tag, loaded.zipWithIndex.map((f, j) => if j == i then rev else f._2))
          Expr.Let(cell, built, result(Rhs.Call(down, ws ++ (loaded(i)._2 :: cbs) :+ cell, runtime = false), rt))
      }
      Fn(down, ws ++ (x :: cbs) :+ rev, rt, switch(x, branches, rt))
    }

  /** Rule 7.4.b: `D.unfold(seed, step)`, whose step returns one layer with a seed in each recursive field, also inside
    * the last argument of a data type (`List of S` for `List of Self`); each is unfolded in turn. With a limit (Rule
    * 7.4.i.1), its parameters are `limit, seed, step, end`: at `limit == 0` it returns `end` without a call of `step`,
    * and each layer takes one of the limit. The layer is a separate allocation; at a site [[Fusion]] fuses, neither the
    * layers nor the result are built, and at a tree's `unfold` whose step it inlines, no layer is ([[Fusion.alone]]).
    */
  protected def derivedUnfold(
      data: SymbolId,
      args: List[Type],
      seed: Type,
      how: Unfolding.Layered,
      span: Span,
      noHoles: Boolean
  ): String =
    val (seedType, u64) = (ctype(seed, span), CType.Int(64, signed = false))
    val self = Type.TypeRef(data, args)
    val rt = ctype(self, span)

    /** By type, as `map` is by its new element: its witnesses (`hidden`) follow from the type, not the representation. */
    val at = shown(seed) + (if how.skips then ", skip" else "") + (if how.stops then ", done" else "")
    val member = if how.bounded then "unfoldN" else "unfold"
    val name = generatedName(data, args, if noHoles then s"$member$rec" else member, at)
    val making = makingOf(name, args :+ seed, span, noHoles)
    val ws = hidden(args :+ seed) ++ making.params
    val kind =
      if how.stops then Fusion.Kind.UnfoldDone else if how.bounded then Fusion.Kind.UnfoldN else Fusion.Kind.Unfold
    fusible(name, kind, data, making)
    if how.skips then skipping += name
    if noHoles then holeless += name
    derived(args, name)
    instance(name) {
      val limit = Option.when(how.bounded)(fresh("limit", u64))
      val (s, step) = (fresh("seed", seedType), fresh("step", CType.Boxed))
      val end = Option.when(how.bounded)(typed(fresh("end", rt), self, span))
      val rem = Option.when(how.bounded)(fresh("rem", u64))
      val first = fresh("layer", CType.Boxed)

      /** The arguments at the next `seed`, one of the limit taken. */
      def next(seed: Atom): List[Atom] = ws ++ rem ++ List(seed, step) ++ end
      val recurse = recursive(data, t => Part(seed, t, v => bound(Rhs.Call(name, next(v), runtime = false), rt)))
      def layered(atEnd: => Expr, out: CType, into: Option[Into] = None)(branches: Var => List[(Int, Expr)]): Expr =
        val stepped =
          Cleanups.Step(self, span, k => Expr.Let(first, Rhs.CallClosure(step, List(s)), k(first)))
        val body = (_: Unit) =>
          whileBuilding(List(stepped), data, args, into, making)(as =>
            val layer = as.collectFirst { case v: Var => v }.getOrElse(first)
            switch(layer, branches(layer), out)
          )
        limit.zip(rem).fold(body(()))((lim, r) => depthGuard(lim, r, atEnd, body(()), out))

      /** A branch per variant, the recursive fields of each a seed, and one for each other layer ([[Unfolding]]). */
      def cases(skip: Var => Expr, done: Var => Expr)(body: Branch)(layer: Var): List[(Int, Expr)] =
        val variants = perVariant(data, args, layer, span, Some(seedType), recurse)(body)
        variants ++ Option.when(how.skips)(skipped(data, layer, seedType, skip)) ++
          Option.when(how.stops)(only(doneTag(data), layer, typed(fresh("old", rt), self, span), done))
      val params = ws ++ limit ++ List(s, step) ++ end
      if linear(data) && !noHoles then
        val loopName = generatedName(data, args, s"${member}Loop", at)
        derived(args, loopName)
        val loop = Loop(loopName, params, rem)
        val building = Building(data, args, noLeaf, making, loop)
        inOrderMember(name, building) { into =>
          val again = (x: Var) =>
            into.fold(result(Rhs.Call(name, next(x), runtime = false), CType.Boxed))(loop.next(x, _))
          layered(end.fold(Expr.Ret(Atom.UnitC))(fillEnd(into, _)), CType.Boxed, into)(
            cases(again, fillEnd(into, _))((tag, loaded) => inOrder(building, tag, loaded, into))
          )
        }
      else
        val again = (x: Var) => result(Rhs.Call(name, next(x), runtime = false), rt)
        val body = layered(end.fold(Expr.Ret(Atom.UnitC))(Expr.Ret(_)), rt)(
          cases(again, Expr.Ret(_))(rebuilt(data, recurse, self, making, owned = true))
        )
        Fn(name, params, rt, body)
    }

  /** The branch of `layer` that is the next seed, handed to `on`. */
  protected def skipped(data: SymbolId, layer: Var, seed: CType, on: Var => Expr): (Int, Expr) =
    only(skipTag(data), layer, fresh("next", seed), on)

  /** The branch of `layer` at `tag`, whose one field is handed to `on` as `x`. */
  private def only(tag: Int, layer: Var, x: Var, on: Var => Expr): (Int, Expr) =
    tag -> Expr.Let(x, Layout.read(layer, Layout.fieldsOf(layer.ctype, List(x.ctype), tag, flat).head), on(x))

  /** The tags of the layers that are no variant of `data`: the next seed, and the finished value. */
  protected def skipTag(data: SymbolId): Int = declaredFields(data).size
  protected def doneTag(data: SymbolId): Int = skipTag(data) + 1

  /** Branch on `lim == 0`: return `atZero`, otherwise bind `rem = lim - 1` and run `stepBody`. */
  protected def depthGuard(lim: Var, rem: Var, atZero: => Expr, stepBody: => Expr, out: CType): Expr =
    val u64 = CType.Int(64, signed = false)
    val zero = fresh("done", CType.Bool)
    val run = Expr.Let(rem, Rhs.Prim(PrimOp.Exact(PrimOp.Sub), List(lim, Atom.IntC(1, u64))), stepBody)
    Expr.Let(zero, Rhs.Prim(PrimOp.Eq, List(lim, Atom.IntC(0, u64))), result(Rhs.If(zero, atZero, run), out))

  /** Rule 7.4.c: `x.map(f)` over the rightmost type parameter. Elements and recursive fields are
    * mapped, also inside the last argument of a data type (`List of A`, `List of Self`).
    */
  protected def derivedMap(
      data: SymbolId,
      args: List[Type],
      newElem: Type,
      span: Span,
      noHoles: Boolean
  ): String =
    val name = generatedName(data, args, if noHoles then s"map$rec" else "map", shown(newElem))
    val making = makingOf(name, List(newElem), span, noHoles)
    val ws = hidden(args :+ newElem) ++ making.params
    fusible(name, Fusion.Kind.Map, data, making)
    instance(name) {
      val self = Type.TypeRef(data, args)
      val (x, f) = (typed(fresh("x", ctype(self, span)), self, span), fresh("f", CType.Boxed))
      val elemParam = symbols.typeParamsOf(data).lastOption.map(Type.TypeRef(_, Nil))
      val newSelf = selfType(data, args.dropRight(1) :+ newElem)
      val recurse =
        recursive(
          data,
          t => Part(t, newSelf, v => bound(Rhs.Call(name, ws ++ List(v, f), runtime = false), CType.Boxed))
        )
      val leaf: Leaf = (d, t) =>
        if elemParam.contains(d) then
          Some(Part(t, newElem, v => bound(Rhs.CallClosure(f, List(v)), ctype(newElem, span))))
        else recurse(d, t)
      val outArgs = args.dropRight(1) :+ newElem
      val out = Type.TypeRef(data, outArgs)
      if linear(data) && !noHoles then
        val building = Building(
          data,
          outArgs,
          leaf,
          making,
          Loop(generatedName(data, args, "mapLoop", shown(newElem)), ws ++ List(x, f))
        )
        inOrderMember(name, building) { into =>
          switch(x, perVariant(data, args, x, span)((tag, loaded) => inOrder(building, tag, loaded, into)), CType.Boxed)
        }
      else
        val branches = perVariant(data, args, x, span)(rebuilt(data, leaf, out, making))
        val rt = ctype(out, span)
        Fn(name, ws ++ List(x, f), rt, switch(x, branches, rt))
    }

  /** Whether `data`'s `unfold` and `map` run as a loop ([[inOrder]]): it has a variant without
    * fields and one with a field of type `Self`, each variant's field of type `Self` is its last
    * field (so the elements before it are produced first, as in the recursive form), and no other
    * field mentions `data`. A list is linear; a tree, a rose tree and a snoc list are not.
    */
  protected def linear(data: SymbolId): Boolean =
    val variants = declaredFields(data)
    variants.exists(_.isEmpty) && variants.exists(_.contains(declaredSelf(data))) &&
    variants.forall(fs =>
      fs.dropRight(1).forall(!_.refersTo(data)) &&
        fs.lastOption.forall(f => f == declaredSelf(data) || !f.refersTo(data))
    )

  protected def declaredFields(data: SymbolId): List[List[Type]] =
    structures.getOrElse(data, symbols.declaredFields(data))

  /** Loop `go` of a linear member whose parameters are `params`: the hidden ones, the value it reads
    * (a seed or a list), and its closure.
    */
  final private case class Loop(go: String, params: List[Var], limitNext: Option[Var] = None):

    /** How the loop goes on after a cell ([[inOrder]]): `go(ws, [rem,] rest, closure, [end,] head, hole)`. */
    def next(rest: Var, into: Into): Expr =
      val core = limitNext match
        case Some(rem) => params.dropRight(4) ++ List(rem, rest, params(params.size - 2), params.last)
        case None      => params.dropRight(2) ++ List(rest, params.last)
      result(Rhs.Call(go, core ++ List(into.head, into.hole), runtime = false), CType.Boxed)

  /** Linear member `name`, built in order ([[inOrder]]): its entry, `body(None)`, builds the first
    * cell, and `b.loop`, `body` of the first cell and the hole, each next one.
    */
  private def inOrderMember(name: String, b: Building)(body: Option[Into] => Expr): Fn =
    val Loop(go, params, _) = b.loop
    instance(go) {
      val into = intoParams(b)
      Fn(go, params ++ List(into.head, into.hole), CType.Boxed, body(Some(into)))
    }
    Fn(name, params, CType.Boxed, body(None))

  /** The entry of a linear `fold` of result type `rt`: `go(args, acc)`, the cells built so far
    * starting as the variant without fields.
    */
  private def enterLoop(data: SymbolId, go: String, args: List[Atom], rt: CType): Expr =
    val empty = fresh("empty", CType.Boxed)
    Expr.Let(empty, Rhs.Con(emptyTag(data), Nil), result(Rhs.Call(go, args :+ empty, runtime = false), rt))

  /** The tag of `data`'s first variant without fields. */
  protected def emptyTag(data: SymbolId): Int =
    declaredFields(data).indexWhere(_.isEmpty)

  /** What [[inOrder]] needs to build a cell of linear data `data` at `args`: its fields transformed
    * by `leaf`, and the loop that goes on after a cell with a recursive field.
    */
  final private case class Building(data: SymbolId, args: List[Type], leaf: Leaf, making: Making, loop: Loop)

  /** A list being built in order: its first cell `head`, and `hole`, the recursive field of its last cell. */
  final private case class Into(head: Var, hole: Var)

  /** The parameters `head` and `hole` of a loop that builds linear data in order. */
  private def intoParams(b: Building): Into =
    Into(typed(fresh("head", CType.Boxed), Type.TypeRef(b.data, b.args), b.making.span), fresh("hole", CType.Hole))

  /** Make the values of `steps` ([[inTurn]]) while the list `into`, of `data` at `args`, waits for them: an abort ends it
    * where it is and cleans it.
    */
  private def whileBuilding(
      steps: List[Cleanups.Step],
      data: SymbolId,
      args: List[Type],
      into: Option[Into],
      making: Making
  )(k: List[Atom] => Expr): Expr =
    val built = Type.TypeRef(data, args)
    val held = into.filter(_ => cleanable(built, making.sc))
    def closed(rest: Expr): Expr = held.fold(rest) { i =>
      val end = fresh("end", CType.Boxed)
      aside(after =>
        Expr.Let(end, Rhs.Con(emptyTag(data), Nil), Expr.Let(fresh("u", CType.Unit), Rhs.Fill(i.hole, end), after))
      )(rest)
    }
    inTurn(steps, making.sc, held.map(_.head -> built).toList, closed)(k)

  private def fillEnd(into: Option[Into], value: Atom): Expr =
    into match
      case Some(i) => Expr.Let(fresh("u", CType.Unit), Rhs.Fill(i.hole, value), Expr.Ret(i.head))
      case None    => Expr.Ret(value)

  /** One step of a loop that builds linear data in order (`spec/memory_management.md` §7.1, F6):
    * variant `tag` rebuilt from `loaded` as a new cell, written into the hole of the cell before
    * (`into`; `None` at the entry, where the cell is the first). A recursive field is left a hole
    * and the loop goes on, a self call in tail position (a jump); another variant ends the list,
    * and the first cell is returned.
    */
  private def inOrder(b: Building, tag: Int, loaded: List[(Type, Var)], into: Option[Into]): Expr =
    val Building(data, args, leaf, making, loop) = b
    val rec = recursiveField(data, tag)
    val fields = fieldTransform(declaredFields(data)(tag), loaded, leaf, making)
    val transform: Transform =
      (ft, v) =>
        if rec >= 0 && v == loaded(rec)._2 then
          Some(Cleanups.Step(ft, making.span, placeholder(CType.Boxed), quiet = true))
        else fields(ft, v)
    val steps = loaded.map(transform(_, _))
    whileBuilding(steps.flatten, data, args, into, making) { made =>
      val as = filled(loaded, steps, made)
      val cell = typed(fresh("cell", CType.Boxed), Type.TypeRef(data, args), making.span)
      val head = into.fold(cell)(_.head)
      val linked = (e: Expr) => into.fold(e)(i => Expr.Let(fresh("u", CType.Unit), Rhs.Fill(i.hole, cell), e))
      Expr.Let(
        cell,
        Rhs.Con(tag, as),
        if rec < 0 then linked(Expr.Ret(head))
        else
          val h = fresh("hole", CType.Hole)
          Expr.Let(
            h,
            hole(cell, Layout.placed(as.map(_.tpe), flat)(rec)),
            linked(loop.next(loaded(rec)._2, Into(head, h)))
          )
      )
    }

  /** The index of variant `tag`'s field of type `Self`, or -1. */
  protected def recursiveField(data: SymbolId, tag: Int): Int =
    declaredFields(data)(tag).indexOf(declaredSelf(data))

  private def hole(cell: Atom, at: Layout.Place): Rhs = Rhs.Hole(cell, at._1, at._2)

  /** What a hole holds until it is filled ([[Rhs.Hole]]): `fx_hole()` for a reference, and for each of a flat value's
    * words that is one ([[FlatValues]]); a zero of Core type `t` for any other field.
    */
  private def placeholder(t: CType): K => Expr =
    t match
      case CType.Boxed | _: CType.Flat => bound(Rhs.Call(FlatValues.hole, Nil, runtime = true), t)
      case _                           => _(Core.zero(t))

  /** Variant `tag` of type `t` built node first (`spec/memory_management.md` §7.1, decision 15):
    * each field is a value kept (`Left`) or a builder (`Right`); the cell is allocated with a hole
    * at each built field, and the holes are filled in field order with what each builder binds, so
    * the cell lies before the cells its fields point to.
    */
  protected def nodeFirst(tag: Int, fields: List[Either[Atom, K => Expr]], t: Type): Expr =
    val (data, args) = dataOf(t).getOrElse(sys.error(s"node first of a type that is not data: $t"))
    val types = fieldTypes(data, args, symbols.variantsOf(data).toList(tag).id).map(ctype(_, Span.NoSpan))
    val node = typed(fresh("r", CType.Boxed), t, Span.NoSpan)
    val fills = fields.zip(Layout.placed(types, flat)).foldRight(Expr.Ret(node): Expr) {
      case ((Right(build), at), rest) =>
        build(a => bound(hole(node, at), CType.Hole)(h => Expr.Let(fresh("u", CType.Unit), Rhs.Fill(h, a), rest)))
      case (_, rest) => rest
    }
    def allocate(rest: List[(Either[Atom, K => Expr], CType)], done: List[Atom]): Expr =
      rest match
        case Nil                  => Expr.Let(node, Rhs.Con(tag, done.reverse), fills)
        case (Left(a), _) :: more => allocate(more, a :: done)
        case (_, ct) :: more      => placeholder(ct)(h => allocate(more, h :: done))
    allocate(fields.zip(types), Nil)

  /** Derived member `name` of `data` at `args`, built once by `build` from its name, the hidden
    * parameters of the type parameters the arguments mention, and the type.
    */
  private[backend] def derivedMember(
      data: SymbolId,
      args: List[Type],
      name: String
  )(build: (String, List[Var], Type) => Fn)
      : String =
    val t = Type.TypeRef(data, args)
    val ws = typeParamsIn(t).flatMap(hiddenOf)
    val member = generatedName(data, args, name, ws.map(_.name).mkString(", "))
    instance(member)(build(member, ws, t))

  /** A derived member `name` of two values `a` and `b` of `data` at `args`: for the same variant,
    * `same` of their pairs of fields; for variants `tag` and `other` that differ, `differ`.
    * ponytail: the variants are compared by a switch in a switch, quadratic in their number;
    * compare tags once Core can read one.
    */
  private[backend] def pairwise(data: SymbolId, args: List[Type], name: String, rt: CType)(
      same: List[((Type, Var), (Type, Var))] => Expr,
      differ: (Int, Int) => Expr
  ): String =
    val span = Span.NoSpan
    derivedMember(data, args, name) { (member, ws, t) =>
      val (a, b) = (typed(fresh("a", ctype(t, span)), t, span), typed(fresh("b", ctype(t, span)), t, span))
      val branches = perVariant(data, args, a, span) { (tag, as) =>
        val inner = perVariant(data, args, b, span) { (other, bs) =>
          if other == tag then same(as.zip(bs)) else differ(tag, other)
        }
        switch(b, inner, rt)
      }
      Fn(member, ws ++ List(a, b), rt, switch(a, branches, rt))
    }

  /** `k` given the prelude's `Order` variant `v`. */
  protected def order(v: String)(k: K): Expr =
    val o = fresh("o", orderType)
    Expr.Let(o, Rhs.Con(orderVariants.indexOf(v), Nil), k(o))

  /** The Core type of the prelude's `Order`: an immediate (P6 D17, Rule CM3.5). */
  protected def orderType: CType =
    symbols.prelude.get("Order").fold(CType.Boxed)(o => ctype(Type.TypeRef(o, Nil), Span.NoSpan))

  /** The names of the prelude's `Order` variants, in tag order. */
  protected def orderVariants: List[String] =
    symbols.prelude.get("Order").toList.flatMap(symbols.variantsOf(_).map(_.name))

  /** A part of a field that a generated member rebuilds: its type before and after, and how to
    * rebuild a value of it.
    */
  final protected case class Part(in: Type, out: Type, build: Atom => K => Expr)

  /** The part a generated member rebuilds at a declared type, given that type and its instantiation, if any. */
  protected type Leaf = (Type, Type) => Option[Part]

  /** The [[Leaf]] that rebuilds nothing. */
  private val noLeaf: Leaf = (_, _) => None

  /** The [[Leaf]] of a recursive field (one of declared type `Self`, Rule 7.4.a): `at` its instantiated type. */
  private def recursive(data: SymbolId, at: Type => Part): Leaf =
    (d, t) => Option.when(d == declaredSelf(data))(at(t))

  /** The field transform of a variant's fields `loaded`, of declared types `declared`: each field rebuilt where
    * `leaf` applies, directly or inside a data type ([[part]]).
    */
  private def fieldTransform(declared: List[Type], loaded: List[(Type, Var)], leaf: Leaf, making: Making): Transform =
    (t, v) =>
      part(declared(loaded.indexWhere(_._2 == v)), t, leaf, making).map(p =>
        Cleanups.Step(p.out, making.span, p.build(v), waits = cleanable(p.out, making.sc), takes = Some(v))
      )

  /** What rebuilds a value of declared type `d`, instantiated as `t`: `leaf` where it applies;
    * else, for `F of (..., X)` that a derived member maps through (`Members.through`, which the
    * typer's field types follow) and a part in `X`, `F`'s derived `map` with a closure that rebuilds
    * each `X` (Rule 7.4.a.1 for `fold`); else nothing, and the value is kept, as the typer types it.
    */
  private def part(d: Type, t: Type, leaf: Leaf, making: Making): Option[Part] =
    leaf(d, t).orElse((d, t) match
      case (Type.TypeRef(_, ds), Type.TypeRef(f, ts)) if fixed.typer.Members.through(symbols, d).isDefined =>
        part(ds.last, ts.last, leaf, making).map { e =>
          Part(
            Type.TypeRef(f, ts.init :+ e.in),
            Type.TypeRef(f, ts.init :+ e.out),
            v =>
              k =>
                val param = fresh("e", ctype(e.in, making.span))
                closure(List(param), e.build(param)(Expr.Ret(_)), ctype(e.out, making.span)) { c =>
                  val (map, ws) = member(f, ts.init :+ e.in, Some(e.out))((a, b) =>
                    derivedMap(f, a, b, making.span, making.noHoles)
                  )
                  memberEvidence(map, List(e.out), making.sc, making.span)(evs =>
                    bound(
                      Rhs.Call(map, ws ++ evs ++ List(v, c), runtime = false),
                      ctype(Type.TypeRef(f, ts.init :+ e.out), making.span)
                    )(k)
                  )
                }
          )
        }
      case _ => None)

  /** `Folding.fold(init, f)` on a list-shaped data type: a left fold. Spec §7.4 does not derive it;
    * it is generated, as `size` and `find` below are, because it runs as a loop where the
    * prelude's body recurses ([[Satisfied]]).
    */
  protected def foldLeft(data: SymbolId, args: List[Type], accType: Type, span: Span): String =
    val name = generatedName(data, args, "foldLeft", shown(accType))
    val making = makingOf(name, List(accType), span, noHoles = false)
    val ws = hidden(args :+ accType) ++ making.params
    fusible(name, Fusion.Kind.FoldLeft, data, making)
    derived(args, name)
    val t: Type.TypeRef = Type.TypeRef(data, args)
    instance(name) {
      val rt = ctype(accType, span)
      val (xs, init, f) = (listParam(t, span), fresh("init", rt), fresh("f", CType.Boxed))
      val branches = listBranches(t, xs, span) {
        case None                   => Expr.Ret(init)
        case Some(Cell(elem, rest)) =>
          val acc = fresh("acc", rt)
          Expr.Let(
            acc,
            Rhs.CallClosure(f, List(init, elem)),
            result(Rhs.Call(name, ws ++ List(rest, acc, f), runtime = false), rt)
          )
      }
      Fn(name, ws ++ List(xs, init, f), rt, switch(xs, branches, rt))
    }

  /** The generated `size` of list-shaped data: a loop (`sizeLoop`, a self call in tail position
    * that `EmitLLVM` emits as a jump) that counts the cells into an accumulator.
    */
  protected def listSize(data: SymbolId, args: List[Type], resultType: Type, span: Span): String =
    val name = generatedName(data, args, "size", symbols.render(resultType))
    val ws = hidden(args)
    val rt = ctype(resultType, span)
    val go = generatedName(data, args, "sizeLoop", symbols.render(resultType))
    val t: Type.TypeRef = Type.TypeRef(data, args)
    instance(go) {
      val (xs, acc) = (listParam(t, span), fresh("acc", rt))
      val branches = listBranches(t, xs, span) {
        case None                => Expr.Ret(acc)
        case Some(Cell(_, rest)) =>
          val n = fresh("n", rt)
          Expr.Let(
            n,
            Rhs.Prim(PrimOp.Add, List(acc, Atom.IntC(1, rt))),
            result(Rhs.Call(go, ws ++ List(rest, n), runtime = false), rt)
          )
      }
      Fn(go, ws ++ List(xs, acc), rt, switch(xs, branches, rt))
    }
    instance(name) {
      val xs = listParam(t, span)
      Fn(name, ws :+ xs, rt, result(Rhs.Call(go, ws ++ List(xs, Atom.IntC(0, rt)), runtime = false), rt))
    }

  /** `find(p)`: the first element satisfying `p`, built with the constructors that `optional`'s
    * `some` and `none` map to on the result's representing data type.
    */
  protected def find(t: Type.TypeRef, optional: SymbolId, resultType: Type, span: Span): String =
    val Type.TypeRef(data, args) = t
    val name = generatedName(data, args, "find", symbols.render(resultType))
    val ws = hidden(args)
    instance(name) {
      val (xs, p) = (listParam(t, span), fresh("p", CType.Boxed))
      val tag = (ctor: String) => capVariant(optional, ctor, resultType).getOrElse(0)
      val rt = ctype(resultType, span)
      val none = fresh("none", rt)
      val branches = listBranches(t, xs, span) {
        case None                   => Expr.Let(none, Rhs.Con(tag("none"), Nil), Expr.Ret(none))
        case Some(Cell(elem, rest)) =>
          val (ok, some) = (fresh("ok", CType.Bool), fresh("some", rt))
          val found = Expr.Let(some, Rhs.Con(tag("some"), List(elem)), Expr.Ret(some))
          Expr.Let(
            ok,
            Rhs.CallClosure(p, List(elem)),
            result(
              Rhs.If(ok, found, result(Rhs.Call(name, ws ++ List(rest, p), runtime = false), rt)),
              rt
            )
          )
      }
      Fn(name, ws ++ List(xs, p), rt, switch(xs, branches, rt))
    }

  /** The witness parameter of type parameter `p` (`spec/compilation_model.md` Rule CM4.3). */
  protected def witnessOf(p: SymbolId): Var =
    Var(s"w.${symbols(p).name.filter(_.isLetterOrDigit)}.${p.toInt}", CType.Witness)

  /** The witness parameter of a type parameter: a declared one, [[Generated.R]] or an implicit one. */
  private[backend] def witnessVar(t: Type): Var =
    t match
      case Type.TypeRef(p, _)                            => witnessOf(p)
      case Type.TypeVar(n) if implicitBounds.contains(t) => Var(s"w.is.${-n}", CType.Witness)
      case _                                             => Var("w.R", CType.Witness)

  /** The witness of type `t` where the code being lowered runs: the witness parameter of a type
    * parameter, the witness computed on entry for an open instance ([[Accessors]]), else the static
    * witness of a known type (every value that is not an immediate is on the heap). Pointer or
    * immediate: `t`'s Core type. A scalar and an immediate data value ([[CType.Imm]]) are not
    * counted and get `imm1` to `imm8` by their width, whose `dup` and `drop` do nothing and whose
    * reference-map bit is 0, so baseline code copies the slot's 64 bits; a cell gets `ref`.
    * No value has a row variable for its type: a member built at one is given any witness.
    */
  protected def witnessAtom(t: Type): Atom =
    if isRow(t) then Atom.StaticWitness("imm8")(Some(CType.Imm(8, tagged = false)), Some(t))
    else if isTypeParam(t) then witnessVar(t)
    else if openData(t).isDefined then instanceWitness(t)
    else
      diagnosticWitness(t).getOrElse {
        val c = ctype(t, Span.NoSpan)
        Atom.StaticWitness(
          if flat then sizeName(t) else if c.counted then "ref" else s"imm${Layout.width(c).getOrElse(8)}"
        )(Some(c), Some(t))
      }

  /** The hidden witness parameters of a generated member at `types`: one per type parameter they
    * mention, in order of first occurrence. Empty for a member at concrete types.
    */
  protected def hidden(types: List[Type]): List[Var] = types.flatMap(typeParamsIn).distinct.map(witnessVar)

  /** The type parameters `t` mentions, in order of first occurrence, [[Generated.R]] included. The variable of a
    * function's row is not one: code does the same with a function value whatever its row.
    */
  protected def typeParamsIn(t: Type): List[Type] =
    t match
      case Type.Generic(ps, _, fn)  => typeParamsIn(fn).filterNot(ps.map(Type.TypeRef(_, Nil)).contains)
      case _ if isTypeParam(t)      => List(t)
      case Type.ArrowType(l, r, fx) =>
        (l :: r :: fx.effects.filterNot(isRowVariable).flatMap(_.args)).flatMap(typeParamsIn).distinct
      case _ => t.children.flatMap(typeParamsIn).distinct

  /** Whether `t` mentions no type parameter: the part keys of its values are the same everywhere. */
  def known(t: Type): Boolean = t match
    case Type.PrimType(k) => !Shape.open(k)
    case _                => typeParamsIn(t).isEmpty

  /** Whether `t` is a type parameter: a declared one, [[Generated.R]] or an implicit one. */
  private[backend] def isTypeParam(t: Type): Boolean =
    t match
      case Type.TypeRef(p, _) => symbols(p).kind == fixed.core.SymKind.TypeParam
      case _                  => t == Generated.R || implicitBounds.contains(t)

  /** A row variable stands for no type, so it has no hidden parameter; an effect, or several, is what stands for one. */
  private[backend] def isRow(p: Type): Boolean = p match
    case Type.TypeRef(id, Nil) if isTypeParam(p) => TypeOps.rowVariable(symbols, id)
    case Type.TypeRef(id, _)                     => symbols(id).kind == fixed.core.SymKind.Effect
    case Type.TupleType(entries)                 => entries.exists(isRow)
    case _                                       => false

  /** Generated member `gen(args, r)` of `data`, with the hidden arguments to call it with. Its
    * baseline version is built once, at `data`'s own parameters and `param`, and takes the
    * witness of each of `args` and of `r`, and a `satisfies` body also their tables ([[hiddenArgsOf]]); the
    * clone for known `args` and `r`, if chosen, and an instance where the baseline version cannot be
    * built, are built at `args` and `r` and take the hidden parameters of the type parameters they
    * mention, which the caller has under the same names.
    */
  protected def member(
      data: SymbolId,
      args: List[Type],
      r: Option[Type],
      force: Boolean = false,
      param: Type = Generated.R
  )(
      gen: (List[Type], Type) => String
  ): (String, List[Atom]) =
    lazy val perInstance =
      val f = gen(args, r.getOrElse(Type.UnitType))
      (f, hiddenParams(f).getOrElse(hidden(args ++ r)))
    val own = ownParams(data)
    if own.sizeIs != args.size then
      report(
        s"a generated member of `${symbols(data).name}` at ${args.size} type arguments, where it declares ${own.size}"
      )
      ("", Nil)
    else
      attempt(gen(own, param)) match
        case Right(name) =>
          baselines += name
          (if nonRegular(data) then None else specialised(name, args ++ r, force)) match
            case Some(key) =>
              typeClones(perInstance._1) = (name, key)
              perInstance
            case None if tabled(name, own ++ r.map(_ => param), args ++ r) =>
              (name, hiddenArgsOf(name, own ++ r.map(_ => param), args ++ r))
            case None => perInstance
        case Left(why) =>
          val (name, ws) = perInstance
          if ws.isEmpty && !nonRegular(data) then instances(name) = why else report(why)
          (name, ws)

  private def listParam(t: Type.TypeRef, span: Span): Var = typed(fresh("xs", CType.Boxed), t, span)

  /** A list cell's element and rest. */
  final private case class Cell(elem: Var, rest: Var)

  /** Branches over `xs`, a list-shaped value of type `t`: `cell(Some(Cell(elem, rest)))` for the variant
    * with fields, `cell(None)` for the one without.
    */
  private def listBranches(t: Type.TypeRef, xs: Var, span: Span)(cell: Option[Cell] => Expr): List[(Int, Expr)] =
    val Type.TypeRef(data, args) = t
    val self = selfType(data, args)
    perVariant(data, args, xs, span) { (_, loaded) =>
      val elem = loaded.collectFirst { case (ft, v) if ft != self => v }
      val rest = loaded.collectFirst { case (ft, v) if ft == self => v }
      cell(elem.zip(rest).map(Cell(_, _)))
    }

  /** The variant tag that capability constructor `ctor` maps to on the data type representing `t`. */
  protected def capVariant(cap: SymbolId, ctor: String, t: Type): Option[Int] =
    dataOf(t).flatMap((d, _) =>
      symbols.constructorsOf(cap, ctor).find(_._1 == d).map(c =>
        symbols.variantsOf(d).indexWhere(_.name == c._2)
      )
    )

  /** Rebuild a variant's fields: each `transform`ed field is replaced by what its step makes, in turn ([[inTurn]]) while
    * `waiting` waits; with `keep` (`para`), the original field stays and its rebuilt value follows it.
    */
  private def rebuild(
      loaded: List[(Type, Var)],
      transform: Transform,
      making: Making,
      waiting: List[(Atom, Type)] = Nil,
      keep: Boolean = false
  )(
      finish: List[Atom] => Expr
  ): Expr =
    val steps = loaded.map(transform(_, _))
    inTurn(steps.flatten, making.sc, waiting)(made => finish(filled(loaded, steps, made, keep)))

  /** The fields `loaded`, those with a step of `steps` replaced by the next of `made`, or with `keep` followed by it. */
  private def filled(
      loaded: List[(Type, Var)],
      steps: List[Option[Cleanups.Step]],
      made: List[Atom],
      keep: Boolean = false
  ): List[Atom] =
    val values = made.iterator
    loaded.zip(steps).flatMap {
      case ((_, v), None)    => List(v)
      case ((_, v), Some(_)) => Option.when(keep)(v).toList :+ values.next()
    }

  /** The [[perVariant]] body that rebuilds each variant of `data` as a value of type `t`, its fields
    * rebuilt where `leaf` applies ([[fieldTransform]]). `owned`: the fields are the member's own, which no one else cleans.
    */
  private def rebuilt(
      data: SymbolId,
      leaf: Leaf,
      t: Type,
      making: Making,
      owned: Boolean = false
  ): (Int, List[(Type, Var)]) => Expr =
    (tag, loaded) =>
      val declared = declaredFields(data)(tag)
      val waiting = if !owned then Nil
      else
        loaded.zip(declared).map { case ((ft, v), d) => v -> part(d, ft, leaf, making).fold(ft)(_.in) }
          .filter((_, ft) => cleanable(ft, making.sc))
      construction(tag, loaded, fieldTransform(declared, loaded, leaf, making), t, making, waiting)

  /** Variant `tag` of type `t` rebuilt from `loaded`, its fields transformed; the cell is typed, so
    * that its ownership is keyed by its type (`Versions.construct`). A variant with a recursive field
    * is built node first ([[nodeFirst]]), each transformed field a hole, unless an abort would have to clean one.
    */
  private def construction(
      tag: Int,
      loaded: List[(Type, Var)],
      transform: Transform,
      t: Type,
      making: Making,
      waiting: List[(Atom, Type)]
  ): Expr =
    val built = loaded.map(transform(_, _))
    val recursive = dataOf(t).exists((d, _) => declaredFields(d)(tag).contains(declaredSelf(d)))
    val cleans = waiting.nonEmpty || built.flatten.exists(_.waits)
    if recursive && !making.noHoles && !cleans && ctype(t, Span.NoSpan).boxed && built.exists(_.isDefined) then
      nodeFirst(tag, loaded.zip(built).map((f, b) => b.map(_.make).toRight(f._2)), t)
    else
      rebuild(loaded, (_, v) => built(loaded.indexWhere(_._2 == v)), making, waiting) { as =>
        val res = typed(fresh("r", ctype(t, Span.NoSpan)), t, Span.NoSpan)
        Expr.Let(res, Rhs.Con(tag, as), Expr.Ret(res))
      }

  /** Bind `rhs` and continue with the result: how a [[Part]] or a field transform rebuilds a value. */
  protected def bound(rhs: Rhs, t: CType): K => Expr =
    k => { val y = fresh("y", t); Expr.Let(y, rhs, k(y)) }

  protected def result(rhs: Rhs, rt: CType): Expr =
    val res = fresh("r", rt)
    Expr.Let(res, rhs, Expr.Ret(res))

  private def generatedName(data: SymbolId, args: List[Type], member: String, at: String): String =
    s"${symbols.render(Type.TypeRef(data, args))}.$member[$at]"

  /** Suffix distinguishing a derived member generated without holes (a capturing callback) from the loop form. */
  private val rec = "$rec"

  /** `t` as a generated member's name shows it. */
  protected def shown(t: Type): String = if t == Generated.R then "R" else symbols.render(t)

  /** What a variant's branch does, from its tag and its loaded fields. */
  protected type Branch = (Int, List[(Type, Var)]) => Expr

  /** One `Switch` branch per variant of `data`: `obj`'s fields loaded, then `body(tag, fields)`.
    * Inside an unfold layer, recursive fields hold a seed, of type `seed`, and a field that `leaf` rebuilds in part
    * (`Pair of (u64, Self)`) has what that part takes.
    */
  protected def perVariant(
      data: SymbolId,
      args: List[Type],
      obj: Var,
      span: Span,
      seed: Option[CType] = None,
      leaf: Leaf = noLeaf
  )(
      body: Branch
  ): List[(Int, Expr)] =
    val self = selfType(data, args)
    symbols.variantsOf(data).toList.zipWithIndex.map { (v, tag) =>
      val types = fieldTypes(data, args, v.id)
      val cts = types.zip(symbols.fieldsOf(v.id)).map((t, f) =>
        seed.filter(_ => t == self).getOrElse(ctype(part(f.info, t, leaf, Making(span)).fold(t)(_.in), span))
      )
      val vars = cts.map(fresh("f", _))
      val loads = vars.zip(Layout.fieldsOf(obj.ctype, cts, tag, flat))
      (tag, loads.foldRight(body(tag, types.zip(vars)))((l, acc) => Expr.Let(l._1, Layout.read(obj, l._2), acc)))
    }

  protected def switch(obj: Var, branches: List[(Int, Expr)], rt: CType): Expr =
    val res = fresh("res", rt)
    Expr.Let(res, Rhs.Switch(obj, branches), Expr.Ret(res))

  /** Whether a field of `data` mentions it at other arguments (`M of (B, A)` in `M of (A, B)`): at
    * known arguments it can have the instance's own type, which [[selfType]] cannot tell apart, so
    * `data`'s members are built at its own parameters only.
    */
  private def nonRegular(data: SymbolId): Boolean =
    def other(t: Type): Boolean =
      t match
        case Type.TypeRef(`data`, _) => t != declaredSelf(data)
        case _                       => t.children.exists(other)
    symbols.variantsOf(data).exists(v => symbols.fieldsOf(v.id).exists(f => other(f.info)))

  /** The type parameters of `data`, as types. */
  protected def ownParams(data: SymbolId): List[Type] = symbols.ownArguments(data)

  protected def declaredSelf(data: SymbolId): Type =
    if structures.contains(data) then Type.TypeRef(data, Nil) else fixed.typer.Members.declaredSelf(symbols, data)

  /** `Self` at `args` as the instance's field types show it: the type of a recursive field. */
  private def selfType(data: SymbolId, args: List[Type]): Type =
    symbols.variantsOf(data).iterator.flatMap(v => symbols.fieldsOf(v.id).map(_.info).zip(fieldTypes(data, args, v.id)))
      .collectFirst { case (d, t) if d == declaredSelf(data) => t }.getOrElse(Type.TypeRef(data, args))

  /** Every variant has no fields, or one recursive field and one element field; the packed array has no variants. */
  protected def listShaped(data: SymbolId): Boolean =
    symbols.variantsOf(data).nonEmpty && symbols.variantsOf(data).forall { v =>
      val fs = symbols.fieldsOf(v.id).toList
      fs.isEmpty || (fs.size == 2 && fs.count(_.info == declaredSelf(data)) == 1)
    }

object Generated:

  /** The type parameter of a generated member built once that is the member's own: the result of a
    * `fold`, the new element of a `map`, the seed of an `unfold`. The typer gives none of them a
    * symbol, so this reserved type variable stands for each, and its witness parameter is `w.R`.
    * The variables below it, from -2 down, are the implicit type parameters of baseline versions.
    */
  val R: Type = Type.TypeVar(-1)
