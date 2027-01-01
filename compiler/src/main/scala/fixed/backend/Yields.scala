package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.*

/** Yield-bubbling (`spec/effects.md` §7; `formal/Fixed/Continuation.lean`): splits each non-tail
  * potentially yielding call, `handle` subject catch and branch into continuation frames, so that
  * a capturing handler clause resumes its continuation any number of times. A program with no
  * `fx_yield_start` is returned unchanged (zero-overhead guarantee).
  */
object Yields:

  /** The tag of the empty continuation sentinel: `Con(doneTag, Nil)`, a static cell. */
  val doneTag: Int = 0

  /** The flag that says a call returned because it yields. */
  val yielding: Rhs = Rhs.Call("fx_yielding", Nil, runtime = true)

  /** The generated resume dispatcher function. */
  val resume: String = "fx.resume"

  /** The concrete dispatcher of monomorphic site `site`, returning the handler's subject type. */
  def dispatcherName(site: Int): String = s"$resume.$site"

  /** A stable spelling of a concrete Core type for a dispatcher's name. */
  def typeKey(t: CType): String = ClosureLink.kinds(Nil, t)

  /** A concrete non-slot, non-Words value type, which a monomorphic dispatcher can pass directly. */
  def simpleConcrete(t: CType): Boolean = t match
    case CType.Int(_, _) | CType.Bool | CType.Float(_) | CType.Unit | CType.Boxed | _: CType.Imm => true
    case _                                                                                       => false

  /** `fns` with every yielding function split, the frame functions and `fx.resume` appended. In a package
    * (`isPackage`), every closure call and imported call may yield, and continuation frames are closures of the
    * link's closure tags (`ClosureLink`) rather than numbered tags of one module's dispatcher. */
  final private case class YieldCtx(pkg: Boolean, closures: Set[String], tables: Set[String]):
    def closure(c: Atom): Boolean = c match
      case v: Var => closures(v.name)
      case _      => false
    def table(t: Atom): Boolean = t match
      case v: Var => tables(v.name)
      case _      => false
    def call(rhs: Rhs): Option[Boolean] = rhs match
      case Rhs.CallClosure(c, _, _)  => Some(pkg && closure(c))
      case Rhs.CallTable(t, _, _, _) => Some(pkg || table(t))
      case Rhs.Call(f, _, true)      => Some(pkg && Exports.imported(f))
      case _                         => None

  /** Only the functions `running` have frames: `fx.resume` calls the code of each frame, so one of a function that
    * never runs would make that code run as far as a later pass can tell (`E113`).
    */
  def apply(
      fns: List[Fn],
      isPackage: Boolean = false,
      sites: Map[String, YieldSite] = Map.empty,
      closures: Set[String] = Set.empty,
      tables: Set[String] = Set.empty,
      flat: Boolean = true,
      running: String => Boolean = _ => true
  ): List[Fn] =
    val propagated = if isPackage then propagateClosures(fns, closures) else closures
    val ctx = YieldCtx(isPackage, propagated, tables)
    val (run, idle) = fns.partition(f => isPackage || running(f.name))
    if !hasYields(fns, ctx) then fns else Rewriter(run, idle, isPackage, sites, propagated, tables, flat).run()

  /** In a package, close the marked closure variables under `Move` aliases and positional forwarding through direct
    * calls and handler-subject catches, so a renamed or forwarded marker can never drop a capturing call.
    */
  private def propagateClosures(fns: List[Fn], initial: Set[String]): Set[String] =
    if initial.isEmpty then initial
    else
      val byName = fns.map(f => f.name -> f).toMap
      def forwarded(g: String, args: List[Atom]): List[(String, String)] =
        byName.get(g).toList.flatMap(callee =>
          args.zip(callee.params).collect { case (v: Var, p) => v.name -> p.name }
        )
      val edges = fns.flatMap { fn =>
        Core.lets(fn.body).flatMap {
          case (x, Rhs.Move(v: Var))         => List(v.name -> x.name)
          case (_, Rhs.Call(g, args, false)) => forwarded(g, args)
          case (_, Rhs.Catch(g, args))       => forwarded(g, args)
          case _                             => Nil
        }
      }
      Core.fix(initial)(s => s ++ edges.collect { case (from, to) if s(from) => to })

  private def potentialYield(rhs: Rhs, ctx: YieldCtx): Boolean = ctx.call(rhs) match
    case Some(yes) => yes
    case None      =>
      rhs match
        case Rhs.If(_, t, f)      => potentialExpr(t, ctx) || potentialExpr(f, ctx)
        case Rhs.Switch(_, cases) => cases.exists((_, c) => potentialExpr(c, ctx))
        case _                    => false

  private def potentialExpr(e: Expr, ctx: YieldCtx): Boolean = e match
    case Let(_, rhs, b) => potentialYield(rhs, ctx) || potentialExpr(b, ctx)
    case Dup(_, b)      => potentialExpr(b, ctx)
    case Drop(_, b)     => potentialExpr(b, ctx)
    case Ret(_)         => false

  private def hasYields(fns: List[Fn], ctx: YieldCtx): Boolean =
    fns.exists { fn =>
      Core.lets(fn.body).exists {
        case (_, call: Rhs.Call) =>
          call.runtime && (call.fn == "fx_yield_start" || call.fn == "fx_yield_start_op")
        case (_, rhs) => ctx.pkg && potentialYield(rhs, ctx)
      }
    }

  private def nonYielding(fns: List[Fn], ctx: YieldCtx): Set[String] =
    val code = fns.map(fn => fn.name -> Core.lets(fn.body)).toMap
    def leaves(rhs: Rhs, s: Set[String]): Boolean = rhs match
      case Rhs.Call(f, _, true) if f == "fx_yield_start" || f == "fx_yield_start_op" => true
      case Rhs.Call(f, _, false)                                                     => !s(f)
      case Rhs.CallClosure(c, _, _)                                                  =>
        !ctx.pkg || ctx.closure(c)
      case Rhs.Catch(f, _) => !s(f)
      case _               => ctx.call(rhs).getOrElse(false)
    def proved(s: Set[String]) = s.filter(f => !code(f).exists((_, r) => leaves(r, s)))
    Core.fix(code.keySet)(proved)

  /** The functions of a program that may yield; none if no operation captures. */
  def yieldingFunctions(fns: List[Fn], sites: Map[String, YieldSite], tables: Set[String]): Set[String] =
    if !hasYields(fns, YieldCtx(false, Set.empty, Set.empty)) then Set.empty
    else Rewriter(fns, Nil, false, sites, Set.empty, tables, true).yieldingFunctions

  sealed private trait SlotTree
  final private case class Leaf(index: Int, ctype: CType) extends SlotTree
  final private case class Node(children: List[SlotTree]) extends SlotTree

  final private class Rewriter(
      original: List[Fn],
      idle: List[Fn],
      isPackage: Boolean,
      sites: Map[String, YieldSite],
      yieldClosures: Set[String],
      yieldTables: Set[String],
      flat: Boolean
  ):
    private val AllSites = -1
    private def closureYields(c: Atom): Boolean =
      if isPackage then
        c match
          case v: Var => yieldClosures(v.name)
          case _      => false
      else true
    private def tableYields(t: Atom): Boolean =
      val ctx = YieldCtx(isPackage, yieldClosures, yieldTables)
      isPackage || ctx.table(t)
    private val siteOfPrompt: Map[String, Int] =
      if isPackage then Map.empty
      else if sites.nonEmpty then sites.map((prompt, site) => prompt -> site.id)
      else
        val found = scala.collection.mutable.LinkedHashMap.empty[String, Int]
        original.foreach(f =>
          Core.lets(f.body).foreach {
            case (pid, Rhs.Call("fx_prompt_next", Nil, true)) => found.getOrElseUpdate(pid.name, found.size + 1)
            case _                                            => ()
          }
        )
        found.toMap

    private def isResumeCall(f: String): Boolean = f == resume || f.startsWith(resume + ".")

    /** The handler site whose after-body contains `fx_yield_catch` for a prompt, if any. */
    private def capturingSite(e: Expr): Option[Int] =
      def go(e: Expr): Option[Int] = e match
        case Let(_, rhs, b) =>
          val here = rhs match
            case Rhs.Call("fx_yield_catch", List(v: Var), true) => siteOfPrompt.get(v.name)
            case _                                              => None
          here
            .orElse(Core.branches(rhs).iterator.flatMap(go).nextOption())
            .orElse(go(b))
        case Dup(_, b)  => go(b)
        case Drop(_, b) => go(b)
        case Ret(_)     => None
      if isPackage then None else go(e)

    /** The subject functions of each handler site: every non-`fx.resume` `Catch` of a driver whose after-body catches
      * that site (including the copies that versioning later chooses between). */
    private lazy val subjectsOfSite: Map[Int, Set[String]] =
      val found = scala.collection.mutable.HashMap.empty[Int, Set[String]]
      def scan(e: Expr): Unit = e match
        case Let(_, rhs @ Rhs.Catch(f, _), b) =>
          capturingSite(b).foreach(s => if !isResumeCall(f) then found(s) = found.getOrElse(s, Set.empty) + f)
          Core.branches(rhs).foreach(scan)
          scan(b)
        case Let(_, rhs, b) =>
          Core.branches(rhs).foreach(scan)
          scan(b)
        case Dup(_, b)  => scan(b)
        case Drop(_, b) => scan(b)
        case Ret(_)     => ()
      original.foreach(f => scan(f.body))
      found.toMap

    /** The sites whose yields escape each function (`AllSites` for an unknown call), by a least fixed point. */
    private val escaping: Map[String, Set[Int]] =
      if isPackage then Map.empty
      else
        def rhsEsc(rhs: Rhs, body: Expr, esc: Map[String, Set[Int]]): Set[Int] = rhs match
          case Rhs.If(_, t, f)   => escapesOf(t, esc) ++ escapesOf(f, esc)
          case Rhs.Switch(_, cs) => cs.flatMap((_, c) => escapesOf(c, esc)).toSet
          case Rhs.Catch(f, _)   =>
            capturingSite(body) match
              case Some(s) =>
                val base =
                  if isResumeCall(f) then subjectEsc(s, esc)
                  else esc.getOrElse(f, Set(AllSites))
                base - s
              case None => esc.getOrElse(f, Set(AllSites))
          case Rhs.Call(f, as, true) if f == "fx_yield_start" || f == "fx_yield_start_op" =>
            as.headOption.collect { case v: Var => siteOfPrompt.get(v.name) }.flatten match
              case Some(s) => Set(s)
              case None    => Set(AllSites)
          case Rhs.Call(f, _, runtime) =>
            if runtime then if Exports.imported(f) then Set(AllSites) else Set.empty
            else esc.getOrElse(f, Set(AllSites))
          case Rhs.CallClosure(_, _, _)  => Set(AllSites)
          case Rhs.CallTable(t, _, _, _) => if tableYields(t) then Set(AllSites) else Set.empty
          case _                         => Set.empty
        def escapesOf(e: Expr, esc: Map[String, Set[Int]]): Set[Int] = e match
          case Let(_, rhs, b) => rhsEsc(rhs, b, esc) ++ escapesOf(b, esc)
          case Dup(_, b)      => escapesOf(b, esc)
          case Drop(_, b)     => escapesOf(b, esc)
          case Ret(_)         => Set.empty
        val start = original.map(f => f.name -> Set.empty[Int]).toMap
        @annotation.tailrec
        def fix(esc: Map[String, Set[Int]]): Map[String, Set[Int]] =
          val next = original.map(f => f.name -> escapesOf(f.body, esc)).toMap
          if next == esc then esc else fix(next)
        fix(start)

    private def mayYield(f: String): Boolean =
      if isPackage then !nonYieldingSet(f)
      else escaping.getOrElse(f, Set(AllSites)).nonEmpty

    def yieldingFunctions: Set[String] = original.map(_.name).filter(mayYield).toSet

    private def subjectEsc(s: Int, esc: Map[String, Set[Int]]): Set[Int] =
      subjectsOfSite.get(s) match
        case Some(fs) if fs.nonEmpty => fs.foldLeft(Set.empty[Int])((acc, f) => acc ++ esc.getOrElse(f, Set(AllSites)))
        case _                       => Set(AllSites)

    private def subjectEsc(s: Int): Set[Int] = subjectEsc(s, escaping)

    private val nonYieldingSet =
      if isPackage then nonYielding(original, YieldCtx(true, yieldClosures, yieldTables))
      else escaping.collect { case (f, sites) if sites.isEmpty => f }.toSet
    private val tags = Iterator.from(1)
    private enum FrameKind:
      case Split(fromCatch: Boolean)
      case Capturing
    final private case class PendingFrame(
        tag: Int,
        fnName: String,
        x: Var,
        expr: Expr,
        live: List[Var],
        rt: CType,
        kind: FrameKind,
        sites: Set[Int],
        wrap: Expr,
        level: Option[Level]
    )

    /** A `Catch` between `left = enter` and `inner = fx_ev_back(left)`, which runs code at another level of the current
      * handlers ([[HandlerBorders]]). A yield goes back before it is tested; the frame then keeps `inner`, the register
      * of the code that yields, and enters again with it.
      */
    final private case class Level(inner: Var, left: Var, enter: Rhs.Call):
      private val start: Var = Var(s"${inner.name}.at", inner.ctype)
      private val args = if enter.fn == "fx_ev_go" then enter.args else enter.args.init
      private val again = if enter.fn == "fx_ev_go" then "fx_ev_again" else enter.fn
      def live: Set[Var] = args.flatMap(Core.vars).toSet + inner
      def back(e: Expr): Expr = Let(inner, Rhs.Call("fx_ev_back", List(left), runtime = true), e)
      def entered(e: Expr): Expr = Let(left, Rhs.Call(again, args :+ start, runtime = true), e)
      def unpacked(live: List[Var]): List[Var] = live.map(v => if v == inner then start else v)

    private val entries: Map[(String, String), Rhs.Call] =
      original.flatMap(f =>
        Core.lets(f.body).collect {
          case (x, enter @ Rhs.Call("fx_ev_outside" | "fx_ev_go", _, true)) => (f.name, x.name) -> enter
        }
      ).toMap

    /** The level that `e`, what follows a `Catch` in `fnName`, goes back from, if any, and the rest of `e`. */
    private def levelOf(fnName: String, e: Expr): (Option[Level], Expr) = e match
      case Let(inner, Rhs.Call("fx_ev_back", List(left: Var), true), b) =>
        (entries.get((fnName, left.name)).map(Level(inner, left, _)), b)
      case Let(p, rhs, b) if beforeTests(rhs) =>
        val (level, rest) = levelOf(fnName, b)
        (level, Let(p, rhs, rest))
      case _ => (None, e)

    private def back(level: Option[Level])(e: Expr): Expr = level.fold(e)(_.back(e))
    private val pending = scala.collection.mutable.LinkedHashMap.empty[Int, PendingFrame]
    private val siteMeta: Map[Int, YieldSite] = sites.values.map(s => s.id -> s).toMap
    private val ids = Iterator.from(1)

    private def rhsYieldSites(rhs: Rhs): Set[Int] = rhs match
      case Rhs.Call(f, _, true) =>
        if Exports.imported(f) then Set(AllSites) else Set.empty
      case Rhs.Call(f, _, false)    => functionYieldSites(f)
      case Rhs.Catch(f, _)          => if isResumeCall(f) then Set(AllSites) else functionYieldSites(f)
      case Rhs.CallClosure(c, _, _) => if closureYields(c) then Set(AllSites) else Set.empty
      case _: Rhs.CallTable         => Set(AllSites)
      case Rhs.If(_, t, f)          => exprYieldSites(t) ++ exprYieldSites(f)
      case Rhs.Switch(_, cases)     => cases.flatMap((_, c) => exprYieldSites(c)).toSet
      case _                        => Set.empty

    private def exprYieldSites(e: Expr): Set[Int] = e match
      case Let(_, rhs, b) => rhsYieldSites(rhs) ++ exprYieldSites(b)
      case Dup(_, b)      => exprYieldSites(b)
      case Drop(_, b)     => exprYieldSites(b)
      case Ret(_)         => Set.empty

    private def functionYieldSites(f: String): Set[Int] =
      if isPackage then if nonYieldingSet(f) then Set.empty else Set(AllSites)
      else escaping.getOrElse(f, Set(AllSites))

    private def frameSet(id: Int, unknown: Boolean): (List[PendingFrame], Boolean) =
      val own = pending.values.filter(_.sites.contains(id)).toList
      (own, !unknown && own.forall(_.sites == Set(id)))

    /** The tag of a new frame for `body`, what it keeps, and the code that makes it at a yield. */
    private def newFrame(fnName: String, x: Var, body: Expr, level: Option[Level]): (Int, List[Var], Expr) =
      val (tag, live) = liveAndTag(x, body, level.fold(Set.empty)(_.live))
      (tag, live, wrapFrame(tag, live, frameKey(fnName, tag)._1))

    private def siteDispatcherName(site: Int, subject: CType, ret: CType): String =
      if ret == subject then Yields.dispatcherName(site)
      else s"${Yields.dispatcherName(site)}.${Yields.typeKey(ret)}"

    private def fresh(base: String, t: CType): Var = Var(s"yk.$base.${ids.next()}", t)

    private def words(t: CType): Option[List[CType]] = t match
      case CType.Words(ts) => Some(ts)
      case _               => None

    private def wordVars(ts: List[CType]): List[(Var, Int)] =
      ts.indices.map(j => fresh("w", ts(j)) -> j).toList

    private def boxedWords(ts: List[CType]): (List[(Var, Int)], Var) =
      (wordVars(ts), fresh("box", CType.Boxed))

    private def wordSlot(): (Var, Var) =
      val wRef = fresh("w.ref", CType.Witness)
      (wRef, fresh("raw", CType.Slot(wRef.name)))

    private def letWords(ws: List[(Var, Int)], rhs: (Var, Int) => Rhs, body: Expr): Expr =
      ws.foldRight(body) { case ((v, j), b) => Let(v, rhs(v, j), b) }

    final private case class FrameParams(kCell: Var, wArg: Var, arg: Var, wRet: Var, retT: CType)

    private def frameParams(): FrameParams =
      val kCell: Var = Var(if isPackage then "yk.env" else "yk.k", CType.Boxed)
      val wArg: Var = Var("yk.w.arg", CType.Witness)
      val arg: Var = Var("yk.arg", CType.Slot(wArg.name))
      val wRet: Var = Var("yk.w.ret", CType.Witness)
      FrameParams(kCell, wArg, arg, wRet, CType.Slot(wRet.name))

    private def frameKey(fnName: String, tag: Int): (String, FrameParams) =
      (s"$fnName$$k$tag", frameParams())

    private def wrapOnYield(rt: CType, wrap: Expr)(cont: Expr): Expr =
      val yld = fresh("yld", CType.Bool)
      val out = fresh("out", rt)
      Let(
        yld,
        yielding,
        Let(out, Rhs.If(Atom.Var(yld.name, CType.Bool), wrap, cont), Ret(out))
      )

    private def liveAndTag(x: Var, body: Expr, more: Set[Var]): (Int, List[Var]) =
      val tag = tags.next()
      (tag, sortLive((body.freeVars - x) ++ witnessVars(x.ctype) ++ more))

    private def witnessVars(t: CType): List[Var] = t match
      case CType.Slot(w) => List(Var(w, CType.Witness))
      case _             => Nil

    private def atomWitness(t: CType): Atom = t match
      case CType.Boxed    => Atom.StaticWitness("ref")()
      case CType.Words(_) => Atom.StaticWitness("ref")()
      case CType.Slot(w)  => Var(w, CType.Witness)
      case _              => Atom.StaticWitness("imm8")()

    private def sortLive(vs: Iterable[Var]): List[Var] =
      vs.toList.distinct.sortBy(v => (if v.ctype == CType.Witness then 0 else 1, v.name))

    private val MaxChunkLeaves = 30
    private val ChunkFanout = 31

    private def leaves(indices: List[(Int, CType)]): List[SlotTree] =
      indices.map((i, t) => Leaf(i, if words(t).isDefined then CType.Boxed else t))

    private def groupTree(indices: List[(Int, CType)], cap: Int = MaxChunkLeaves): List[SlotTree] =
      if indices.size <= cap then leaves(indices)
      else leaves(indices.take(cap - 1)) :+ Node(groupTree(indices.drop(cap - 1), ChunkFanout))

    private def rootTree(live: List[Var]): List[SlotTree] =
      Leaf(-1, CType.Boxed) :: groupTree(live.indices.toList.map(i => (i, live(i).ctype)))

    /** Emit the lets that box each `Words` live variable, yielding a map from live index to its carried atom. */
    private def packLive(live: List[Var])(k: Map[Int, Atom] => Expr): Expr =
      require(
        !live.exists(_.ctype == CType.Hole),
        s"internal: a hole is live across a yield (${live.filter(_.ctype == CType.Hole).map(_.name).mkString(", ")})"
      )
      def one(i: Int, acc: Map[Int, Atom]): Expr =
        if i == live.size then k(acc)
        else
          val l = live(i)
          words(l.ctype) match
            case Some(ts) =>
              val (ws, box) = boxedWords(ts)
              val after = one(i + 1, acc.updated(i, box))
              val boxed = Let(box, Rhs.Con(0, ws.map(_._1)), after)
              letWords(
                ws,
                (_, j) => Rhs.Call(FlatValues.word, List(l, Atom.IntC(j, CType.Int(32, signed = false))), true),
                boxed
              )
            case None => one(i + 1, acc.updated(i, l))
      one(0, Map.empty)

    /** Emit the lets creating chunk cells for a node's children, then `k` with the child atoms. */
    private def packChildren(children: List[SlotTree], atoms: Map[Int, Atom])(k: List[Atom] => Expr): Expr =
      def go(cs: List[SlotTree], acc: List[Atom]): Expr = cs match
        case Nil                    => k(acc.reverse)
        case Leaf(i, _) :: rest     => go(rest, atoms(i) :: acc)
        case Node(children) :: rest =>
          packChildren(children, atoms) { childAtoms =>
            val box = fresh("chunk", CType.Boxed)
            Let(box, Rhs.Con(0, childAtoms), go(rest, box :: acc))
          }
      go(children, Nil)

    /** Build a frame cell with `tag` (or closure `frameCode` in a package), put it as the continuation, and return
      * zero. */
    private def wrapFrame(tag: Int, live: List[Var], frameCode: String): Expr =
      val inner = fresh("inner", CType.Boxed)
      Let(
        inner,
        Rhs.Call("fx_yield_take", Nil, runtime = true),
        packLive(live) { atoms =>
          packChildren(rootTree(live), atoms.updated(-1, inner)) { fields =>
            val frame = fresh("frame", CType.Boxed)
            val put = fresh("put", CType.Unit)
            Let(
              frame,
              if isPackage then Rhs.Closure(frameCode, fields)
              else Rhs.Con(EmitLLVM.FrameTag + tag, fields),
              Let(put, Rhs.Call("fx_yield_put", List(frame), runtime = true), Ret(Atom.UnitC))
            )
          }
        }
      )

    /** Unpack `cell` into the inner continuation and the live variables, then run `k` with `inner`. */
    private def unpack(cell: Var, live: List[Var], innerVar: Var)(k: Atom => Expr): Expr =
      def bindWords(box: Var, l: Var, ts: List[CType], rest: => Expr): Expr =
        val ws = wordVars(ts)
        val joined = Let(l, Rhs.Call(FlatValues.join, ws.map(_._1), runtime = true), rest)
        letWords(ws, (_, j) => Rhs.Field(box, j), joined)
      def placed(cs: List[SlotTree]) =
        val fields = cs.map {
          case Leaf(_, t) => t
          case Node(_)    => CType.Boxed
        }
        cs.zip(Layout.placed(fields, flat))
      def go(cell: Atom, cs: List[(SlotTree, Layout.Place)], cont: () => Expr): Expr = cs match
        case Nil                       => cont()
        case (Leaf(-1, _), at) :: rest => Let(innerVar, Layout.read(cell, at), go(cell, rest, cont))
        case (Leaf(i, _), at) :: rest  =>
          val l = live(i)
          words(l.ctype) match
            case Some(ts) =>
              val box = fresh("box", CType.Boxed)
              Let(box, Layout.read(cell, at), bindWords(box, l, ts, go(cell, rest, cont)))
            case None => Let(l, Layout.read(cell, at), go(cell, rest, cont))
        case (Node(children), at) :: rest =>
          val chunk = fresh("chunk", CType.Boxed)
          Let(chunk, Layout.read(cell, at), go(chunk, placed(children), () => go(cell, rest, cont)))
      go(cell, placed(rootTree(live)), () => k(innerVar))

    /** `built`, a cell of a result's words, unless an abort is pending: the words are zeros then, and nobody would free
      * the cell.
      */
    private def unlessAborting(wRet: Var)(built: Expr): Expr =
      val (ab, result) = (fresh("ab", CType.Bool), fresh("res", CType.Slot(wRet.name)))
      val either = Let(result, Rhs.If(ab, Ret(Atom.UnitC), built), Ret(result))
      Let(ab, Rhs.Call(Aborts.test, Nil, runtime = true), either)

    /** Convert the value `a` of type `rt` to the frame's `Slot(wRet.name)` result. A generic `Slot(w)` value keeps
      * its runtime witness: where the caller asks for fewer words (a reference slot for a flat multi-word value),
      * `fx_slot_fit` boxes its words into a counted cell, as `Accessors.fit` does for an abort payload. */
    private def slotReturn(a: Atom, rt: CType, wRet: Var): Expr =
      if a == Atom.UnitC || rt == CType.Unit then Ret(Atom.UnitC)
      else
        rt match
          case CType.Slot(_) =>
            val out = fresh("out", CType.Slot(wRet.name))
            val from = a.tpe match
              case CType.Slot(wa) => Var(wa, CType.Witness)
              case t              => atomWitness(t)
            unlessAborting(wRet)(Let(out, Rhs.Call("fx_slot_fit", List(a, from, wRet), runtime = true), Ret(out)))
          case _ =>
            words(rt) match
              case Some(ts) =>
                val (ws, box) = boxedWords(ts)
                val out = fresh("out", CType.Slot(wRet.name))
                unlessAborting(wRet)(letWords(
                  ws,
                  (_, j) => Rhs.Call(FlatValues.word, List(a, Atom.IntC(j, CType.Int(32, signed = false))), true),
                  Let(box, Rhs.Con(0, ws.map(_._1)), Let(out, Rhs.Move(box), Ret(out)))
                ))
              case None =>
                val out = fresh("out", CType.Slot(wRet.name))
                Let(out, Rhs.Move(a), Ret(out))

    /** Rewrite the terminal results of `e` (the linear continuation) to the frame's slot result. */
    private def retargetResult(e: Expr, rt: CType, wRet: Var): Expr = e match
      case Ret(a)       => slotReturn(a, rt, wRet)
      case Let(x, r, b) => Let(x, r, retargetResult(b, rt, wRet))
      case Dup(x, b)    => Dup(x, retargetResult(b, rt, wRet))
      case Drop(x, b)   => Drop(x, retargetResult(b, rt, wRet))

    /** Unbox `raw` (a `Slot` holding a `ref` box cell) into a value of type `t` (Words), returning it. */
    private def unboxWordsReturn(raw: Var, t: CType): Expr =
      val z = fresh("z", t)
      unboxWordsBind(raw, z, Ret(z))

    /** Unbox `raw` into `x` (Words), then run `cont`. */
    private def unboxWordsBind(raw: Var, x: Var, cont: Expr): Expr =
      val ts = words(x.ctype).getOrElse(Nil)
      val (ws, box) = boxedWords(ts)
      val joined = Let(x, Rhs.Call(FlatValues.join, ws.map(_._1), runtime = true), cont)
      val fields = letWords(ws, (_, j) => Rhs.Field(box, j), joined)
      Let(box, Rhs.Move(raw), fields)

    /** Resume `rhs`, the subject of a `handle` whose value `x` has several words, as a `ref` box, unbox it into `x`, and
      * then run `cont`. A yield goes on to `wrap`, or, where the `handle` may catch it (`None`), to `cont` as an abort
      * does: `x` is then zero, and the dispatch in `cont` sees the flags. The one of an abort is read outside of the
      * branch on it, which has a copy: after a branch that tests it, [[Aborts]] would leave the function before the
      * dispatch. */
    private def wordsResume(x: Var, wrap: Option[(CType, Expr)], cont: Expr, level: Option[Level])(
        rhs: Var => Rhs
    ): Expr =
      val (wRef, raw) = wordSlot()
      val ab = fresh("ab", CType.Bool)
      val aborts = fresh("aborts", CType.Bool)
      val zero = Ret(Atom.UnitC)
      def unboxed(to: Var, after: Expr) = Let(to, Rhs.If(aborts, zero, unboxWordsReturn(raw, x.ctype)), after)
      def tested(after: Expr) = Let(ab, Rhs.Call(Aborts.test, Nil, runtime = true), Let(aborts, Rhs.Move(ab), after))
      val after = wrap match
        case Some((rt, frame)) => wrapOnYield(rt, frame)(tested(unboxed(x, cont)))
        case None              =>
          val yld = fresh("yld", CType.Bool)
          val value = fresh("value", x.ctype)
          Let(yld, yielding, tested(Let(x, Rhs.If(yld, zero, unboxed(value, Ret(value))), cont)))
      Let(wRef, Rhs.Move(Atom.StaticWitness("ref")()), Let(raw, rhs(wRef), back(level)(after)))

    private def resumeRhs(fromCatch: Boolean, inner: Atom, p: FrameParams, wRet: Atom): Rhs =
      if fromCatch then Rhs.Catch(resume, List(inner, p.wArg, p.arg, wRet))
      else if isPackage then Rhs.CallClosure(inner, List(p.wArg, p.arg, wRet))
      else Rhs.Call(resume, List(inner, p.wArg, p.arg, wRet), runtime = false)

    /** Unpack `cell`, and enter the level that its frame ran code at. */
    private def reentered(cell: Var, innerVar: Var, live: List[Var], level: Option[Level])(k: Atom => Expr): Expr =
      unpack(cell, level.fold(live)(_.unpacked(live)), innerVar)(inner => level.fold(k(inner))(_.entered(k(inner))))

    /** The frame function of `f`: the code of a split continuation, or, for a capturing `handle`'s catch, what follows
      * the catch, again.
      */
    private def buildGeneric(f: PendingFrame): Fn =
      import f.{x, level}
      val (frameName, p) = frameKey(f.fnName, f.tag)
      val (fromCatch, onYield) = f.kind match
        case FrameKind.Split(caught) => (caught, Some((p.retT, f.wrap)))
        case FrameKind.Capturing     => (true, None)
      def wrapped(e: Expr): Expr = onYield.fold(e)(wrapOnYield(_, _)(e))
      val after = retargetResult(f.expr, f.rt, p.wRet)
      val body = reentered(p.kCell, fresh("inner", CType.Boxed), f.live, level) { inner =>
        words(x.ctype) match
          case Some(_) if fromCatch => wordsResume(x, onYield, after, level)(resumeRhs(fromCatch, inner, p, _))
          case Some(_)              =>
            val (wRef, raw) = wordSlot()
            val resumed = Let(raw, resumeRhs(fromCatch, inner, p, wRef), wrapped(unboxWordsBind(raw, x, after)))
            Let(wRef, Rhs.Move(Atom.StaticWitness("ref")()), resumed)
          case None => Let(x, resumeRhs(fromCatch, inner, p, atomWitness(x.ctype)), back(level)(wrapped(after)))
      }
      Fn(frameName, List(p.kCell, p.wArg, p.arg, p.wRet), p.retT, body)

    private def isVar(a: Atom, v: Var): Boolean = a match
      case Atom.Var(n, _) => n == v.name
      case _              => false

    /** Whether `rhs` may come between a `handle`'s subject and the tests of its flags: a word of the subject's value, or
      * what a proof relies on ([[Needs]]). */
    private def beforeTests(rhs: Rhs): Boolean = rhs match
      case Rhs.Call(FlatValues.word, List(_, _), true) | _: Rhs.Needs => true
      case _                                                          => false

    /** Replace the `fx_yielding` test in a capturing handle's after-body: with `wrap` when a yield may escape to an
      * outer prompt, or, with `None`, by the normal path (no outer yield is possible). */
    private def rewriteCapturing(body: Expr, wrap: Option[Expr]): Option[Expr] =
      def rewriteYld(e: Expr): Option[Expr] = e match
        case Let(yld, rhs @ Rhs.Call("fx_yielding", Nil, true), Let(out, Rhs.If(c, _, normal), tail))
            if isVar(c, yld) =>
          wrap match
            case Some(w) => Some(Let(yld, rhs, Let(out, Rhs.If(c, w, normal), tail)))
            case None    => if tail == Ret(out) then Some(normal) else None
        case _ => None
      def go(e: Expr): Option[Expr] = e match
        case Let(p, rhs, b) if beforeTests(rhs) => go(b).map(Let(p, rhs, _))
        case Let(ab, rhs @ Rhs.Call("fx_aborting", Nil, true), Let(out, Rhs.If(c, abortBranch, rest), tail))
            if isVar(c, ab) =>
          go(rest).map(rest2 => Let(ab, rhs, Let(out, Rhs.If(c, abortBranch, rest2), tail)))
        case Let(caught, rhs @ Rhs.Call("fx_yield_catch", List(_), true), rest) =>
          rest match
            case Let(out, Rhs.If(c, catchBranch, elseBranch), tail) if isVar(c, caught) =>
              rewriteYld(elseBranch).map(eb2 => Let(caught, rhs, Let(out, Rhs.If(c, catchBranch, eb2), tail)))
            case _ => None
        case _ => None
      go(body)

    /** Splitting expressions. */

    private def rhsHasYield(rhs: Rhs): Boolean = rhs match
      case Rhs.Call(f, _, runtime) =>
        if runtime then Exports.imported(f)
        else if isPackage then !nonYieldingSet(f)
        else mayYield(f)
      case Rhs.CallClosure(c, _, _)  => closureYields(c)
      case Rhs.CallTable(t, _, _, _) => tableYields(t)
      case Rhs.Catch(f, _)           =>
        if isResumeCall(f) then true
        else if isPackage then !nonYieldingSet(f)
        else mayYield(f)
      case Rhs.If(_, t, f)      => exprHasYield(t) || exprHasYield(f)
      case Rhs.Switch(_, cases) => cases.exists((_, c) => exprHasYield(c))
      case _                    => false

    private def exprHasYield(e: Expr): Boolean = e match
      case Let(_, rhs, b) => rhsHasYield(rhs) || exprHasYield(b)
      case Dup(_, b)      => exprHasYield(b)
      case Drop(_, b)     => exprHasYield(b)
      case Ret(_)         => false

    private def splitBranches(fnName: String, rhs: Rhs, branchType: CType): Rhs =
      rhs match
        case r: Rhs.If =>
          Rhs.If(
            r.cond,
            splitExpr(fnName, r.thenBranch, branchType),
            splitExpr(fnName, r.elseBranch, branchType)
          )
        case r: Rhs.Switch =>
          Rhs.Switch(r.scrutinee, r.cases.map((tag, branch) => tag -> splitExpr(fnName, branch, branchType)))
        case other => other

    /** Whether a hole is open while `x` is computed, to be filled by `body`. Then `x` yields to no handler outside: a
      * derived member is built with holes only where the row of its callback cannot capture
      * ([[LowerEvidence.rowMayCapture]]). The analysis here may still say so, as it does not know which closures of
      * a dispatcher reach a call.
      */
    private def building(x: Var, body: Expr): Boolean = (body.freeVars - x).exists(_.ctype == CType.Hole)

    private def splitExpr(fnName: String, e: Expr, rt: CType): Expr = e match
      case Ret(_)            => e
      case Dup(x, b)         => Dup(x, splitExpr(fnName, b, rt))
      case Drop(x, b)        => Drop(x, splitExpr(fnName, b, rt))
      case Let(x, rhs, body) =>
        val rhsSplit = splitBranches(fnName, rhs, x.ctype)
        rhsSplit match
          case catchRhs @ Rhs.Catch(_, _) =>
            val (level, after) = levelOf(fnName, body)
            if isCapturingBody(after) then
              capturingSite(after) match
                case Some(s) if (subjectEsc(s) - s).isEmpty || building(x, after) =>
                  val rewritten = rewriteCapturing(after, None).getOrElse(
                    sys.error(s"internal: a capturing handler in `${fnName}` has no outer yield test to rewrite")
                  )
                  Let(x, catchRhs, back(level)(splitExpr(fnName, rewritten, rt)))
                case other => splitCapturingCatch(fnName, x, catchRhs, after, rt, other, level)
            else if rhsHasYield(catchRhs) && (level.isDefined || body != Ret(x)) && !building(x, body) then
              splitGeneric(fnName, x, catchRhs, after, rt, fromCatch = true, level)
            else Let(x, catchRhs, splitExpr(fnName, body, rt))
          case _ =>
            if rhsHasYield(rhsSplit) && body != Ret(x) && !building(x, body) then
              splitGeneric(fnName, x, rhsSplit, body, rt, fromCatch = false, None)
            else Let(x, rhsSplit, splitExpr(fnName, body, rt))

    private def isCapturingBody(body: Expr): Boolean =
      def walk(e: Expr): Boolean = e match
        case Let(_, rhs, b) if beforeTests(rhs)                                                         => walk(b)
        case Let(ab, Rhs.Call("fx_aborting", Nil, true), Let(_, Rhs.If(c, _, rest), _)) if isVar(c, ab) =>
          walk(rest)
        case Let(_, Rhs.Call("fx_yield_catch", List(_), true), rest) =>
          rest match
            case Let(_, Rhs.If(_, _, _), _) => true
            case _                          => false
        case _ => false
      walk(body)

    private def splitGeneric(
        fnName: String,
        x: Var,
        rhs: Rhs,
        body: Expr,
        rt: CType,
        fromCatch: Boolean,
        level: Option[Level]
    ): Expr =
      val (tag, live, wrap) = newFrame(fnName, x, body, level)
      val cont = splitExpr(fnName, body, rt)
      val siteSet0 = {
        val s = rhsYieldSites(rhs)
        if s.isEmpty || s.contains(AllSites) then Set(AllSites) else s
      }
      pending(tag) = PendingFrame(tag, fnName, x, cont, live, rt, FrameKind.Split(fromCatch), siteSet0, wrap, level)
      Let(x, rhs, back(level)(wrapOnYield(rt, wrap)(cont)))

    private def splitCapturingCatch(
        fnName: String,
        x: Var,
        rhs: Rhs.Catch,
        body: Expr,
        rt: CType,
        site: Option[Int],
        level: Option[Level]
    ): Expr =
      val siteSet0 = site match
        case Some(s) =>
          val outer = subjectEsc(s) - s
          if outer.isEmpty || outer.contains(AllSites) then Set(AllSites) else outer
        case None => Set(AllSites)
      val (tag, live, wrap) = newFrame(fnName, x, body, level)
      val rewritten = rewriteCapturing(body, Some(wrap))
        .getOrElse(sys.error(s"internal: a capturing handler in `${fnName}` has no outer yield test to rewrite"))
      val bodyFinal = splitExpr(fnName, rewritten, rt)
      pending(tag) = PendingFrame(tag, fnName, x, bodyFinal, live, rt, FrameKind.Capturing, siteSet0, wrap, level)
      Let(x, rhs, back(level)(bodyFinal))

    private def resumeArgs(opRet: CType): (Var, Var) =
      (fresh("resume.k", CType.Boxed), fresh("resume.arg", opRet))

    private def makeConcreteFrame(
        site: Int,
        subject: CType,
        opRet: CType,
        f: PendingFrame,
        frameName: String
    ): Fn =
      val (k, arg) = resumeArgs(opRet)
      val innerVar = fresh("inner", CType.Boxed)
      val dispatch = siteDispatcherName(site, subject, f.x.ctype)
      val (call, after) = f.kind match
        case FrameKind.Split(fromCatch) =>
          val rhs =
            if fromCatch then Rhs.Catch(dispatch, List(innerVar, arg))
            else Rhs.Call(dispatch, List(innerVar, arg), runtime = false)
          (rhs, wrapOnYield(f.rt, f.wrap)(f.expr))
        case FrameKind.Capturing => (Rhs.Catch(dispatch, List(innerVar, arg)), f.expr)
      val body = reentered(k, innerVar, f.live, f.level)(_ => Let(f.x, call, back(f.level)(after)))
      Fn(frameName, List(k, arg), f.rt, body)

    private def makeConcreteDispatcher(
        name: String,
        opRet: CType,
        ret: CType,
        frames: List[(PendingFrame, String)]
    ): Fn =
      val (k, arg) = resumeArgs(opRet)
      val done =
        if ret == opRet then Ret(arg)
        else
          val dead = fresh("never", ret)
          Let(dead, Rhs.Panic("internal error: empty continuation resumed at another result type", false), Ret(dead))
      val cases = (doneTag -> done) :: frames.filter((f, _) => f.rt == ret).map { (f, frameName) =>
        val out = fresh("out", ret)
        f.tag -> Let(out, Rhs.Call(frameName, List(k, arg), runtime = false), Ret(out))
      }
      val res = fresh("res", ret)
      Fn(name, List(k, arg), ret, Let(res, Rhs.Switch(k, cases), Ret(res)))

    private def makeFallbackWrapper(site: Int, subject: CType, opRet: CType): Fn =
      val k = fresh("resume.k", CType.Boxed)
      val arg = fresh("resume.arg", opRet)
      val wOp = fresh("w.op", CType.Witness)
      val slot = fresh("slot.op", CType.Slot(wOp.name))
      val out = fresh("res.out", subject)
      val body =
        Let(
          wOp,
          Rhs.Move(atomWitness(opRet)),
          Let(
            slot,
            Rhs.Move(arg),
            Let(out, Rhs.Call(resume, List(k, wOp, slot, atomWitness(subject)), runtime = false), Ret(out))
          )
        )
      Fn(Yields.dispatcherName(site), List(k, arg), subject, body)

    /** Runs the frame `k`: one of the program by its tag, one of a package as the closure it is. A `handle` resumes its
      * subject by this function in a package too: it inspects the flags after a `Catch`, not after a closure's call. */
    private def makeDispatcher(genericFrames: List[(Int, Fn)]): Fn =
      val k: Var = Var("fx.resume.k", CType.Boxed)
      val wArg: Var = Var("fx.resume.w.arg", CType.Witness)
      val arg: Var = Var("fx.resume.arg", CType.Slot(wArg.name))
      val wRet: Var = Var("fx.resume.w.ret", CType.Witness)
      val retT = CType.Slot(wRet.name)
      val doneOut = fresh("done", retT)
      val done = Let(doneOut, Rhs.Call("fx_slot_fit", List(arg, wArg, wRet), runtime = true), Ret(doneOut))
      val cases = (doneTag -> done) :: genericFrames.map { (tag, f) =>
        val out = fresh("out", retT)
        tag -> Let(out, Rhs.Call(f.name, List(k, wArg, arg, wRet), runtime = false), Ret(out))
      }
      val res = fresh("res", retT)
      val frame = if isPackage then Rhs.CallClosure(k, List(wArg, arg, wRet)) else Rhs.Switch(k, cases)
      Fn(resume, List(k, wArg, arg, wRet), retT, Let(res, frame, Ret(res)))

    private def liveScalar(t: CType): Boolean = t match
      case CType.Int(_, _) | CType.Float(_) | CType.Bool | CType.Unit | CType.Witness | CType.Table |
          CType.Position | _: CType.Imm =>
        true
      case _ => false

    private def wrapKframe(fn: Fn): Fn =
      val mark = fresh("k.mark", CType.Witness)
      val body = Let(mark, Rhs.Call("fx_kframe_mark", Nil, runtime = true), fn.body)
      fn.copy(body = body)

    private def recodeKframe(e: Expr, marked: Set[Int]): Expr =
      def rhs(r: Rhs): Rhs = r match
        case Rhs.Con(tag, fields) if marked.contains(tag) => Rhs.Con(tag + EmitLLVM.FrameTag, fields)
        case Rhs.If(c, t, f)                              => Rhs.If(c, recodeKframe(t, marked), recodeKframe(f, marked))
        case Rhs.Switch(s, cs)                            =>
          Rhs.Switch(s, cs.map((tag, branch) => tag -> recodeKframe(branch, marked)))
        case other => other
      e match
        case Let(x, r, b) => Let(x, rhs(r), recodeKframe(b, marked))
        case Dup(x, b)    => Dup(x, recodeKframe(b, marked))
        case Drop(x, b)   => Drop(x, recodeKframe(b, marked))
        case Ret(a)       => Ret(a)

    def run(): List[Fn] =
      val split = original.map(f => f.copy(body = splitExpr(f.name, f.body, f.ret)))
      val unknown = pending.values.exists(_.sites.contains(AllSites))
      val concreteFns = scala.collection.mutable.LinkedHashMap.empty[String, Fn]
      val concreteTags = scala.collection.mutable.Set.empty[Int]
      val extra = scala.collection.mutable.ArrayBuffer.empty[Fn]
      val monoPlans = siteMeta.collect {
        case (id, meta) if !isPackage && meta.mono.isDefined =>
          val (opRet, subject) = meta.mono.get
          val (own, exclusive) = frameSet(id, unknown)
          val simple = own.forall(f => simpleConcrete(f.x.ctype) && simpleConcrete(f.rt))
          id -> (opRet, subject, own, exclusive && simple)
      }
      monoPlans.foreach { case (site, (opRet, subject, own, qualified)) =>
        if qualified then
          val named = own.map { f =>
            val frameName = frameKey(f.fnName, f.tag)._1
            concreteFns(frameName) = makeConcreteFrame(site, subject, opRet, f, frameName)
            concreteTags += f.tag
            f -> frameName
          }
          val returns = (subject :: own.map(_.x.ctype)).distinct
          returns.foreach { ret =>
            val name = siteDispatcherName(site, subject, ret)
            extra += makeConcreteDispatcher(name, opRet, ret, named)
          }
        else extra += makeFallbackWrapper(site, subject, opRet)
      }
      val generic = pending.values.filterNot(f => concreteTags(f.tag)).toList.map(f => f.tag -> buildGeneric(f))
      val all0 = split ++ concreteFns.values.toList ++ generic.map(_._2) ++ extra.toList ++ idle
      val usesResume = all0.exists(f =>
        Core.lets(f.body).exists {
          case (_, Rhs.Call(`resume`, _, false)) => true
          case (_, Rhs.Catch(`resume`, _))       => true
          case _                                 => false
        }
      )
      val all = if usesResume then all0 :+ makeDispatcher(generic) else all0
      val kframeSites: Map[Int, YieldSite] = siteMeta.collect {
        case (id, meta)
            if !isPackage && meta.local && meta.resumes.size == meta.opRets.size =>
          val (own, exclusive) = frameSet(id, unknown)
          val liveOk = own.forall(f => f.live.size <= MaxChunkLeaves && f.live.forall(v => liveScalar(v.ctype)))
          def clean(origin: String): Boolean =
            val copies = original.filter(f => Steps.origin(f.name) == origin)
            copies.nonEmpty && copies.forall(f => escaping.getOrElse(f.name, Set(AllSites)).isEmpty)
          val driverOk = clean(meta.driver) && meta.resumes.forall(clean)
          if exclusive && liveOk && driverOk then Some(id -> meta) else None
      }.flatten.toMap
      if kframeSites.isEmpty then all
      else
        val kframeTags = kframeSites.values.flatMap { meta =>
          pending.values.filter(f => f.sites == Set(meta.id)).map(_.tag)
        }.toSet
        val marked = kframeTags.map(EmitLLVM.FrameTag + _)
        all.map { fn =>
          val origin = Steps.origin(fn.name)
          val wrapped =
            if kframeSites.values.exists(m => m.driver == origin || m.resumes.contains(origin)) then wrapKframe(fn)
            else fn
          wrapped.copy(body = recodeKframe(wrapped.body, marked))
        }
