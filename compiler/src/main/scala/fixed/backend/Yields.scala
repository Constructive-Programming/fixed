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

  /** The generated resume dispatcher function. */
  val resume: String = "fx.resume"

  /** `fns` with every yielding function split, the frame functions and `fx.resume` appended. */
  def apply(fns: List[Fn]): List[Fn] =
    if !hasYields(fns) then fns else Rewriter(fns).run()

  private def hasYields(fns: List[Fn]): Boolean =
    fns.exists { fn =>
      Core.lets(fn.body).exists {
        case (_, call: Rhs.Call) => call.fn == "fx_yield_start" && call.runtime
        case _                   => false
      }
    }

  private def nonYielding(fns: List[Fn]): Set[String] =
    val code = fns.map(fn => fn.name -> Core.lets(fn.body)).toMap
    def leaves(rhs: Rhs, s: Set[String]): Boolean = rhs match
      case Rhs.Call("fx_yield_start", _, true)   => true
      case Rhs.Call(f, _, false)                 => !s(f)
      case Rhs.Call(_, _, true)                  => false
      case _: Rhs.CallClosure | _: Rhs.CallTable => true
      case Rhs.Catch(f, _)                       => !s(f)
      case _                                     => false
    def proved(s: Set[String]) = s.filter(f => !code(f).exists((_, r) => leaves(r, s)))
    Core.fix(code.keySet)(proved)

  sealed private trait SlotTree:
    def ctype: CType
  final private case class Leaf(index: Int, ctype: CType) extends SlotTree
  final private case class Node(children: List[SlotTree]) extends SlotTree:
    def ctype: CType = CType.Boxed

  final private class Rewriter(original: List[Fn]):
    private val nonYieldingSet = nonYielding(original)
    private val tags = Iterator.from(1)
    private val frames = scala.collection.mutable.LinkedHashMap.empty[Int, Fn]
    private val ids = Iterator.from(1)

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
      val kCell: Var = Var("yk.k", CType.Boxed)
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
        Rhs.Call("fx_yielding", Nil, runtime = true),
        Let(out, Rhs.If(Atom.Var(yld.name, CType.Bool), wrap, cont), Ret(out))
      )

    private def liveAndTag(x: Var, body: Expr): (Int, List[Var]) =
      val tag = tags.next()
      (tag, sortLive((body.freeVars - x) ++ witnessVars(x.ctype)))

    private def witnessVars(t: CType): List[Var] = t match
      case CType.Slot(w) => List(Var(w, CType.Witness))
      case _             => Nil

    private def atomWitness(t: CType): Atom = t match
      case CType.Boxed    => Atom.StaticWitness("ref")
      case CType.Words(_) => Atom.StaticWitness("ref")
      case CType.Slot(w)  => Var(w, CType.Witness)
      case _              => Atom.StaticWitness("imm8")

    private def sortLive(vs: Iterable[Var]): List[Var] =
      vs.toList.distinct.sortBy(v => (if v.ctype == CType.Witness then 0 else 1, v.name))

    private def leaves(indices: List[(Int, CType)]): List[SlotTree] =
      indices.map((i, t) => Leaf(i, if words(t).isDefined then CType.Boxed else t))

    private def groupTree(indices: List[(Int, CType)], cap: Int): List[SlotTree] =
      if indices.size <= cap then leaves(indices)
      else leaves(indices.take(cap - 1)) :+ Node(groupTree(indices.drop(cap - 1), 31))

    private def rootTree(live: List[Var]): List[SlotTree] =
      Leaf(-1, CType.Boxed) :: groupTree(live.indices.toList.map(i => (i, live(i).ctype)), 30)

    /** Emit the lets that box each `Words` live variable, yielding a map from live index to its carried atom. */
    private def packLive(live: List[Var])(k: Map[Int, Atom] => Expr): Expr =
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

    /** Build a frame cell with `tag`, put it as the continuation, and return zero. */
    private def wrapFrame(tag: Int, live: List[Var]): Expr =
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
              Rhs.Con(tag, fields),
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
      def go(cell: Atom, cs: List[SlotTree], slot: Int, cont: () => Expr): Expr = cs match
        case Nil                 => cont()
        case Leaf(-1, _) :: rest =>
          Let(innerVar, Rhs.Field(cell, slot), go(cell, rest, slot + 1, cont))
        case Leaf(i, _) :: rest =>
          val l = live(i)
          words(l.ctype) match
            case Some(ts) =>
              val box = fresh("box", CType.Boxed)
              Let(box, Rhs.Field(cell, slot), bindWords(box, l, ts, go(cell, rest, slot + 1, cont)))
            case None =>
              Let(l, Rhs.Field(cell, slot), go(cell, rest, slot + 1, cont))
        case Node(children) :: rest =>
          val chunk = fresh("chunk", CType.Boxed)
          Let(chunk, Rhs.Field(cell, slot), go(chunk, children, 0, () => go(cell, rest, slot + 1, cont)))
      go(cell, rootTree(live), 0, () => k(innerVar))

    /** Convert the value `a` of type `rt` to the frame's `Slot(wRet.name)` result. */
    private def slotReturn(a: Atom, rt: CType, wRet: Var): Expr =
      if a == Atom.UnitC || rt == CType.Unit then Ret(Atom.UnitC)
      else
        words(rt) match
          case Some(ts) =>
            val (ws, box) = boxedWords(ts)
            val out = fresh("out", CType.Slot(wRet.name))
            val body = Let(box, Rhs.Con(0, ws.map(_._1)), Let(out, Rhs.Move(box), Ret(out)))
            letWords(
              ws,
              (_, j) => Rhs.Call(FlatValues.word, List(a, Atom.IntC(j, CType.Int(32, signed = false))), true),
              body
            )
          case None =>
            val out = fresh("out", CType.Slot(wRet.name))
            Let(out, Rhs.Move(a), Ret(out))

    /** Rewrite the terminal results of `e` (the linear continuation) to the frame's slot result. */
    private def retargetResult(e: Expr, rt: CType, wRet: Var): Expr = e match
      case Ret(a)       => slotReturn(a, rt, wRet)
      case Let(x, r, b) => Let(x, r, retargetResult(b, rt, wRet))
      case Dup(x, b)    => Dup(x, retargetResult(b, rt, wRet))
      case Drop(x, b)   => Drop(x, retargetResult(b, rt, wRet))

    /** `ret` zero of a `Words` type as an expression returning it. */
    private def zeroWordsReturn(t: CType): Expr =
      val ts = words(t).getOrElse(Nil)
      val z = fresh("zero", t)
      Let(z, Rhs.Call(FlatValues.join, ts.map(_ => Atom.UnitC), runtime = true), Ret(z))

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

    /** Resume `callback` yielding a `ref` box, unbox it into `x`, and then run `cont`; a yield or abort leaves `x`
      * zero and still runs `cont`, so its handler dispatch sees the flags. */
    private def wordsResume(x: Var, cont: Expr, callback: Var => Rhs): Expr =
      val (wRef, raw) = wordSlot()
      val yld = fresh("yld", CType.Bool)
      val bad = fresh("bad", CType.Bool)
      val ab = fresh("ab", CType.Bool)
      val ab2 = fresh("ab", CType.Bool)
      val abExpr = Let(ab, Rhs.Call("fx_aborting", Nil, runtime = true), Let(ab2, Rhs.Move(ab), Ret(ab2)))
      val badRhs = Rhs.If(Atom.Var(yld.name, CType.Bool), Ret(Atom.BoolC(true)), abExpr)
      Let(
        wRef,
        Rhs.Move(Atom.StaticWitness("ref")),
        Let(
          raw,
          callback(wRef),
          Let(
            yld,
            Rhs.Call("fx_yielding", Nil, runtime = true),
            Let(
              bad,
              badRhs,
              Let(
                x,
                Rhs.If(Atom.Var(bad.name, CType.Bool), zeroWordsReturn(x.ctype), unboxWordsReturn(raw, x.ctype)),
                cont
              )
            )
          )
        )
      )

    private def resumeCatch(inner: Atom, p: FrameParams, x: Var): Rhs =
      Rhs.Catch(resume, List(inner, p.wArg, p.arg, atomWitness(x.ctype)))

    private def frameFn(frameName: String, p: FrameParams, body: Expr): Fn =
      Fn(frameName, List(p.kCell, p.wArg, p.arg, p.wRet), p.retT, body)

    /** Unpack `p.kCell` and branch on whether `x` is a multi-word value. */
    private def unpackFrame(p: FrameParams, innerVar: Var, live: List[Var], x: Var)(
        onWords: Atom => Expr,
        onOther: Atom => Expr
    ): Expr =
      unpack(p.kCell, live, innerVar) { inner =>
        words(x.ctype) match
          case Some(_) => onWords(inner)
          case None    => onOther(inner)
      }

    /** A frame function resuming a non-capturing split at `x`: `cont` is the split continuation. */
    private def makeFrame(
        fnName: String,
        tag: Int,
        x: Var,
        cont: Expr,
        live: List[Var],
        rt: CType,
        fromCatch: Boolean
    ): Fn =
      val (frameName, p) = frameKey(fnName, tag)
      val contRet = retargetResult(cont, rt, p.wRet)
      val wrap = wrapFrame(tag, live)
      val innerVar = fresh("inner", CType.Boxed)

      def resumeCall(inner: Atom, wr: Atom): Rhs =
        if fromCatch then Rhs.Catch(resume, List(inner, p.wArg, p.arg, wr))
        else Rhs.Call(resume, List(inner, p.wArg, p.arg, wr), runtime = false)

      val body = unpackFrame(p, innerVar, live, x)(
        inner =>
          if fromCatch then wordsResume(x, contRet, wRef => resumeCall(inner, wRef))
          else
            val (wRef, raw) = wordSlot()
            Let(
              wRef,
              Rhs.Move(Atom.StaticWitness("ref")),
              Let(raw, resumeCall(inner, wRef), wrapOnYield(p.retT, wrap)(unboxWordsBind(raw, x, contRet)))
            )
        ,
        inner =>
          val resumeRhs =
            if fromCatch then resumeCatch(inner, p, x)
            else Rhs.Call(resume, List(inner, p.wArg, p.arg, atomWitness(x.ctype)), runtime = false)
          Let(x, resumeRhs, wrapOnYield(p.retT, wrap)(contRet))
      )
      frameFn(frameName, p, body)

    /** A frame function resuming a capturing `handle` catch at `x`, rerunning `bodyFinal`. */
    private def makeCapturingFrame(
        fnName: String,
        tag: Int,
        x: Var,
        bodyFinal: Expr,
        live: List[Var],
        rt: CType
    ): Fn =
      val (frameName, p) = frameKey(fnName, tag)
      val bodyRet = retargetResult(bodyFinal, rt, p.wRet)
      val innerVar = fresh("inner", CType.Boxed)
      val body = unpackFrame(p, innerVar, live, x)(
        inner => wordsResume(x, bodyRet, wRef => Rhs.Catch(resume, List(inner, p.wArg, p.arg, wRef))),
        inner => Let(x, resumeCatch(inner, p, x), bodyRet)
      )
      frameFn(frameName, p, body)

    /** Matching the capturing handle's post-catch body. */

    private def isVar(a: Atom, v: Var): Boolean = a match
      case Atom.Var(n, _) => n == v.name
      case _              => false

    private def isWordExtract(rhs: Rhs): Boolean = rhs match
      case Rhs.Call(FlatValues.word, List(_, _), true) => true
      case _                                           => false

    /** Replace the `fx_yielding` test's true branch in a capturing handle's after-body by `wrap`. */
    private def rewriteCapturing(body: Expr, wrap: Expr): Option[(Expr, Atom)] =
      def rewriteYld(e: Expr): Option[Expr] = e match
        case Let(yld, rhs @ Rhs.Call("fx_yielding", Nil, true), Let(out, Rhs.If(c, _, normal), tail))
            if isVar(c, yld) =>
          Some(Let(yld, rhs, Let(out, Rhs.If(c, wrap, normal), tail)))
        case _ => None
      def go(e: Expr): Option[(Expr, Atom)] = e match
        case Let(p, rhs, b) if isWordExtract(rhs) =>
          go(b).map((b2, pid) => (Let(p, rhs, b2), pid))
        case Let(ab, rhs @ Rhs.Call("fx_aborting", Nil, true), Let(out, Rhs.If(c, abortBranch, rest), tail))
            if isVar(c, ab) =>
          go(rest).map { case (rest2, pid) =>
            (Let(ab, rhs, Let(out, Rhs.If(c, abortBranch, rest2), tail)), pid)
          }
        case Let(caught, rhs @ Rhs.Call("fx_yield_catch", List(pid), true), rest) =>
          rest match
            case Let(out, Rhs.If(c, catchBranch, elseBranch), tail) if isVar(c, caught) =>
              rewriteYld(elseBranch).map { eb2 =>
                (Let(caught, rhs, Let(out, Rhs.If(c, catchBranch, eb2), tail)), pid)
              }
            case _ => None
        case _ => None
      go(body)

    /** Splitting expressions. */

    private def rhsHasYield(rhs: Rhs): Boolean = rhs match
      case Rhs.Call(f, _, runtime) => !runtime && !nonYieldingSet(f)
      case _: Rhs.CallClosure      => true
      case _: Rhs.CallTable        => true
      case Rhs.Catch(f, _)         => !nonYieldingSet(f)
      case Rhs.If(_, t, f)         => exprHasYield(t) || exprHasYield(f)
      case Rhs.Switch(_, cases)    => cases.exists((_, c) => exprHasYield(c))
      case _                       => false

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

    private def splitExpr(fnName: String, e: Expr, rt: CType): Expr = e match
      case Ret(_)            => e
      case Dup(x, b)         => Dup(x, splitExpr(fnName, b, rt))
      case Drop(x, b)        => Drop(x, splitExpr(fnName, b, rt))
      case Let(x, rhs, body) =>
        val rhsSplit = splitBranches(fnName, rhs, x.ctype)
        rhsSplit match
          case catchRhs @ Rhs.Catch(_, _) =>
            if isCapturingBody(body) then splitCapturingCatch(fnName, x, catchRhs, body, rt)
            else if rhsHasYield(catchRhs) && body != Ret(x) then
              splitGeneric(fnName, x, catchRhs, body, rt, fromCatch = true)
            else Let(x, catchRhs, splitExpr(fnName, body, rt))
          case _ =>
            if rhsHasYield(rhsSplit) && body != Ret(x) then
              splitGeneric(fnName, x, rhsSplit, body, rt, fromCatch = false)
            else Let(x, rhsSplit, splitExpr(fnName, body, rt))

    private def isCapturingBody(body: Expr): Boolean =
      def walk(e: Expr): Boolean = e match
        case Let(_, rhs, b) if isWordExtract(rhs)                                                       => walk(b)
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
        fromCatch: Boolean
    ): Expr =
      val (tag, live) = liveAndTag(x, body)
      val cont = splitExpr(fnName, body, rt)
      val frame = makeFrame(fnName, tag, x, cont, live, rt, fromCatch)
      frames(tag) = frame
      val wrap = wrapFrame(tag, live)
      Let(x, rhs, wrapOnYield(rt, wrap)(cont))

    private def splitCapturingCatch(fnName: String, x: Var, rhs: Rhs.Catch, body: Expr, rt: CType): Expr =
      val (tag, live) = liveAndTag(x, body)
      val wrap = wrapFrame(tag, live)
      val rewritten = rewriteCapturing(body, wrap).map(_._1).getOrElse(body)
      val bodyFinal = splitExpr(fnName, rewritten, rt)
      val frame = makeCapturingFrame(fnName, tag, x, bodyFinal, live, rt)
      frames(tag) = frame
      Let(x, rhs, bodyFinal)

    private def makeDispatcher(): Fn =
      val k: Var = Var("fx.resume.k", CType.Boxed)
      val wArg: Var = Var("fx.resume.w.arg", CType.Witness)
      val arg: Var = Var("fx.resume.arg", CType.Slot(wArg.name))
      val wRet: Var = Var("fx.resume.w.ret", CType.Witness)
      val retT = CType.Slot(wRet.name)
      val doneOut = fresh("done", retT)
      val done = Let(doneOut, Rhs.Move(arg), Ret(doneOut))
      val cases = (doneTag -> done) :: frames.toList.map { (tag, f) =>
        val out = fresh("out", retT)
        tag -> Let(out, Rhs.Call(f.name, List(k, wArg, arg, wRet), runtime = false), Ret(out))
      }
      val res = fresh("res", retT)
      Fn(resume, List(k, wArg, arg, wRet), retT, Let(res, Rhs.Switch(k, cases), Ret(res)))

    def run(): List[Fn] =
      val split = original.map(f =>
        if nonYieldingSet(f.name) then f else f.copy(body = splitExpr(f.name, f.body, f.ret))
      )
      val usesResume = split.exists(f =>
        Core.lets(f.body).exists {
          case (_, Rhs.Call(`resume`, _, false)) => true
          case (_, Rhs.Catch(`resume`, _))       => true
          case _                                 => false
        }
      )
      val all = split ++ frames.values.toList
      if usesResume then all :+ makeDispatcher() else all
