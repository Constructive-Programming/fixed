package fixed.backend

import scala.annotation.tailrec

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Let, Ret}

/** Bounded self-inlining and dominating pure-call sharing for recursive functions.
  *
  * After specialisation, fold/unfold fusion, closure copy specialisation and flat-value spreading, a small
  * deterministic scalar-returning self-recursive function with non-tail self-calls (ordinary recursion and fused
  * tree fold/unfold recurrences alike) is expanded by a bounded number of levels under strict code-growth limits:
  *   - every argument is already an ANF [[Atom]], so arguments are evaluated once in their original order;
  *   - tail self-calls are never inlined, keeping `EmitLLVM`'s constant-stack `br label %loop` jumps and loop
  *     recognisers (`Lanes`, `Rows`, `LoopHints`) intact;
  *   - selective continuation splitting pushes a sibling self-call continuation across a base/recursive `If`, keeping
  *     base-case branches unexpanded (linear code growth) while placing recursive-branch self-calls in dominating scope;
  *   - a dominating self-call with provably equal symbolic arguments (including modular integer affine offsets across
  *     wrapping, `Exact` and non-trapping `Checked` `Add`/`Sub`, and immediate `Con`/`Field` projections) is shared by
  *     `Move`: because the earlier call strictly dominates the later one and the function is deterministic and
  *     side-effect-free (no IO, mutation, heap allocation, handlers, continuations or affine/linear resources), any
  *     trap, arithmetic abort or divergence has already occurred at the first call, and reaching the second guarantees
  *     the same scalar result without reordering any check or effect.
  *
  * A function that calls itself only through a partner is joined with it first ([[Partners]]), and then may walk a list
  * or a tree, so that its self-calls get parts of a parameter: the pass runs before demands are inferred and references
  * counted ([[Rc]]), so the expanded body owns or borrows each part by the same rules. Each call left in it first tests
  * for a leaf, whose code runs in place of the call. A walk that calls itself directly stays as it is: its calls may be
  * the sides of a fork, and the report says of each why not ([[Forks]]).
  *
  * Turned off with `--no-recursive-inline` (`Mode.recursiveInline = false`) for differential testing and measurement.
  */
private[backend] object RecursiveInline:

  /** Maximum original body size (Core `let`s) eligible for bounded self-inlining. */
  val maxOriginalLets: Int = 48

  /** Maximum non-tail self-calls in the original body. */
  val maxOriginalSelfCalls: Int = 4

  /** Hard cap on expanded body size (Core `let`s) to avoid icache and register-pressure regressions. */
  val maxExpandedLets: Int = 160

  /** Maximum expansion rounds (2 rounds = up to 3 recursive levels in the body). */
  val maxRounds: Int = 2

  /** Maximum size of the code for a leaf that runs in place of a call. */
  private val maxLeafLets: Int = 4

  /** Maximum body size after round 1 to allow a second expansion round. */
  private val maxRound2StartLets: Int = 64

  /** Maximum size of a continuation `rest` duplicated into a base-case branch during splitting. */
  private val maxSplitRestLets: Int = 24

  /** Pure scalar runtime helpers allowed inside deterministic pure functions. */
  private val pureRuntime: Set[String] =
    Set(
      FlatValues.join,
      FlatValues.word,
      "fx_max",
      "fx_u64_to_f64",
      "fx_u64_to_f32",
      "fx_f64_to_u64",
      "fx_f32_to_u64"
    )

  /** Expand eligible self-recursive functions in `fns`.
    *
    * @param inFip    the functions that run in a `fip fn` (top-level or nested); skipped
    * @param tracked  whether a variable's source type carries an affine or linear resource obligation
    * @param onFresh  metadata hook copying source type/span from an original binder to its fresh alpha-renamed copy
    * @param running  the functions that run, of those given
    */
  def apply(
      fns: List[Fn],
      inFip: Set[String] = Set.empty,
      tracked: String => Boolean = _ => false,
      onFresh: (Var, Var) => Unit = (_, _) => (),
      running: List[Fn] => Set[String] = _.map(_.name).toSet
  ): List[Fn] =
    val indirect = Core.indirectEntries(fns) + "main"
    val pure = deterministicPure(fns, tracked)
    val whole = (f: String) => pure(f) && !indirect(f) && !inFip(f) && !Forks.lane(f)
    val partners = Partners(fns, running(fns), tracked, onFresh, whole)
    fns.map { f =>
      val joined = partners.joined(f)
      val walks = joined ne f
      if eligible(joined, pure, indirect, inFip) && (walks || boxedParamsInvariant(f)) then
        expand(joined, walks, onFresh)
      else f
    }

  /** Functions that call themselves only through another one: the code of a closure, through the function that calls it
    * ([[Dispatch]]), or what follows an operation, through the copy that it is of ([[LocalClauses]]).
    *
    * @param runs  the functions that run
    * @param whole whether a function may be joined with another
    */
  final private class Partners(
      fns: List[Fn],
      runs: Set[String],
      tracked: String => Boolean,
      onFresh: (Var, Var) => Unit,
      whole: String => Boolean
  ) extends YieldRests.Moving(fns, tracked, onFresh, 'p'):
    private val callers =
      fns.filter(f => runs(f.name)).flatMap(f => Core.callees(f.body).map(_ -> f.name)).groupMap(_._1)(_._2)

    /** `f`, if it does not call itself, with the code of its partners, which call it and which nothing else calls, in place
      * of their calls.
      */
    def joined(f: Fn): Fn =
      val partners =
        if whole(f.name) && !hasSelfCall(f.body, f.name) then
          Core.callees(f.body).filter(g => g != f.name && whole(g) && of(byName(g), f.name))
        else Set.empty[String]
      def put(e: Expr): Expr = e match
        case Let(x, Rhs.Call(g, as, false), b) if partners(g) =>
          val code = renamed(byName(g).body, byName(g).params.map(_.name).zip(as).toMap)
          if b == Ret(x) then code
          else
            LocalClauses.onto(code)(a =>
              if YieldRests.dead(a, x.ctype) then Ret(a) else Let(x, Rhs.Move(a), put(Needs.instead(b, x, code)))
            )
        case Let(x, rhs, b) => Let(x, rhs.mapBranches(put), put(b))
        case _              => e
      if partners.isEmpty then f else f.copy(body = put(f.body))

    private def of(g: Fn, f: String): Boolean =
      callers.get(g.name).contains(List(f)) && hasSelfCall(g.body, f) && !hasSelfCall(g.body, g.name) &&
        Core.lets(g.body).sizeIs <= maxOriginalLets

  /** Whether `t` is an uncounted scalar, immediate, or tuple of such words (no references, slots, witnesses, tables, or holes). */
  private def scalarLike(t: CType): Boolean =
    t match
      case _: CType.Int | _: CType.Float | CType.Bool | CType.Unit | _: CType.Imm => true
      case CType.Words(ts)                                                        => ts.forall(scalarLike)
      case _                                                                      => false

  /** Whether `t` is admissible as a parameter or local binder of a read-only deterministic function. */
  private def readOnlyType(t: CType): Boolean = scalarLike(t) || t == CType.Boxed

  /** Greatest fixed point of deterministic, read-only, non-allocating, non-resource, non-effectful functions. */
  private[backend] def deterministicPure(fns: List[Fn], tracked: String => Boolean): Set[String] =
    val byName = fns.map(f => f.name -> f).toMap
    val base = fns.collect {
      case f
          if scalarLike(f.ret) &&
            f.params.forall(p => readOnlyType(p.ctype) && !tracked(p.name)) &&
            Core.lets(f.body).forall((x, _) => readOnlyType(x.ctype) && !tracked(x.name)) =>
        f.name
    }.toSet
    def okRhs(x: Var, rhs: Rhs, pure: Set[String]): Boolean =
      rhs match
        case _: Rhs.Move | _: Rhs.Prim | _: Rhs.If | _: Rhs.Switch | _: Rhs.Panic => true
        case _: Rhs.Con                                                           => x.ctype.immediate
        case Rhs.Field(_, _, past)                                                => past.witnesses.isEmpty
        case Rhs.Call(g, _, false)                                                => pure(g)
        case Rhs.Call(g, _, true)                                                 => pureRuntime(g)
        case _                                                                    => false
    Core.fix(base)(pure =>
      pure.filter(name => Core.lets(byName(name).body).forall((x, rhs) => okRhs(x, rhs, pure)))
    )

  /** Whether `f` is an eligible self-recursive candidate. */
  private def eligible(
      f: Fn,
      pure: Set[String],
      indirect: Set[String],
      inFip: Set[String]
  ): Boolean =
    if !pure(f.name) || indirect(f.name) || inFip(f.name) || Forks.lane(f.name) then false
    else
      val lets = Core.lets(f.body)
      val nonTail = countNonTailSelfCalls(f.body, f.name, inTail = true)

      /** Leave single recurrences intact so LLVM can turn reductions into constant-stack loops.
        * There is no sibling call to share in a unary fold.
        */
      nonTail >= 2 && nonTail <= maxOriginalSelfCalls &&
      lets.sizeIs <= maxOriginalLets &&
      Core.returnsAs(f.body, f.ret)

  /** Whether every `CType.Boxed` parameter is passed unchanged (possibly via `Move` aliases) to every self-call, as a
    * fused `unfoldN`'s `end` value is, and a part of a tree is not.
    */
  private def boxedParamsInvariant(f: Fn): Boolean =
    val boxed = f.params.zipWithIndex.filter(_._1.ctype == CType.Boxed)
    if boxed.isEmpty then true
    else
      val aliases = Core.lets(f.body).foldLeft(f.params.map(p => p.name -> p.name).toMap) {
        case (m, (x, Rhs.Move(v: Var))) if m.contains(v.name) => m.updated(x.name, m(v.name))
        case (m, _)                                           => m
      }
      Core.lets(f.body).forall {
        case (_, Rhs.Call(g, args, false)) if g == f.name =>
          args.size == f.params.size && boxed.forall { (p, i) =>
            args(i) match
              case v: Var => aliases.get(v.name).contains(p.name)
              case _      => false
          }
        case _ => true
      }

  /** Number of non-tail self-calls to `target` in `e`. */
  private def countNonTailSelfCalls(e: Expr, target: String, inTail: Boolean): Int =
    e match
      case Ret(_)                                             => 0
      case Expr.Dup(_, b)                                     => countNonTailSelfCalls(b, target, inTail)
      case Expr.Drop(_, b)                                    => countNonTailSelfCalls(b, target, inTail)
      case Let(x, Rhs.Call(g, _, false), rest) if g == target =>
        val here = if inTail && rest == Ret(x) then 0 else 1
        here + countNonTailSelfCalls(rest, target, inTail)
      case Let(x, rhs, rest) =>
        val branchTail = inTail && rest == Ret(x)
        Core.branches(rhs).map(countNonTailSelfCalls(_, target, branchTail)).sum +
          countNonTailSelfCalls(rest, target, inTail)

  /** Whether `e` calls `target`, branches included. */
  private[backend] def hasSelfCall(e: Expr, target: String): Boolean =
    Core.lets(e).exists {
      case (_, Rhs.Call(g, _, false)) => g == target
      case _                          => false
    }

  /** Symbolic values for dominating pure-call sharing and constant/redundant-guard simplification. */
  private enum SymVal:
    case Const(value: BigInt, bits: Int, signed: Boolean)
    case BoolConst(value: Boolean)
    case FloatBits(rawBits: Long, width: Int)
    case Affine(base: SymVal, offset: BigInt, bits: Int, signed: Boolean)
    case ImmCon(tag: Int, ctype: CType.Imm, fields: List[SymVal], fieldTypes: List[CType])
    case ImmField(obj: SymVal, slot: Int, ctype: CType)
    case Exact(atom: Atom)

  /** A normalized pure comparison predicate over symbolic values. */
  final private case class Cmp(op: PrimOp, lhs: SymVal, rhs: SymVal)

  /** Dominating symbolic environment along the current control-flow path. */
  final private case class Env(
      vals: Map[String, SymVal] = Map.empty,
      cmps: Map[String, Cmp] = Map.empty,
      orFacts: Map[String, List[Cmp]] = Map.empty,
      andFacts: Map[String, List[Cmp]] = Map.empty,
      knownBool: Map[Cmp, Boolean] = Map.empty,
      knownVar: Map[String, Boolean] = Map.empty,
      avail: Map[List[SymVal], Var] = Map.empty
  ):
    def sym(a: Atom): SymVal =
      a match
        case v: Var                                => vals.getOrElse(v.name, SymVal.Exact(v))
        case Atom.IntC(v, CType.Int(bits, signed)) => SymVal.Const(mask(v, bits), bits, signed)
        case Atom.BoolC(b)                         => SymVal.BoolConst(b)
        case Atom.FloatC(v, CType.Float(32))       =>
          SymVal.FloatBits(java.lang.Float.floatToRawIntBits(v.toFloat).toLong, 32)
        case Atom.FloatC(v, CType.Float(64)) =>
          SymVal.FloatBits(java.lang.Double.doubleToRawLongBits(v.toDouble), 64)
        case other => SymVal.Exact(other)

    def bind(x: Var, rhs: Rhs): Env =
      rhs match
        case Rhs.Move(a) if x.ctype == a.tpe =>
          val sv = sym(a)
          val kv = a match
            case v: Var        => knownVar.get(v.name).map(x.name -> _)
            case Atom.BoolC(b) => Some(x.name -> b)
            case _             => None
          val cmp = a match
            case v: Var => cmps.get(v.name).map(x.name -> _)
            case _      => None
          copy(vals = vals.updated(x.name, sv), cmps = cmps ++ cmp, knownVar = knownVar ++ kv)
        case Rhs.Prim(op, List(a, b)) =>
          bindBinPrim(x, op, a, b)
        case Rhs.Prim(PrimOp.Not, List(a)) =>
          evalCond(a) match
            case Some(b) =>
              copy(vals = vals.updated(x.name, SymVal.BoolConst(!b)), knownVar = knownVar.updated(x.name, !b))
            case None =>
              a match
                case v: Var =>
                  cmps.get(v.name).flatMap(c => negateOp(c.op).map(no => c.copy(op = no))) match
                    case Some(nc) => copy(cmps = cmps.updated(x.name, nc))
                    case None     => this
                case _ => this
        case Rhs.Con(tag, fields) =>
          x.ctype match
            case imm: CType.Imm =>
              copy(vals = vals.updated(x.name, SymVal.ImmCon(tag, imm, fields.map(sym), fields.map(_.tpe))))
            case _ => this
        case Rhs.Field(obj, slot, past) if past.witnesses.isEmpty =>
          obj.tpe match
            case CType.Imm(_, tagged) =>
              val ov = sym(obj)
              val sv = ov match
                case SymVal.ImmCon(_, _, fs, fts) =>
                  val idx = Layout.offsets(fts, tagged).indexOf(slot)
                  if idx >= 0 && idx < fs.size && fts(idx) == x.ctype then fs(idx)
                  else SymVal.ImmField(ov, slot, x.ctype)
                case _ => SymVal.ImmField(ov, slot, x.ctype)
              copy(vals = vals.updated(x.name, sv))
            case _ => this
        case Rhs.If(c1: Var, Ret(Atom.BoolC(true)), Let(c2, rhs2, Ret(c2r))) if c2r == c2 =>
          bindShortCircuit(x, c1, c2, rhs2, isOr = true)
        case Rhs.If(c1: Var, Let(c2, rhs2, Ret(c2r)), Ret(Atom.BoolC(false))) if c2r == c2 =>
          bindShortCircuit(x, c1, c2, rhs2, isOr = false)
        case _ => this

    private def bindShortCircuit(x: Var, c1: Var, c2: Var, rhs2: Rhs, isOr: Boolean): Env =
      val fs = cmps.get(c1.name).toList ++ bind(c2, rhs2).cmps.get(c2.name).toList
      if fs.isEmpty then this
      else if isOr then copy(orFacts = orFacts.updated(x.name, fs))
      else copy(andFacts = andFacts.updated(x.name, fs))

    private def bindBool(x: Var, res: Boolean, cmpOpt: Option[Cmp]): Env =
      copy(
        vals = vals.updated(x.name, SymVal.BoolConst(res)),
        cmps = cmpOpt.fold(cmps)(c => cmps.updated(x.name, c)),
        knownVar = knownVar.updated(x.name, res)
      )

    private def bindBinPrim(x: Var, op: PrimOp, a: Atom, b: Atom): Env =
      val (sa, sb) = (sym(a), sym(b))
      def baseOp(p: PrimOp): Option[PrimOp] =
        p match
          case PrimOp.Add | PrimOp.Sub        => Some(p)
          case PrimOp.Exact(inner)            => baseOp(inner)
          case PrimOp.Checked(inner, _, _, _) => baseOp(inner)
          case _                              => None
      (baseOp(op), x.ctype) match
        case (Some(bop), CType.Int(bits, signed)) if a.tpe == x.ctype && b.tpe == x.ctype =>
          val sv = addOrSubSym(sa, sb, bits, signed, isSub = bop == PrimOp.Sub)
          sv.fold(this)(v => copy(vals = vals.updated(x.name, v)))
        case _ =>
          (op, x.ctype) match
            case (cmp @ (PrimOp.Eq | PrimOp.Ne | PrimOp.Lt | PrimOp.Le | PrimOp.Gt | PrimOp.Ge), CType.Bool)
                if !isFloat(a.tpe) && !isFloat(b.tpe) =>
              val c = Cmp(cmp, sa, sb)
              evalCmp(cmp, sa, sb).orElse(lookupCmp(c)) match
                case Some(res) => bindBool(x, res, Some(c))
                case None      => copy(cmps = cmps.updated(x.name, c))
            case _ => this

    def evalCond(c: Atom): Option[Boolean] =
      c match
        case Atom.BoolC(b) => Some(b)
        case v: Var        =>
          knownVar.get(v.name).orElse(vals.get(v.name).collect { case SymVal.BoolConst(b) => b })
            .orElse(cmps.get(v.name).flatMap(lookupCmp))
        case _ => None

    private def lookupCmp(c: Cmp): Option[Boolean] =
      knownBool.get(c)
        .orElse(negateOp(c.op).flatMap(no => knownBool.get(c.copy(op = no)).map(!_)))
        .orElse(swapOp(c.op).flatMap(so => knownBool.get(Cmp(so, c.rhs, c.lhs))))

    def assume(c: Atom, value: Boolean): Env =
      c match
        case v: Var =>
          val extra =
            cmps.get(v.name).toList.map(_ -> value) ++
              (if !value then orFacts.getOrElse(v.name, Nil).map(_ -> false) else Nil) ++
              (if value then andFacts.getOrElse(v.name, Nil).map(_ -> true) else Nil)
          copy(knownVar = knownVar.updated(v.name, value), knownBool = knownBool ++ extra)
        case _ => this

    def withCall(key: List[SymVal], x: Var): Env =
      if avail.contains(key) then this else copy(avail = avail.updated(key, x))

  private def mask(v: BigInt, bits: Int): BigInt = v & ((BigInt(1) << bits) - 1)

  private def asSigned(v: BigInt, bits: Int): BigInt =
    val half = BigInt(1) << (bits - 1)
    val m = mask(v, bits)
    if m >= half then m - (BigInt(1) << bits) else m

  private def affine(base: SymVal, offset: BigInt, bits: Int, signed: Boolean): SymVal =
    val m = mask(offset, bits)
    if m == 0 then base else SymVal.Affine(base, m, bits, signed)

  private def isFloat(t: CType): Boolean =
    t match
      case _: CType.Float => true
      case _              => false

  private def splitAffine(s: SymVal): Option[(SymVal, BigInt)] =
    s match
      case SymVal.Affine(b, o, _, _)                                                      => Some((b, o))
      case _: SymVal.Const | _: SymVal.BoolConst | _: SymVal.FloatBits | _: SymVal.ImmCon => None
      case other                                                                          => Some((other, BigInt(0)))

  private def addOrSubSym(a: SymVal, b: SymVal, bits: Int, signed: Boolean, isSub: Boolean): Option[SymVal] =
    val sign = if isSub then BigInt(-1) else BigInt(1)
    (a, b) match
      case (SymVal.Const(c1, _, _), SymVal.Const(c2, _, _)) =>
        Some(SymVal.Const(mask(c1 + sign * c2, bits), bits, signed))
      case (x, SymVal.Const(c, _, _)) =>
        splitAffine(x).map((r, o) => affine(r, o + sign * c, bits, signed))
      case (SymVal.Const(c, _, _), x) if !isSub =>
        splitAffine(x).map((r, o) => affine(r, o + c, bits, signed))
      case (x, y) if isSub =>
        for
          (r1, o1) <- splitAffine(x)
          (r2, o2) <- splitAffine(y) if r1 == r2
        yield SymVal.Const(mask(o1 - o2, bits), bits, signed)
      case _ => None

  private def evalCmp(op: PrimOp, a: SymVal, b: SymVal): Option[Boolean] =
    (a, b) match
      case (SymVal.Const(v1, w1, s1), SymVal.Const(v2, w2, s2)) if w1 == w2 && s1 == s2 =>
        val (l, r) = if s1 then (asSigned(v1, w1), asSigned(v2, w1)) else (mask(v1, w1), mask(v2, w1))
        op match
          case PrimOp.Eq => Some(l == r)
          case PrimOp.Ne => Some(l != r)
          case PrimOp.Lt => Some(l < r)
          case PrimOp.Le => Some(l <= r)
          case PrimOp.Gt => Some(l > r)
          case PrimOp.Ge => Some(l >= r)
          case _         => None
      case (x, y) if x == y =>
        op match
          case PrimOp.Eq | PrimOp.Le | PrimOp.Ge => Some(true)
          case PrimOp.Ne | PrimOp.Lt | PrimOp.Gt => Some(false)
          case _                                 => None
      case _ => None

  private def negateOp(op: PrimOp): Option[PrimOp] =
    op match
      case PrimOp.Eq => Some(PrimOp.Ne)
      case PrimOp.Ne => Some(PrimOp.Eq)
      case PrimOp.Lt => Some(PrimOp.Ge)
      case PrimOp.Ge => Some(PrimOp.Lt)
      case PrimOp.Le => Some(PrimOp.Gt)
      case PrimOp.Gt => Some(PrimOp.Le)
      case _         => None

  private def swapOp(op: PrimOp): Option[PrimOp] =
    op match
      case PrimOp.Eq => Some(PrimOp.Eq)
      case PrimOp.Ne => Some(PrimOp.Ne)
      case PrimOp.Lt => Some(PrimOp.Gt)
      case PrimOp.Gt => Some(PrimOp.Lt)
      case PrimOp.Le => Some(PrimOp.Ge)
      case PrimOp.Ge => Some(PrimOp.Le)
      case _         => None

  /** Bounded expansion driver for one eligible function `f`. One that `walks` was joined with its partners: it had no fork
    * to keep, and its calls may first test for a leaf.
    */
  private def expand(f: Fn, walks: Boolean, onFresh: (Var, Var) => Unit): Fn =
    val origBody = f.body
    val ids = Iterator.from(1)

    def freshVar(from: Var): Var =
      val base = from.name.takeWhile(_ != '$')
      val v: Var = Var(s"$base$$ri${ids.next()}", from.ctype)
      onFresh(from, v)
      v

    def freshNamed(base: String, t: CType): Var = Var(s"$base$$ri${ids.next()}", t)

    def rename(e: Expr, sub: Map[Var, Atom]): Expr =
      Needs.copied(renaming(e, sub, _))

    def renaming(e: Expr, sub: Map[Var, Atom], named: (Var, Var) => Unit): Expr =
      def subAtom(a: Atom): Atom =
        a match
          case v: Var => sub.getOrElse(v, v)
          case other  => other
      def subVar(v: Var): Var =
        sub.get(v) match
          case Some(nv: Var) => nv
          case _             => v
      e match
        case Ret(a)          => Ret(subAtom(a))
        case Expr.Dup(x, b)  => Expr.Dup(subVar(x), renaming(b, sub, named))
        case Expr.Drop(x, b) => Expr.Drop(subVar(x), renaming(b, sub, named))
        case Let(x, r, b)    =>
          val nx = freshVar(x)
          named(x, nx)
          Let(nx, r.mapAtoms(subAtom).mapBranches(renaming(_, sub, named)), renaming(b, sub.updated(x, nx), named))

    final case class RoundState(expanded: Int = 0, shared: Int = 0, aborted: Boolean = false, steps: Int = 0):
      def tick: RoundState =
        val next = steps + 1
        if next > maxExpandedLets * 4 then copy(aborted = true, steps = next)
        else copy(steps = next)
      def incExpanded: RoundState = copy(expanded = expanded + 1)
      def incShared: RoundState = copy(shared = shared + 1)

    final case class WalkCtx(expandLeft: Int, retType: CType, inTail: Boolean)
    final case class SpliceCtx(x: Var, rest: Expr, innerExpand: Int, restExpand: Int, retType: CType, inTail: Boolean)

    final class Round(allowShare: Boolean):
      private val paramTypes = f.params.map(_.ctype)

      private def isSelfCall(g: String, args: List[Atom], x: Var): Boolean =
        g == f.name && args.size == f.params.size && args.map(_.tpe) == paramTypes && x.ctype == f.ret

      private def callKeyAndHit(env: Env, args: List[Atom]): (List[SymVal], Option[Var]) =
        val key = args.map(env.sym)
        (key, if allowShare then env.avail.get(key) else None)

      private def knownBranch(env: Env, cond: Atom, thenB: Expr, elseB: Expr): Option[Expr] =
        env.evalCond(cond).map(b => if b then thenB else elseB)

      private def liftRc(e: Expr, cont: Expr => (Expr, RoundState)): (Expr, RoundState) =
        e match
          case Expr.Dup(v, b)  => val (nb, s) = cont(b); (Expr.Dup(v, nb), s)
          case Expr.Drop(v, b) => val (nb, s) = cont(b); (Expr.Drop(v, nb), s)
          case _               => cont(e)

      def run(body: Expr): Option[(Expr, Int, Int)] =
        val (out, st) = walk(body, Env(), WalkCtx(1, f.ret, inTail = true), RoundState())
        if !st.aborted && (st.expanded > 0 || st.shared > 0) && Core.lets(out).sizeIs <= maxExpandedLets then
          Some((out, st.expanded, st.shared))
        else None

      private def walkRhs(
          rhs: Rhs,
          env: Env,
          expandLeft: Int,
          xType: CType,
          branchTail: Boolean,
          st: RoundState
      ): (Rhs, RoundState) =
        val bctx = WalkCtx(expandLeft, xType, branchTail)
        rhs match
          case Rhs.If(cond, thenB, elseB) =>
            val (nt, st1) = walk(thenB, env.assume(cond, value = true), bctx, st)
            val (ne, st2) = walk(elseB, env.assume(cond, value = false), bctx, st1)
            (Rhs.If(cond, nt, ne), st2)
          case Rhs.Switch(s, cases) =>
            val (ncases, st1) = cases.foldLeft((List.empty[(Int, Expr)], st)) { case ((acc, cur), (tag, body)) =>
              val (nb, next) = walk(body, env, bctx, cur)
              ((tag, nb) :: acc, next)
            }
            (Rhs.Switch(s, ncases.reverse), st1)
          case other => (other, st)

      private def walkLetDefault(
          x: Var,
          rhs: Rhs,
          rest: Expr,
          env: Env,
          ctx: WalkCtx,
          bindEnv: Boolean,
          st: RoundState
      ): (Expr, RoundState) =
        val (nrhs, st1) = walkRhs(rhs, env, ctx.expandLeft, x.ctype, ctx.inTail && rest == Ret(x), st)
        val nextEnv = if bindEnv then env.bind(x, nrhs) else env
        val (nr, st2) = walk(rest, nextEnv, ctx, st1)
        (Let(x, nrhs, nr), st2)

      private def walk(e: Expr, env: Env, ctx: WalkCtx, st0: RoundState): (Expr, RoundState) =
        val st = st0.tick
        if st.aborted then (e, st)
        else
          e match
            case Ret(_)                                                           => (e, st)
            case _: Expr.Dup | _: Expr.Drop                                       => liftRc(e, walk(_, env, ctx, st))
            case Let(x, Rhs.Call(g, args, false), rest) if isSelfCall(g, args, x) =>
              val (key, hit) = callKeyAndHit(env, args)
              hit match
                case Some(prev) =>
                  val (nr, st1) = walk(rest, env.bind(x, Rhs.Move(prev)), ctx, st.incShared)
                  (Let(x, Rhs.Move(prev), nr), st1)
                case None =>
                  val isTail = ctx.inTail && rest == Ret(x)
                  if ctx.expandLeft > 0 && !isTail then
                    val inlined = rename(origBody, f.params.zip(args).toMap)
                    val after = Needs.instead(rest, x, inlined)
                    val sctx = SpliceCtx(x, after, ctx.expandLeft - 1, ctx.expandLeft, ctx.retType, ctx.inTail)
                    spliceInlined(inlined, env, sctx, st.incExpanded)
                  else
                    val (nr, st1) = walk(rest, env.withCall(key, x), ctx, st)
                    (Let(x, Rhs.Call(g, args, runtime = false), nr), st1)
            case Let(x, rhs @ Rhs.If(cond, thenB, elseB), rest) =>
              knownBranch(env, cond, thenB, elseB) match
                case Some(taken) =>
                  val (nt, st1) = walk(taken, env, WalkCtx(ctx.expandLeft, x.ctype, ctx.inTail && rest == Ret(x)), st)
                  spliceExpr(nt, x, rest, env, ctx, st1)
                case None =>
                  walkLetDefault(x, rhs, rest, env, ctx, bindEnv = false, st)
            case Let(x, rhs, rest) =>
              walkLetDefault(x, rhs, rest, env, ctx, bindEnv = true, st)

      /** Splice already-walked branch `taken` (after dead-branch elimination) into `Let(x, ..., rest)`. */
      private def spliceExpr(
          taken: Expr,
          x: Var,
          rest: Expr,
          env: Env,
          ctx: WalkCtx,
          st: RoundState
      ): (Expr, RoundState) =
        taken match
          case Ret(Atom.UnitC) if x.ctype != CType.Unit => (Ret(Atom.UnitC), st)
          case Ret(a) if rest == Ret(x)                 => (Ret(a), st)
          case Ret(a)                                   =>
            val mv = Rhs.Move(a)
            val (nr, st1) = walk(rest, env.bind(x, mv), ctx, st)
            (Let(x, mv, nr), st1)
          case Let(y, rhs, b) =>
            val (nb, st1) = spliceExpr(b, x, rest, env.bind(y, rhs), ctx, st)
            (Let(y, rhs, nb), st1)
          case _: Expr.Dup | _: Expr.Drop =>
            liftRc(taken, spliceExpr(_, x, rest, env, ctx, st))

      /** Walk and splice a freshly-renamed inlined copy of `origBody` into `Let(x, ..., rest)`.
        * When a spine `If` separates a base branch (0 self-calls) from a recursive branch (>= 1 self-calls)
        * and `rest` still contains a non-tail self-call, push `rest` into both branches (unexpanded in the
        * base branch, expanded in the recursive branch) so the recursive branch's self-calls dominate `rest`.
        */
      private def spliceInlined(inlined: Expr, env: Env, sctx: SpliceCtx, st0: RoundState): (Expr, RoundState) =
        val st = st0.tick
        if st.aborted then (Let(sctx.x, Rhs.Move(Core.zero(sctx.x.ctype)), sctx.rest), st)
        else
          def spliceStep(y: Var, rhs: Rhs, b: Expr): (Expr, RoundState) =
            val (nrhs, st1) = walkRhs(rhs, env, sctx.innerExpand, y.ctype, branchTail = false, st)
            val (nb, st2) = spliceInlined(b, env.bind(y, nrhs), sctx, st1)
            (Let(y, nrhs, nb), st2)

          inlined match
            case Ret(Atom.UnitC) if sctx.x.ctype != CType.Unit => (Ret(Atom.UnitC), st)
            case Ret(a)                                        =>
              val mv = Rhs.Move(a)
              val wctx = WalkCtx(sctx.restExpand, sctx.retType, sctx.inTail)
              val (nr, st1) = walk(sctx.rest, env.bind(sctx.x, mv), wctx, st)
              (Let(sctx.x, mv, nr), st1)
            case _: Expr.Dup | _: Expr.Drop =>
              liftRc(inlined, spliceInlined(_, env, sctx, st))
            case Let(y, rhs @ Rhs.If(cond, thenB, elseB), Ret(yr)) if yr == y =>
              knownBranch(env, cond, thenB, elseB) match
                case Some(taken) => spliceInlined(taken, env, sctx, st)
                case None        =>
                  val tRec = hasSelfCall(thenB, f.name)
                  val eRec = hasSelfCall(elseB, f.name)
                  val shouldSplit =
                    tRec != eRec &&
                      countNonTailSelfCalls(sctx.rest, f.name, sctx.inTail) >= 1 &&
                      Core.lets(sctx.rest).sizeIs <= maxSplitRestLets
                  if shouldSplit then
                    val out = freshNamed("ri", sctx.retType)
                    def branch(b: Expr, condVal: Boolean, isRec: Boolean, cur: RoundState): (Expr, RoundState) =
                      val bEnv = env.assume(cond, condVal)
                      if isRec then spliceInlined(b, bEnv, sctx, cur)
                      else
                        val nx = freshVar(sctx.x)
                        val nrest = rename(sctx.rest, Map(sctx.x -> nx))
                        spliceInlined(b, bEnv, sctx.copy(x = nx, rest = nrest, innerExpand = 0, restExpand = 0), cur)
                    val (nt, st1) = branch(thenB, condVal = true, isRec = tRec, st)
                    val (ne, st2) = branch(elseB, condVal = false, isRec = eRec, st1)
                    (Let(out, Rhs.If(cond, nt, ne), Ret(out)), st2)
                  else
                    val (nrhs, st1) = walkRhs(rhs, env, sctx.innerExpand, sctx.x.ctype, branchTail = false, st)
                    val (nr, st2) = walk(sctx.rest, env, WalkCtx(sctx.restExpand, sctx.retType, sctx.inTail), st1)
                    (Let(sctx.x, nrhs, nr), st2)
            case Let(y, Rhs.Call(g, args, false), b) if isSelfCall(g, args, y) =>
              val (key, hit) = callKeyAndHit(env, args)
              hit match
                case Some(prev) =>
                  val mv = Rhs.Move(prev)
                  val (nb, st1) = spliceInlined(b, env.bind(y, mv), sctx, st.incShared)
                  (Let(y, mv, nb), st1)
                case None =>
                  val (nb, st1) = spliceInlined(b, env.withCall(key, y), sctx, st)
                  (Let(y, Rhs.Call(g, args, runtime = false), nb), st1)
            case Let(y, rhs @ Rhs.If(cond, thenB, elseB), b) =>
              knownBranch(env, cond, thenB, elseB) match
                case Some(taken) => spliceInlined(spliceSimple(taken, y, b), env, sctx, st)
                case None        => spliceStep(y, rhs, b)
            case Let(y, rhs, b) =>
              spliceStep(y, rhs, b)

      /** Splice `prefix` into `Let(y, ..., k)` without walking yet (for short-circuit dead-branch collapse). */
      private def spliceSimple(prefix: Expr, y: Var, k: Expr): Expr =
        prefix match
          case Ret(a)          => Let(y, Rhs.Move(a), k)
          case Let(z, rhs, b)  => Let(z, rhs, spliceSimple(b, y, k))
          case Expr.Dup(z, b)  => Expr.Dup(z, spliceSimple(b, y, k))
          case Expr.Drop(z, b) => Expr.Drop(z, spliceSimple(b, y, k))

    val hadFork = !walks && Forks.hasSelfFork(f)
    def keepsFork(body: Expr): Boolean = !hadFork || Forks.hasSelfFork(f.copy(body = body))

    @tailrec
    def runRounds(cur: Expr, round: Int): Expr =
      val allow = round < maxRounds && (round == 0 || Core.lets(cur).sizeIs <= maxRound2StartLets)
      if !allow then cur
      else
        val step =
          Round(allowShare = true).run(cur).filter(r => keepsFork(r._1))
            .orElse(if hadFork then Round(allowShare = false).run(cur).filter(r => keepsFork(r._1)) else None)
        step match
          case Some((next, _, _)) => runRounds(next, round + 1)
          case None               => cur

    def leaf(e: Expr): Boolean = !hasSelfCall(e, f.name) && Core.lets(e).sizeIs <= maxLeafLets

    /** The parameter that says whether a call is for a leaf, and the code for each case. */
    val leaves = origBody match
      case Let(y, Rhs.Switch(p: Var, cases), Ret(r))
          if walks && r == y && p.ctype == CType.Boxed && f.params.contains(p) && cases.exists((_, c) => leaf(c)) =>
        Some(p -> cases)
      case _ => None

    /** `e` with the code for a leaf in place of each call that is for one, but for a call in tail position. */
    def tested(e: Expr, p: Var, cases: List[(Int, Expr)], inTail: Boolean): Expr = e match
      case Let(x, c @ Rhs.Call(g, args, false), b) if g == f.name && !(inTail && b == Ret(x)) =>
        val sub = f.params.zip(args).toMap[Var, Atom]
        val each = cases.map { (tag, code) =>
          val v = freshVar(x)
          tag -> (if leaf(code) then rename(code, sub) else Let(v, c, Ret(v)))
        }
        Let(x, Rhs.Switch(sub(p), each), tested(b, p, cases, inTail))
      case Let(x, rhs, b) =>
        Let(x, rhs.mapBranches(tested(_, p, cases, inTail && b == Ret(x))), tested(b, p, cases, inTail))
      case _ => e

    val out = runRounds(f.body, 0)
    if out == f.body then f
    else f.copy(body = leaves.fold(out)(tested(out, _, _, inTail = true)))
