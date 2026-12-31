package fixed.specificity

import scala.collection.immutable.IntMap

import fixed.ast.*
import fixed.core.*
import fixed.diagnostics.TextEdit
import fixed.typer.*

/** Value-flow and type-equality grouping for primitive `W119` candidates (`docs/plans/parameter-specificity.md` §1.2).
  *
  * Tracks each primitive parameter through locals, aliases, branches, capability member calls and the return
  * expression, grouping positions that must share a type through `Self` or unification.
  */
private[specificity] object SpecificityFlow:

  private val reservedPrimitiveCaps = Set("Numeric", "Integral", "LittleEndian")
  private val optInPrimitiveCaps = Set("Show", "ToFloat", "ToInteger")
  private val freshNamePool = List("N", "T", "A", "B", "C", "D", "W", "X", "Y", "Z")

  final private case class CapUse(cap: Type.CapRef, member: String, at: Int)

  final private case class FlowState(
      nextId: Int,
      parent: IntMap[Int],
      pinned: Set[Int],
      uses: IntMap[List[CapUse]]
  ):
    def fresh(isPinned: Boolean): (FlowState, Int) =
      val id = nextId
      (copy(nextId = id + 1, pinned = if isPinned then pinned + id else pinned), id)

    def find(x: Int): Int =
      @scala.annotation.tailrec
      def go(cur: Int): Int = parent.get(cur) match
        case Some(p) if p != cur => go(p)
        case _                   => cur
      go(x)

    def union(a: Int, b: Int): FlowState =
      val (ra, rb) = (find(a), find(b))
      if ra == rb then this
      else
        val (keep, drop) = if ra < rb then (ra, rb) else (rb, ra)
        val mergedUses = uses.getOrElse(keep, Nil) ++ uses.getOrElse(drop, Nil)
        val mergedPinned = if pinned(keep) || pinned(drop) then pinned + keep + drop else pinned
        copy(
          parent = parent.updated(drop, keep),
          pinned = mergedPinned,
          uses = uses.updated(keep, mergedUses).removed(drop)
        )

    def pin(x: Int): FlowState = copy(pinned = pinned + find(x))

    def addUse(x: Int, u: CapUse): FlowState =
      val r = find(x)
      copy(uses = uses.updated(r, uses.getOrElse(r, Nil) :+ u))

    def isPinned(x: Int): Boolean = pinned(find(x))

    def usesOf(x: Int): List[CapUse] = uses.getOrElse(find(x), Nil)

  private object FlowState:
    def initial(count: Int, pinLast: Boolean): FlowState =
      FlowState(count, IntMap.empty, if pinLast then Set(count - 1) else Set.empty, IntMap.empty)

  /** Build candidate groups for primitive parameters of `target.fn` used solely through capability members. */
  def primitiveGroups(target: ParameterSpecificity.FnTarget): List[ParameterSpecificity.CandidateGroup] =
    val state = target.state
    val symbols = state.symbols
    val fn = target.fn
    if symbols.refinementsOf(target.fnId).nonEmpty then Nil
    else
      val primParams: Map[Int, String] = target.valueParams.zipWithIndex.flatMap { (ps, idx) =>
        if symbols.refinementsOf(ps.id).nonEmpty then None
        else
          ps.info match
            case Type.PrimType(name) if Satisfaction.primitives(name) => Some(idx -> name)
            case _                                                    => None
      }.toMap

      if primParams.isEmpty then Nil
      else
        val retPrim = symbols(target.fnId).info.writtenFunction match
          case Type.ArrowType(_, Type.PrimType(name), _) if Satisfaction.primitives(name) => Some(name)
          case _                                                                          => None
        val retNode = fn.params.size
        val startUf = FlowState.initial(fn.params.size + 1, retPrim.isEmpty)
        val env0 = primParams.keys.map(i => fn.params(i).name -> i).toMap
        val (afterBody, bodyNode) = new FlowWalker(target).walk(fn.body.get, env0, startUf)
        val finalUf =
          if retPrim.isDefined then afterBody.union(bodyNode, retNode)
          else afterBody.pin(bodyNode)

        val groupsByRoot = primParams.keys.toList.sorted.groupBy(finalUf.find)
        val orderedRoots = primParams.keys.toList.sorted.map(finalUf.find).distinct
        val taken0 = usedUpperNames(symbols, fn)

        val (_, candidates) = orderedRoots.foldLeft((taken0, List.empty[ParameterSpecificity.CandidateGroup])) {
          case ((taken, acc), root) =>
            val pIndices = groupsByRoot(root).sorted
            val origName = primParams(pIndices.head)
            val samePrim = pIndices.forall(primParams(_) == origName)
            val includesRet = retPrim.contains(origName) && finalUf.find(retNode) == root
            val uses = finalUf.usesOf(root).sortBy(_.at)
            val hasReserved = uses.exists(u => reservedPrimitiveCaps(symbols.preludeName(u.cap.sym)))
            val minimalCaps = minimizeCaps(state, uses.map(_.cap).distinct)
            val needsNamed = pIndices.size + (if includesRet then 1 else 0) > 1
            val onlyOptIn =
              target.mode != SpecificityMode.All && !needsNamed &&
                minimalCaps.forall(c => optInPrimitiveCaps(symbols.preludeName(c.sym)))
            val allNameable = minimalCaps.nonEmpty && minimalCaps.forall(ParameterSpecificity.nameable(symbols, _))
            if finalUf.isPinned(root) || !samePrim || uses.isEmpty || hasReserved || onlyOptIn || !allNameable ||
              (target.isSelfRec && !ParameterSpecificity.selfCallsKeepParams(fn, pIndices))
            then (taken, acc)
            else
              val capsStr = minimalCaps.map(ParameterSpecificity.renderTypeForSource(symbols, _)).mkString(" + ")
              val (nextTaken, edits) =
                if !needsNamed then
                  val p = fn.params(pIndices.head)
                  (
                    taken,
                    List(TextEdit(ParameterSpecificity.trimmedTypeSpan(target.src, p.typeAnn.span), s"is $capsStr"))
                  )
                else
                  val tv = pickFreshName(taken)
                  val firstEdit =
                    TextEdit(
                      ParameterSpecificity.trimmedTypeSpan(target.src, fn.params(pIndices.head).typeAnn.span),
                      s"$tv is $capsStr"
                    )
                  val restEdits =
                    pIndices.tail.map(i =>
                      TextEdit(ParameterSpecificity.trimmedTypeSpan(target.src, fn.params(i).typeAnn.span), tv)
                    )
                  val retEdit =
                    Option.when(includesRet)(
                      TextEdit(ParameterSpecificity.trimmedTypeSpan(target.src, fn.returnType.get.span), tv)
                    ).toList
                  (taken + tv, firstEdit :: restEdits ++ retEdit)
              val memberNames = uses.map(_.member).distinct
              val reason =
                if needsNamed then
                  val verb = if memberNames.sizeIs == 1 then "preserves" else "preserve"
                  s"${ParameterSpecificity.formatWordList(memberNames)} $verb the receiver type"
                else
                  val verb = if memberNames.sizeIs == 1 then "requires" else "require"
                  s"${ParameterSpecificity.formatWordList(memberNames)} $verb only $capsStr"
              val group = ParameterSpecificity.CandidateGroup(
                paramIndices = pIndices,
                primarySpan = ParameterSpecificity.trimmedTypeSpan(target.src, fn.params(pIndices.head).typeAnn.span),
                origTypeLabel = origName,
                neededLabel = capsStr,
                reason = reason,
                edits = edits
              )
              (nextTaken, group :: acc)
        }
        candidates.reverse

  final private class FlowWalker(target: ParameterSpecificity.FnTarget):
    private type Env = Map[String, Int]
    private type Step = (FlowState, Int)

    private val state = target.state
    private val symbols = state.symbols
    private val fn = target.fn

    private def isLiteral(t: Tree): Boolean = t match
      case _: Trees.IntLit | _: Trees.FloatLit | _: Trees.BoolLit   => true
      case _: Trees.CharLit | _: Trees.StringLit | _: Trees.UnitLit => true
      case _                                                        => false

    private def walkList(trees: List[Tree], env: Env, uf: FlowState): (FlowState, List[Int]) =
      trees.foldLeft((uf, List.empty[Int])) { case ((cur, ns), item) =>
        val (next, node) = walk(item, env, cur)
        (next, ns :+ node)
      }

    private def pinList(trees: List[Tree], env: Env, uf: FlowState): Step =
      val (u1, nodes) = walkList(trees, env, uf)
      nodes.foldLeft(u1)(_.pin(_)).fresh(isPinned = true)

    def walk(t: Tree, env: Env, uf: FlowState): Step =
      t match
        case Trees.Ident(name, _) =>
          env.get(name).fold(uf.fresh(isPinned = true))(node => (uf, node))
        case lit if isLiteral(lit) =>
          uf.fresh(isPinned = true)
        case Trees.Ascribed(e, _: (Trees.Lane | Trees.Built), _) =>
          walk(e, env, uf)
        case Trees.Ascribed(e, _, _) =>
          val (u1, n) = walk(e, env, uf)
          (u1.pin(n), n)
        case b: Trees.Block                => walkStmts(b.stmts, env, uf)
        case d: Trees.DoExpr               => walkStmts(d.stmts, env, uf)
        case Trees.IfExpr(cond, th, el, _) =>
          val (u1, cn) = walk(cond, env, uf)
          val (u2, tn) = walk(th, env, u1.pin(cn))
          val (u3, en) = walk(el, env, u2)
          (u3.union(tn, en), tn)
        case m: Trees.MatchExpr =>
          val (u1, sn) = walk(m.scrutinee, env, uf)
          val simplePats = m.cases.forall(_.pattern match
            case _: (Trees.BinderPat | Trees.WildcardPat) => true
            case _                                        => false)
          val u2 = if simplePats then u1 else u1.pin(sn)
          val (u3, bodyNodes) = m.cases.foldLeft((u2, List.empty[Int])) { case ((cur, ns), c) =>
            val innerEnv = c.pattern match
              case Trees.BinderPat(n, _) if simplePats => env.updated(n, sn)
              case other                               => env -- ParameterSpecificity.patternBinders(other)
            val cur1 = c.guard.fold(cur) { g =>
              val (ug, gn) = walk(g, innerEnv, cur)
              ug.pin(gn)
            }
            val (cur2, bn) = walk(c.body, innerEnv, cur1)
            (cur2, bn :: ns)
          }
          bodyNodes match
            case Nil       => u3.fresh(isPinned = true)
            case h :: tail => (tail.foldLeft(u3)(_.union(h, _)), h)
        case l: Trees.LambdaExpr =>
          val (u1, _) = walk(l.body, env -- l.params.map(_.name), uf)
          u1.fresh(isPinned = true)
        case m: Trees.MethodCall =>
          walkMethodCall(env, uf, m, m.receiver, m.args.getOrElse(Nil))
        case s: Trees.StaticCall =>
          state.types.qualified(s) match
            case Some(mc) => walkMethodCall(env, uf, s, mc.receiver, mc.args.getOrElse(Nil))
            case None     => pinList(s.args.getOrElse(Nil), env, uf)
        case Trees.BinOp(_, l, r, _)                     => pinList(List(l, r), env, uf)
        case Trees.UnaryOp(_, a, _)                      => pinList(List(a), env, uf)
        case ParameterSpecificity.CallSite(callee, args) => walkCall(callee, args, env, uf)
        case h: Trees.HandleExpr                         =>
          val (u1, sn) = walk(h.subject, env, uf)
          val u2 = h.operationClauses.foldLeft(u1.pin(sn)) { (cur, c) =>
            val (uc, cn) = walk(c.body, env -- c.params.flatMap(ParameterSpecificity.patternBinders), cur)
            uc.pin(cn)
          }
          val u3 = h.returnClause.fold(u2) { r =>
            val (ur, rn) = walk(r.body, env -- ParameterSpecificity.patternBinders(r.param), u2)
            ur.pin(rn)
          }
          u3.fresh(isPinned = true)
        case other => pinList(Trees.children(other), env, uf)

    private def walkStmts(stmts: List[Tree], env: Env, uf: FlowState): Step =
      stmts match
        case Nil                        => uf.fresh(isPinned = true)
        case List(last)                 => walk(last, env, uf)
        case (l: Trees.LetExpr) :: rest =>
          val (u1, initNode) = walk(l.init, env, uf)
          val (u2, nextEnv) = l.pattern match
            case Trees.BinderPat(name, _) => (u1, env.updated(name, initNode))
            case other                    => (u1.pin(initNode), env -- ParameterSpecificity.patternBinders(other))
          walkStmts(rest, nextEnv, u2)
        case (d: Trees.DoBind) :: rest =>
          val (u1, eNode) = walk(d.expr, env, uf)
          walkStmts(rest, env -- ParameterSpecificity.patternBinders(d.pattern), u1.pin(eNode))
        case (f: Trees.FnDecl) :: rest =>
          val innerEnv = env -- f.params.map(_.name) - f.name
          val u1 = f.body.fold(uf) { b =>
            val (ub, bn) = walk(b, innerEnv, uf)
            ub.pin(bn)
          }
          walkStmts(rest, env - f.name, u1)
        case head :: rest =>
          val (u1, hn) = walk(head, env, uf)
          walkStmts(rest, env, u1.pin(hn))

    private def walkMethodCall(env: Env, uf: FlowState, call: Tree, recv: Tree, args: List[Tree]): Step =
      val (u1, rn) = walk(recv, env, uf)
      val (u2, argNodes) = walkList(args, env, u1)
      state.types.resolution(call) match
        case Some(Resolution.CapMember(_, memberId)) =>
          val rootId = state.members.identity(memberId)
          val rootCap = symbols(rootId).owner
          val capRef = instantiatedCapRef(state, recv, rootCap)
          val (mParams, mRet) = symbols(rootId).info.writtenFunction match
            case Type.ArrowType(lhs, rhs, _) => (Members.params(lhs), rhs)
            case other                       => (Nil, other)
          val u3 = argNodes.zipAll(mParams, -1, Type.NeverType).foldLeft(u2) { case (cur, (an, mp)) =>
            if an < 0 then cur
            else if mp == Type.SelfType(None) then cur.union(rn, an)
            else cur.pin(an)
          }
          val u4 = capRef.fold(u3.pin(rn))(cr => u3.addUse(rn, CapUse(cr, symbols(rootId).name, call.span.start)))
          if mRet == Type.SelfType(None) then (u4, rn)
          else u4.fresh(isPinned = true)
        case _ => argNodes.foldLeft(u2.pin(rn))(_.pin(_)).fresh(isPinned = true)

    private def walkCall(callee: Tree, args: List[Tree], env: Env, uf: FlowState): Step =
      val (u1, argNodes) = walkList(args, env, uf)
      ParameterSpecificity.resolveTopFn(symbols, callee, env.contains) match
        case Some(cid) if cid == target.fnId && target.isSelfRec =>
          val u2 = args.zip(argNodes).zipWithIndex.foldLeft(u1) { case (cur, ((a, an), idx)) =>
            val invariant = ParameterSpecificity.isSameParamIdent(fn, a, idx) &&
              env.get(fn.params(idx).name).contains(idx)
            if invariant then cur else cur.pin(an)
          }
          u2.fresh(isPinned = true)
        case Some(cid) if symbols.preludeName(cid) == "inspect" && argNodes.sizeIs == 1 =>
          (u1, argNodes.head)
        case Some(cid) =>
          symbols(cid).info.writtenFunction match
            case Type.ArrowType(lhs, rhs, _) =>
              val cParams = Members.params(lhs)
              val (u2, tpNodes) = argNodes.zip(cParams).foldLeft((u1, Map.empty[SymbolId, Int])) {
                case ((cur, seen), (an, Type.TypeRef(tp, Nil)))
                    if symbols(tp).kind == SymKind.TypeParam && symbols(tp).owner == cid =>
                  val bounds = Members.expandAliases(symbols, Members.boundsOf(state, tp))
                  val capRefs = bounds.collect { case c: Type.CapRef if c.names.isEmpty => c }
                  if capRefs.size != bounds.size || capRefs.isEmpty then (cur.pin(an), seen)
                  else
                    val withCaps =
                      capRefs.foldLeft(cur)((st, cr) => st.addUse(an, CapUse(cr, symbols(cid).name, callee.span.start)))
                    seen.get(tp) match
                      case Some(prev) => (withCaps.union(prev, an), seen)
                      case None       => (withCaps, seen.updated(tp, an))
                case ((cur, seen), (an, _)) => (cur.pin(an), seen)
              }
              rhs match
                case Type.TypeRef(tp, Nil) if tpNodes.contains(tp) => (u2, tpNodes(tp))
                case _                                             => u2.fresh(isPinned = true)
            case _ => argNodes.foldLeft(u1)(_.pin(_)).fresh(isPinned = true)
        case None =>
          val (u2, cn) = walk(callee, env, u1)
          argNodes.foldLeft(u2.pin(cn))(_.pin(_)).fresh(isPinned = true)

  private def instantiatedCapRef(state: TyperState, recv: Tree, rootCap: SymbolId): Option[Type.CapRef] =
    val params = state.symbols.typeParamsOf(rootCap)
    if params.isEmpty then Some(Type.CapRef(rootCap, Nil))
    else
      state.typeOf(recv).flatMap { rType =>
        val (s1, freshArgs) = state.freshVars(params.size)
        Satisfaction.holds(s1, rType, rootCap, freshArgs).flatMap { solved =>
          val zonked = freshArgs.map(solved.unifier.zonk)
          Option.when(zonked.forall(!_.unresolved))(Type.CapRef(rootCap, zonked))
        }
      }

  private def minimizeCaps(state: TyperState, caps: List[Type.CapRef]): List[Type.CapRef] =
    caps.filterNot(c =>
      caps.exists(other =>
        other != c && other.args.isEmpty && c.args.isEmpty && state.members.closure(other.sym).contains(c.sym.toInt)
      )
    )

  private def usedUpperNames(symbols: SymbolTable, fn: Trees.FnDecl): Set[String] =
    val inTree = Trees.subtrees(fn).collect {
      case Trees.TypeRef(n, _, _)       => n
      case Trees.CapRef(n, _, _)        => n
      case Trees.NamedAlias(n, _, _)    => n
      case Trees.EffectBound(n, _, _)   => n
      case Trees.StaticCall(q, _, _, _) => q
    }.toSet
    symbols.scope.keySet ++ symbols.prelude.keySet ++ fn.typeParamsHint.toSet ++ inTree

  private def pickFreshName(taken: Set[String]): String =
    freshNamePool.find(!taken.contains(_)).getOrElse {
      LazyList.from(1).map(i => s"N$i").find(!taken.contains(_)).get
    }
