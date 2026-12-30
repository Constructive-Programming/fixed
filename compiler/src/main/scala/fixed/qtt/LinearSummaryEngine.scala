package fixed.qtt

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.source.Span

/** Identity-keyed, bounded summary machinery for `LinearCheck` (Rule E3.5.b). Abstract values are
  * finite sets of callable heads; closure captures are merged per tree identity, and recursive call
  * states reach a monotone fixpoint over merged bindings. No AST structural hashing or nested value
  * structure is built.
  */
final private[qtt] class LinearSummaryEngine:
  private val treeIds = java.util.IdentityHashMap[Tree, java.lang.Integer]()
  private val treesById = mutable.ArrayBuffer.empty[Tree]
  private val usedNameCache = java.util.IdentityHashMap[Tree, Set[String]]()

  private val MaxSummaryStates = 4096
  private val MaxSummaryPasses = 512

  def treeId(t: Tree): Int =
    Option(treeIds.get(t)).fold {
      val id = treesById.size
      treesById += t
      treeIds.put(t, Integer.valueOf(id))
      id
    }(_.intValue())

  def treeOf(id: Int): Tree = treesById(id)

  /** Identifier names mentioned by a callable body; intersect the creation env to get captures. */
  private def usedNames(t: Tree): Set[String] =
    Option(usedNameCache.get(t)).getOrElse {
      val body = t match
        case f: Trees.FnLike     => f.body
        case l: Trees.LambdaExpr => Some(l.body)
        case _                   => None
      val names = body.toList.flatMap { b =>
        Trees.subtrees(b).collect { case Trees.Ident(n, _) => n }
      }.toSet
      usedNameCache.put(t, names)
      names
    }

  private def merge(
      dest: mutable.HashMap[String, mutable.HashSet[Target]],
      name: String,
      vals: Set[Target],
      acc: Boolean
  ): Boolean =
    if vals.isEmpty then acc
    else
      val set = dest.getOrElseUpdate(name, mutable.HashSet.empty)
      vals.foldLeft(acc) { (seen, v) => set.add(v) || seen }

  /** Record closure captures under its tree identity, merging all creations. */
  def registerClosure(tree: Tree, env: Map[String, Set[Target]], session: SummarySession): Set[Target] =
    val id = treeId(tree)
    val used = usedNames(tree)
    val caps = session.captures.getOrElseUpdate(id, mutable.HashMap.empty)
    val added = used.foldLeft(false)((acc, name) => env.get(name).fold(acc)(merge(caps, name, _, acc)))
    if added then
      session.captureVersions.update(id, session.captureVersions.getOrElse(id, 0L) + 1L)
      session.markChanged()
    Set(ClosureTarget(id))

  def captureSnapshot(session: SummarySession, id: Int): Map[String, Set[Target]] =
    session.captures.get(id).fold(Map.empty[String, Set[Target]]) { caps =>
      caps.iterator.map((name, vals) => name -> vals.toSet).toMap
    }

  def bindingSnapshot(state: CallState): Map[String, Set[Target]] =
    state.bindings.iterator.map((name, vals) => name -> vals.toSet).toMap

  private def issueSig(issues: List[Issue]): Set[Issue.Key] =
    issues.iterator.map(_.stableKey).toSet

  /** Copy closure captures reachable from the walk-time environment into a fresh clause session. */
  def freshClauseCtx(ctx: Ctx): Ctx =
    val child = new SummarySession
    val seen = mutable.HashSet.empty[Int]
    def copyTree(id: Int): Unit =
      if seen.add(id) then
        ctx.session.captures.get(id).foreach { caps =>
          val dest = child.captures.getOrElseUpdate(id, mutable.HashMap.empty)
          caps.foreach { (name, vals) =>
            val set = dest.getOrElseUpdate(name, mutable.HashSet.empty)
            vals.foreach { v =>
              set.add(v)
              copyTarget(v)
            }
          }
          if dest.nonEmpty then child.captureVersions.update(id, 1L)
        }
    def copyTarget(t: Target): Unit = t match
      case ClosureTarget(id) => copyTree(id)
      case _                 => ()
    ctx.env.values.foreach(_.foreach(copyTarget))
    ctx.copy(session = child)

  def runFixpoint(session: SummarySession, at: Span)(eval: => List[Issue]): List[Issue] =
    if session.inFixpoint then eval
    else
      session.enterFixpoint()
      try
        def iterate(passes: Int): List[Issue] =
          session.beginPass()
          val result = Issue.dedup(eval)
          val entries = session.pass.toList
          entries.foreach { case (key, (_, _, res)) =>
            val summary = Issue.dedup(res)
            session.states.get(key).foreach { state =>
              if issueSig(state.summary) != issueSig(summary) then
                state.setSummary(summary)
                session.markChanged()
            }
          }
          if !session.changed then result
          else if passes >= MaxSummaryPasses then
            Issue.dedup(
              result :+ Issue(at, "recursive summaries did not converge within the bound; cannot prove this clause")
            )
          else iterate(passes + 1)
        iterate(1)
      finally session.leaveFixpoint()

  def enterState(
      key: StateKey,
      bindings: List[(String, Set[Target])],
      session: SummarySession,
      at: Span
  )(compute: CallState => List[Issue]): List[Issue] =
    val existing = session.states.get(key)
    val stateOpt = existing.orElse {
      if session.states.size >= MaxSummaryStates then None
      else
        val state = new CallState(key)
        session.states.update(key, state)
        session.markChanged()
        Some(state)
    }
    stateOpt match
      case None =>
        List(Issue(at, "recursion summary space exceeded the bound; cannot prove this clause"))
      case Some(state) =>
        val grew = bindings.foldLeft(false) { case (acc, (name, vals)) =>
          merge(state.bindings, name, vals, acc)
        }
        if grew then
          val _ = state.bumpVersion()
          session.markChanged()
        if session.active.contains(key) then state.summary
        else
          val capVer = session.captureVersions.getOrElse(key.tree, 0L)
          session.pass.get(key) match
            case Some((ver, cv, res)) if ver == state.version && cv == capVer => res
            case _                                                            =>
              session.active.add(key)
              val raw =
                try compute(state)
                finally { val _ = session.active.remove(key) }
              val res = Issue.dedup(raw)
              session.pass.update(key, (state.version, capVer, res))
              res
