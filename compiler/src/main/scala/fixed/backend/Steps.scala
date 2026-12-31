package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.typer.Unfolding

/** Specialisation for known closures (Rule 7.4.b.2, Rule CM5.5). A derived `fold`, `foldLeft`,
  * `unfold` or `unfoldN` of a statically known data type is always compiled for each known lambda
  * or statically known function argument, including one forwarded to it from a caller: the
  * callback's captures become explicit parameters of a copy of the callee (named `g@k:code,…`),
  * whose callback calls go directly to an ordinary helper (`code@explicit`) taking the captures
  * explicitly (a named function wrapper is inlined to its callee), so no closure is allocated or
  * called indirectly at the site. That mandatory specialisation ignores `--max-step-inline-size`
  * and `--no-step-copies`. The same machinery makes optional copies of other closure-only callees
  * within the size bound (turned off with `--no-step-copies`); a known closure called directly is
  * also dispatched directly. A known closure captured by a non-escaping wrapper lambda is
  * propagated through the wrapper's helper, including a wrapper whose body is not an eta
  * reduction and a captured closure that itself has known captures; helper and copy keys carry
  * that nested structure (`lambda@explicit({code})`), and nesting stops after `maxCaptureDepth`
  * levels or a repeated code on the path, where the nested closure is passed opaquely so
  * recursive wrapping terminates. Copies are keyed by function and known captures, so there are
  * finitely many; a closure that genuinely escapes is still built where it is used. Copies are
  * not charged to the clone budget (Rule CM5.3).
  */
object Steps:

  /** The default `--max-step-inline-size`, above the largest loop measured (`spec/memory_management.md` §10.6). */
  val defaultSize = 32

  /** The nesting bound on known closures captured by known closures (Rule 7.4.b.2). A recursive
    * function that wraps a known closure on each call grows that nesting; past the bound the nested
    * closure is passed as an opaque value instead of being specialised again.
    */
  val maxCaptureDepth = 8

  /** The direct copy of closure code `code`, still taking its environment closure. */
  def direct(code: String): String = s"$code@direct"

  /** The explicit-capture helper of closure code `code`: an ordinary function taking the captures
    * as its leading parameters, with no environment cell.
    */
  def explicit(code: String): String = s"$code@explicit"

  /** Whether `f` is an explicit-capture helper, specialised with nested captures or not. */
  def isExplicit(f: String): Boolean = f.contains("@explicit")

  /** The function a copy, helper or direct copy (`f@…`) specialises, or `f` itself. */
  def origin(f: String): String = f.takeWhile(_ != '@')

  def apply(
      fns: List[Fn],
      fip: String => Boolean = _ => false,
      maxSize: Option[Int] = Some(defaultSize),
      lower: Option[Lower] = None
  ): List[Fn] = Rewriter(fns, fip, maxSize, lower).run()

  /** One known closure value: its closure code and the atoms in its captures. `source` is a
    * variable holding the closure, if one exists, for a code whose environment is still read.
    */
  final private case class Known(code: String, captures: List[Cap], source: Option[Atom.Var])

  /** One capture of a known closure: an ordinary atom, another known closure whose captures are
    * propagated, or a known closure kept opaque at the capture-depth bound.
    */
  sealed private trait Cap
  final private case class CapAtom(a: Atom) extends Cap
  final private case class CapClosure(k: Known) extends Cap
  final private case class CapOpaque(k: Known) extends Cap

  final private class Rewriter(
      fns: List[Fn],
      fip: String => Boolean,
      maxSize: Option[Int],
      lower: Option[Lower]
  ):
    private val baseList = fns
    private val base = fns.map(f => f.name -> f).toMap
    private val out = mutable.LinkedHashMap.from(fns.map(f => f.name -> f))
    private val ids = Iterator.from(1)
    private val shapes = mutable.HashMap.empty[String, Option[(List[Var], Expr)]]
    private val explicits = mutable.HashMap.empty[String, Option[String]]

    /** For an explicit-capture helper: the closure code it came from and its leading capture-param count. */
    private val explicitOrigins = mutable.HashMap.empty[String, (String, Int)]
    private val directNames = mutable.HashMap.empty[String, Option[String]]
    private val copies = mutable.LinkedHashMap.empty[(String, List[(Int, String)]), String]
    private val propagatable = mutable.HashMap.empty[(String, Int), Boolean]
    private val derived: Set[String] = lower.map(_.mandatoryDerived.toSet).getOrElse(Set.empty)

    /** Whether Rule 7.4.b.2 promises a copy of `g` for a known argument: a derived member, or a plain `unfold`. */
    private def mandatory(g: String): Boolean = derived(g) || Unfolding.plainCall(g)

    /** Closure variables whose function type has an open row variable may perform a capturing operation once a
      * caller fixes that row; in a package, mark them as possible yield sources before any copy renames them.
      * A named row variable can be fixed by any caller; an unnamed one only by a caller outside the package, so
      * it counts only when its owner is an exported function of the package. The typer's placeholder
      * ([[fixed.typer.Rows.key]]) belongs to no function, so it counts.
      */
    private def markRowVariableClosures(): Unit =
      lower.filter(_.unit.packageName.nonEmpty).foreach { l =>
        def exposed(e: fixed.core.EffectBound): Boolean =
          l.isRowVariable(e) && {
            val owner = l.symbols(e.sym).owner
            !l.symbols.isUnnamedRow(e.sym) || owner == fixed.core.SymbolId.Prelude || l.exported(l.symbols(owner).name)
          }
        l.types.foreach { (name, t) =>
          t match
            case fixed.core.Type.ArrowType(_, _, fx) if fx.effects.exists(exposed) =>
              l.yieldClosures += name
            case _ => ()
        }
      }

    def run(): List[Fn] =
      markRowVariableClosures()
      baseList.foreach { f =>
        val body = rw(f.body, Map.empty, Set.empty)
        if body != f.body then out(f.name) = f.copy(body = body)
      }
      out.values.toList

    private def fnDef(name: String): Fn = out.getOrElse(name, base(name))

    private def hasFn(name: String): Boolean = out.contains(name) || base.contains(name)

    private def allowed(g: String): Boolean =
      mandatory(g) || maxSize.exists(s => base.get(g).exists(f => !fip(g) && Core.lets(f.body).size <= s))

    /** The variables holding a closure value derived from `initial` through `Move` aliases and
      * closure captures.
      */
    private def tainted(body: Expr, initial: Set[String]): Set[String] =
      val lets = Core.lets(body)
      Core.fix(initial) { t =>
        t ++ lets.collect {
          case (x, Rhs.Move(v: Var)) if t(v.name)                                  => x.name
          case (x, Rhs.Closure(_, caps, _)) if caps.exists(a => taintedAtom(a, t)) => x.name
        }
      }

    private def taintedAtom(a: Atom, vars: Set[String]): Boolean =
      Core.vars(a).exists(v => vars(v.name))

    /** Whether the closure values in `initial` of `body` are used only as closures (called, or passed
      * to a parameter in `set`, or captured by a non-escaping wrapper closure whose own use of the
      * capture is again closure-only), and the parameters in `set` that such closures flow to.
      * `None` when a closure escapes, is observed, or its code cannot be made explicit.
      */
    private def flowScan(
        body: Expr,
        initial: Set[String],
        set: Set[(String, Int)],
        active: Set[(String, Set[Int])] = Set.empty
    ): Option[Set[(String, Int)]] =
      val vars = tainted(body, initial)
      val isTainted = (a: Atom) => taintedAtom(a, vars)
      val taintedVar = (name: String) => vars(name)
      val safe: List[Atom] => Option[Set[(String, Int)]] =
        as => Option.when(!as.exists(isTainted))(Set.empty)
      val safeOne: Atom => Option[Set[(String, Int)]] = a => safe(List(a))

      def closureFlow(code: String, caps: List[Atom]): Option[Set[(String, Int)]] =
        val hit = caps.zipWithIndex.collect { case (a, j) if isTainted(a) => (a, j) }
        if hit.isEmpty then Some(Set.empty)
        else if hit.exists((a, _) =>
            a match
              case _: Var => false
              case _      => true
          ) || hit.exists((a, _) => Core.vars(a).size != 1) || isFipCode(code)
        then None
        else
          codeShape(code) match
            case Some((capVars, rest)) if capVars.size == caps.size =>
              val idxs = hit.map(_._2).toSet
              val key = (code, idxs)
              if active(key) then None
              else flowScan(rest, idxs.map(j => capVars(j).name), set, active + key)
            case _ => None

      def flowArgs(fn: String, as: List[Atom]): Option[Set[(String, Int)]] =
        as.zipWithIndex.foldLeft(Option(Set.empty[(String, Int)])) { case (acc, (a, i)) =>
          for
            got <- acc
            flow <- a match
              case v: Var if taintedVar(v.name) && set((fn, i)) && Core.vars(a).size == 1 =>
                Some(Set((fn, i)))
              case _ if !isTainted(a) => Some(Set.empty)
              case _                  => None
          yield got ++ flow
        }

      def scan(e: Expr): Option[Set[(String, Int)]] =
        e match
          case Expr.Ret(a)         => Option.when(!isTainted(a))(Set.empty)
          case Expr.Dup(x, b)      => if taintedVar(x.name) then None else scan(b)
          case Expr.Drop(x, b)     => if taintedVar(x.name) then None else scan(b)
          case Expr.Let(_, rhs, b) =>
            val here: Option[Set[(String, Int)]] = rhs match
              case Rhs.Move(v: Var) if taintedVar(v.name) => Some(Set.empty)
              case Rhs.Move(a)                            => safeOne(a)
              case Rhs.Prim(_, as)                        => safe(as)
              case Rhs.Call(fn, as, false) if hasFn(fn)   => flowArgs(fn, as)
              case Rhs.Call(_, as, _)                     => safe(as)
              case Rhs.CallClosure(_, _, _)               =>
                /** A closure parameter used as the callee or as an argument is only consumed as a
                  * closure value: known closures can be propagated or materialised at the use.
                  */
                Some(Set.empty)
              case Rhs.Closure(code, caps, _)                  => closureFlow(code, caps)
              case Rhs.If(c, _, _)                             => safeOne(c)
              case Rhs.Switch(s, _)                            => safeOne(s)
              case Rhs.Con(_, fs)                              => safe(fs)
              case Rhs.Field(o, _, _)                          => safeOne(o)
              case Rhs.CallTable(t, _, as, _)                  => safe(t :: as)
              case Rhs.Catch(fn, as) if hasFn(fn)              => flowArgs(fn, as)
              case Rhs.Catch(_, as)                            => safe(as)
              case Rhs.Reuse(c, _, fs, _)                      => safe(c :: fs)
              case Rhs.Hole(c, _, _)                           => safeOne(c)
              case Rhs.Fill(h, v)                              => safe(List(h, v))
              case _: Rhs.Static | _: Rhs.Panic | _: Rhs.Needs => Some(Set.empty)
            val branches = Core.branches(rhs).foldLeft(Option(Set.empty[(String, Int)])) { (acc, br) =>
              for got <- acc; more <- scan(br) yield got ++ more
            }
            for
              h <- here
              br <- branches
              rest <- scan(b)
            yield h ++ br ++ rest

      scan(body)

    /** Whether parameter `p` of `f` is used only as a closure under `set`. */
    private def closureOnly(f: Fn, p: Var, set: Set[(String, Int)]): Boolean =
      flowScan(f.body, Set(p.name), set).isDefined

    /** The closure-only pairs of `set` closed under forwarding. */
    private def closed(set: Set[(String, Int)]): Set[(String, Int)] =
      Core.fix(set)((s: Set[(String, Int)]) =>
        s.filter((g, k) => closureOnly(base(g), base(g).params(k), s))
      )

    /** The boxed parameters of source functions that are closure-only, before policy: the greatest
      * set closed under forwarding.
      */
    private lazy val closureOnlyAll: Set[(String, Int)] =
      val candidates = base.keys.filter(g => !g.contains('@') && !fip(g)).flatMap { g =>
        val f = base(g)
        f.params.zipWithIndex.collect { case (p, k) if p.ctype.boxed => (g, k) }
      }.toSet
      closed(candidates)

    /** The call parameters `(g, j)` that each closure-only parameter flows to, directly or through
      * wrapper lambdas it is captured by.
      */
    private lazy val forwardFlows: Map[(String, Int), Set[(String, Int)]] =
      closureOnlyAll.toList.map { case (h, k) =>
        val f = base(h)
        val flows = flowScan(f.body, Set(f.params(k).name), closureOnlyAll).getOrElse(Set.empty)
        (h, k) -> flows
      }.toMap

    /** `to` with the parameters of a function that hand on what they are given to one in it. */
    private def forwarding(to: Set[(String, Int)]): Set[(String, Int)] =
      Core.fix(to)(s =>
        s ++ closureOnlyAll.filter((h, k) => !fip(h) && forwardFlows.getOrElse((h, k), Set.empty).exists(s))
      )

    /** The parameters of the known callbacks of a derived `para` and of a plain `unfold` ([[Unfolding]]): each may be the
      * function that folds a field, or the one that builds a part.
      */
    private lazy val foldingFields: Set[(String, Int)] =
      val callbacks = forwarding(
        closureOnlyAll.filter((g, _) => mandatory(g) && (g.contains(".para[") || Unfolding.plainCall(g)))
      )
      val codes = baseList.flatMap { f =>
        val lets = Core.lets(f.body)
        val built = lets.collect { case (x, Rhs.Closure(code, _, _)) => (x: Atom) -> code }.toMap
        lets.collect { case (_, Rhs.Call(g, as, false)) =>
          as.zipWithIndex.collect { case (a, i) if callbacks((g, i)) => built.get(a) }.flatten
        }.flatten
      }.toSet
      closureOnlyAll.filter((c, _) => codes(c))

    /** The closure-only parameters whose callers cannot turn off their specialisation: those of a
      * mandatory derived member and of any function that forwards its parameter to one, directly or
      * through a non-escaping wrapper lambda. Copying such a forwarder is mandatory too, so a known
      * callback reaches the derived call in every build mode, including `--no-step-copies`.
      */
    private lazy val mandatoryPairs: Set[(String, Int)] =
      /** A `Cleanup of T` evidence parameter holds a cleanup closure, not a handler: copies for it stay optional. */
      def handlerEvidence(p: Var): Boolean =
        lower.exists(l => l.evidenceVars.contains(p.name) && !l.cleanupEvidenceVars.contains(p.name))
      def evidenceParam(g: String, k: Int): Boolean =
        base.get(g).exists(f => k >= 0 && k < f.params.size && handlerEvidence(f.params(k)))
      def hasEvidence(g: String): Boolean = base.get(g).exists(_.params.exists(handlerEvidence))
      val direct = closureOnlyAll.filter((g, k) =>
        mandatory(g) || g.startsWith("handle.") || Forks.lane(g) || evidenceParam(g, k) || hasEvidence(g)
      )
      forwarding(direct ++ foldingFields)

    /** The closure-only parameters that can be specialised under this run's policy: the greatest
      * set closed under forwarding, with mandatory pairs and the optional copies allowed by size.
      */
    private lazy val specialisable: Set[(String, Int)] =
      val eligible = closureOnlyAll.filter((g, k) => mandatoryPairs((g, k)) || allowed(g))
      closed(eligible)

    /** The captures and remaining body of closure code `code`, if its code no longer reads its
      * environment closure after loading the captures; `None` when the code uses the closure itself.
      */
    private def stripExplicit(fn: Fn): Option[(List[Var], Expr)] =
      fn.params.headOption.map(env => env -> Lifted.loaded(fn)).collect {
        case (env, shape @ (_, rest)) if !rest.freeVars.contains(env) => shape
      }

    private def codeShape(code: String): Option[(List[Var], Expr)] =
      shapes.getOrElseUpdate(code, base.get(code).flatMap(stripExplicit))

    private def copyMeta(from: Var, to: Var): Unit =
      lower.foreach { l =>
        l.types.get(from.name).foreach(l.types(to.name) = _)
        l.spans.get(from.name).foreach(l.spans(to.name) = _)
        if l.yieldClosures.contains(from.name) then l.yieldClosures += to.name
        if l.yieldTables.contains(from.name) then l.yieldTables += to.name
      }

    private def freshVar(baseName: String, t: CType, from: Option[Var] = None): Var =
      val v: Var = Atom.Var(s"$baseName$$${ids.next()}", t)
      from.foreach(copyMeta(_, v))
      v

    private def hasFun(caps: List[Cap]): Boolean = caps.exists {
      case CapClosure(_) => true
      case _             => false
    }

    private def capShape(c: Cap): String = c match
      case CapAtom(_) | CapOpaque(_) => "_"
      case CapClosure(k)             => s"{${knownKey(k)}}"

    private def capsShape(caps: List[Cap]): String = caps.map(capShape).mkString("|")

    private def knownKey(k: Known): String =
      if !hasFun(k.captures) then k.code else s"${k.code}(${capsShape(k.captures)})"

    private def explicitName(k: Known): String =
      if !hasFun(k.captures) then explicit(k.code) else s"${explicit(k.code)}(${capsShape(k.captures)})"

    private def knownDepth(k: Known): Int =
      1 + k.captures.collect { case CapClosure(c) => knownDepth(c) }.maxOption.getOrElse(0)

    private def captureCodes(k: Known): Set[String] =
      Set(k.code) ++ k.captures.collect { case CapClosure(c) => captureCodes(c) }.flatten

    private def validKnown(k: Known): Boolean =
      codeShape(k.code).exists((capVars, _) => capVars.size == k.captures.size) &&
        k.captures.forall {
          case CapClosure(c) => validKnown(c)
          case CapOpaque(c)  => validKnown(c)
          case CapAtom(_)    => true
        }

    /** Whether capture `j` of closure code `code` is used only as a closure under this run's
      * specialisation policy, so it can be propagated instead of kept as an opaque pointer.
      */
    private def capturePropagatable(code: String, j: Int): Boolean =
      propagatable.getOrElseUpdate(
        (code, j),
        codeShape(code).exists((capVars, rest) =>
          j >= 0 && j < capVars.size && !isFipCode(code) &&
            flowScan(rest, Set(capVars(j).name), specialisable).isDefined
        )
      )

    private def expandable(k: Known, parent: String): Boolean =
      validKnown(k) && !isFipCode(k.code) && codeShape(k.code).isDefined &&
        knownDepth(k) < maxCaptureDepth && !captureCodes(k).contains(parent)

    /** The captures of a closure `code` built in a context where `known` and `dropped` describe the
      * available closure values: a known closure is propagated through its capture when that
      * capture is closure-only and the nesting stays finite; a dropped one beyond that bound is
      * kept opaque and materialised where used.
      */
    private def resolveCaps(
        code: String,
        raw: List[Atom],
        known: Map[String, Known],
        dropped: Set[String]
    ): List[Cap] =
      val count = codeShape(code).map(_._1.size).getOrElse(0)
      raw.zipWithIndex.map { case (a, j) =>
        a match
          case v: Var =>
            known.get(v.name) match
              case Some(k) if j < count && capturePropagatable(code, j) && expandable(k, code) =>
                CapClosure(k)
              case Some(k) if dropped(v.name) && validKnown(k) =>
                CapOpaque(k)
              case _ => CapAtom(a)
          case _ => CapAtom(a)
      }

    /** Fresh parameters for the leaves of `k`, preserving nested known structure; a slot capture's
      * witness name follows its witness capture's fresh parameter name.
      */
    private def traverseCaps(
        capVars: List[Var],
        caps: List[Cap],
        atom: Var => Unit,
        closure: (Var, Known) => Option[Unit]
    ): Option[Unit] =
      capVars.zip(caps).foldLeft(Option(())) { case (acc, (cv, cap)) =>
        acc.flatMap { _ =>
          cap match
            case CapClosure(child)         => closure(cv, child)
            case CapAtom(_) | CapOpaque(_) =>
              atom(cv)
              Some(())
        }
      }

    private def bindFresh(k: Known): Option[(List[Var], Known)] =
      codeShape(k.code).filter((capVars, _) => capVars.size == k.captures.size).flatMap { (capVars, _) =>
        val wit = mutable.Map.empty[String, String]
        val params = mutable.ListBuffer.empty[Var]
        val caps = mutable.ListBuffer.empty[Cap]
        val built = traverseCaps(
          capVars,
          k.captures,
          cv => {
            val t = cv.ctype match
              case CType.Slot(w) => CType.Slot(wit.getOrElse(w, w))
              case other         => other
            val v = freshVar("cap", t, Some(cv))
            if cv.ctype == CType.Witness || cv.ctype == CType.Table then wit(cv.name) = v.name
            params += v
            caps += CapAtom(v)
          },
          (_, child) =>
            bindFresh(child).map { (ps, bound) =>
              params ++= ps
              caps += CapClosure(bound)
              ()
            }
        )
        built.map(_ => (params.toList, Known(k.code, caps.toList, None)))
      }

    private def ensureExplicit(k: Known): Option[String] =
      val key = knownKey(k)
      explicits.get(key) match
        case Some(r) => r
        case None    =>
          val result = codeShape(k.code) match
            case Some((capVars, rest)) if capVars.size == k.captures.size =>
              base.get(k.code).flatMap { codeFn =>
                val name = explicitName(k)
                if out.contains(name) then Some(name)
                else
                  val params = mutable.ListBuffer.empty[Var]
                  val knownMap = mutable.Map.empty[String, Known]
                  val bound = traverseCaps(
                    capVars,
                    k.captures,
                    cv => params += cv,
                    (cv, child) =>
                      bindFresh(child).map { (ps, content) =>
                        params ++= ps
                        knownMap(cv.name) = content
                        ()
                      }
                  )
                  bound.map { _ =>
                    val allParams = params.toList ++ codeFn.params.tail
                    out(name) = Fn(name, allParams, codeFn.ret, Expr.Ret(Atom.UnitC))
                    explicits(key) = Some(name)
                    explicitOrigins(name) = (k.code, params.size)
                    val body = rw(rest, knownMap.toMap, knownMap.keySet.toSet)
                    out(name) = Fn(name, allParams, codeFn.ret, body)
                    name
                  }
              }
            case _ => None
          explicits(key) = result
          result

    private def ensureDirect(code: String): Option[String] =
      directNames.get(code) match
        case Some(r) => r
        case None    =>
          val name = direct(code)
          val result = base.get(code).filter(_.params.nonEmpty).map { fn =>
            if !out.contains(name) then
              out(name) = Fn(name, fn.params, fn.ret, Expr.Ret(Atom.UnitC))
              val body = rw(fn.body, Map.empty, Set.empty)
              out(name) = Fn(name, fn.params, fn.ret, body)
            name
          }
          directNames(code) = result
          result

    /** Materialise a known closure value back into an actual closure cell, recursively for nested
      * known closures, and continue with the fresh variable that holds it.
      */
    private def withMaterialized(k: Known, cont: Var => Expr): Expr =
      def caps(cs: List[Cap], acc: List[Atom]): Expr = cs match
        case Nil =>
          val v = freshVar("closure", CType.Boxed)
          Expr.Let(v, Rhs.Closure(k.code, acc.reverse), cont(v))
        case CapAtom(a) :: rest        => caps(rest, a :: acc)
        case CapClosure(child) :: rest =>
          withMaterialized(child, v => caps(rest, v :: acc))
        case CapOpaque(child) :: rest =>
          withMaterialized(child, v => caps(rest, v :: acc))
      caps(k.captures, Nil)

    /** The atoms passed for the leaves of a known closure `k`: ordinary captures as they are, an
      * opaque nested closure materialised to a closure cell, and a propagated nested closure
      * decomposed to its own leaves.
      */
    private def withKnownArgs(k: Known)(cont: List[Atom] => Expr): Expr =
      def go(cs: List[Cap], acc: List[Atom]): Expr = cs match
        case Nil                      => cont(acc.reverse)
        case CapAtom(a) :: rest       => go(rest, a :: acc)
        case CapOpaque(child) :: rest =>
          withMaterialized(child, v => go(rest, v :: acc))
        case CapClosure(child) :: rest =>
          withKnownArgs(child)(as => go(rest, as.reverse ++ acc))
      go(k.captures, Nil)

    private def withKnownArgsFor(ks: List[Known])(cont: List[Atom] => Expr): Expr =
      ks match
        case Nil       => cont(Nil)
        case k :: rest => withKnownArgs(k)(as => withKnownArgsFor(rest)(bs => cont(as ++ bs)))

    /** An atom that may name a dropped known closure: materialise that closure before use. */
    private def withAvailableAtom(a: Atom, known: Map[String, Known], dropped: Set[String])(cont: Atom => Expr): Expr =
      a match
        case v: Var if dropped(v.name) =>
          known.get(v.name) match
            case Some(k) if validKnown(k) => withMaterialized(k, cont)
            case _                        => cont(a)
        case Atom.DynTable(l, cs) =>
          withAvailableAtoms(cs, known, dropped)(as => cont(Atom.DynTable(l, as)))
        case _ => cont(a)

    private def withAvailableAtoms(
        atoms: List[Atom],
        known: Map[String, Known],
        dropped: Set[String]
    )(cont: List[Atom] => Expr): Expr =
      def go(rest: List[Atom], acc: List[Atom]): Expr = rest match
        case Nil       => cont(acc.reverse)
        case a :: tail => withAvailableAtom(a, known, dropped)(a2 => go(tail, a2 :: acc))
      go(atoms, Nil)

    /** `x = target(args)` with argument conversions where a slot meets a concrete type (Rule
      * CM3.3), then `rest`; the result has `target`'s return type.
      */
    private def rawCall(x: Var, target: String, args: List[Atom], rest: Expr): Expr =
      val tgt = fnDef(target)
      val params = tgt.params.map(_.ctype)
      if params.size != args.size then Expr.Let(x, Rhs.Call(target, args, runtime = false), rest)
      else
        val moved = args.zip(params).map { (a, p) =>
          if a.tpe.slot && !p.slot then
            val v = freshVar("step", p)
            (v: Atom, Some((v, a)))
          else (a, None)
        }
        val called = Expr.Let(x, Rhs.Call(target, moved.map(_._1), runtime = false), rest)
        moved.flatMap(_._2).foldRight(called)((va, e) => Expr.Let(va._1, Rhs.Move(va._2), e))

    /** `x = target(args)` with argument and result conversions where a slot meets a concrete type
      * or the other way round, then `rest`.
      */
    private def mkCall(x: Var, target: String, args: List[Atom], rest: Expr): Expr =
      val ret = fnDef(target).ret
      if x.ctype.slot && !ret.slot then
        val r = freshVar("step", ret)
        rawCall(r, target, args, Expr.Let(x, Rhs.Move(r), rest))
      else rawCall(x, target, args, rest)

    /** `x = callee(args)` where the wrapper whose result has type `viaRet` was replaced by its
      * direct target: the same result conversion to `x` that a call of the wrapper helper makes.
      */
    private def callVia(x: Var, callee: String, args: List[Atom], viaRet: CType, rest: Expr): Expr =
      if x.ctype.slot && !viaRet.slot then
        val r = freshVar("step", viaRet)
        rawCall(r, callee, args, Expr.Let(x, Rhs.Move(r), rest))
      else rawCall(x, callee, args, rest)

    /** A closure code whose whole body calls `callee` with its parameters and captures, and
      * returns the call's result: the wrapper of a named function value. Substituting the actual
      * captures and arguments yields a direct call of `callee`, with no wrapper function.
      */
    private def wrapperCall(code: String, captures: List[Atom], args: List[Atom])
        : Option[(String, List[Atom], CType)] =
      val shape =
        for
          (capVars, rest) <- codeShape(code)
          codeFn <- base.get(code)
          if capVars.size == captures.size && codeFn.params.tail.size == args.size
          result <- rest match
            case Needs.Past(_, Expr.Let(r, Rhs.Call(callee, callArgs, false), Expr.Ret(ret))) if ret == r =>
              Some((r, callee, callArgs))
            case _ => None
        yield (capVars, codeFn, result._2, result._3)
      shape.flatMap { case (capVars, codeFn, callee, callArgs) =>
        val sub = capVars.map(_.name).zip(captures).toMap ++ codeFn.params.tail.map(_.name).zip(args).toMap
        def at(a: Atom): Option[Atom] =
          a match
            case v: Var               => sub.get(v.name)
            case Atom.DynTable(l, cs) =>
              cs.foldRight(Option(List.empty[Atom]))((c, acc) => for xs <- acc; x <- at(c) yield x :: xs)
                .map(Atom.DynTable(l, _))
            case other => Option.when(Core.vars(other).isEmpty)(other)
        callArgs.foldRight(Option(List.empty[Atom]))((a, acc) =>
          for xs <- acc; x <- at(a) yield x :: xs
        ).map(mapped => (callee, mapped, codeFn.ret))
      }

    /** The copy of `g` for which the parameters in `spec` are known closures. The copy drops those
      * parameters and takes the leaves of their captures as explicit parameters after the other
      * parameters, in `spec` order; its body calls the explicit-capture helpers directly.
      */
    private def copyKnown(g: String, spec: List[(Int, Known)])(lookup: => Option[Fn]): Option[String] =
      val normalized = spec.sortBy(_._1)
      if normalized.isEmpty then None
      else
        val key = g -> normalized.map((i, k) => i -> knownKey(k))
        copies.get(key) match
          case Some(n) => Some(n)
          case None    =>
            lookup.flatMap { f =>
              val valid = normalized.forall { case (k, known) =>
                k >= 0 && k < f.params.size && codeShape(known.code).isDefined && validKnown(known)
              } && normalized.map(_._1).distinct.size == normalized.size
              if !valid then None
              else
                val name = s"$g@${normalized.map((k, c) => s"$k:${knownKey(c)}").mkString(",")}"
                val bound = normalized.map { case (_, k) => bindFresh(k) }
                if bound.exists(_.isEmpty) then None
                else
                  val fresh = bound.map(_.get)
                  val removed = normalized.map(_._1).toSet
                  val kept = f.params.zipWithIndex.collect { case (p, i) if !removed(i) => p }
                  val params = kept ++ fresh.flatMap(_._1)
                  out(name) = Fn(name, params, f.ret, Expr.Ret(Atom.UnitC))
                  copies(key) = name
                  val known = normalized.zip(fresh).map { case ((k, _), (_, boundK)) =>
                    f.params(k).name -> boundK
                  }.toMap
                  val dropped = normalized.map((k, _) => f.params(k).name).toSet
                  val body = rw(f.body, known, dropped)
                  out(name) = Fn(name, params, f.ret, body)
                  Some(name)
            }

    private def copyOf(g: String, spec: List[(Int, Known)]): Option[String] =
      if g.contains('@') || !base.contains(g) then None
      else copyKnown(g, spec)(base.get(g))

    /** A copy of explicit-capture helper `g` with the parameters in `spec` known closures. */
    private def copyExplicitOf(g: String, spec: List[(Int, Known)]): Option[String] =
      copyKnown(g, spec)(out.get(g).orElse(base.get(g)).filter(_.params.nonEmpty))

    /** Whether a known closure is, or captures, a verified linear handler clause. */
    private def containsHandler(k: Known): Boolean =
      lower.exists(l => l.handlerCodes.contains(k.code)) || k.captures.exists {
        case CapClosure(c) => containsHandler(c)
        case CapOpaque(c)  => containsHandler(c)
        case CapAtom(_)    => false
      }

    private def isFipCode(code: String): Boolean =
      fip(code) || lower.exists(_.nestedFips.contains(code))

    private def isNestedCode(code: String): Boolean =
      lower.exists(_.nestedNames.contains(code))

    private def mentions(x: Var, e: Expr): Boolean = e.freeVars.contains(x)

    private def availableSource(k: Known, dropped: Set[String]): Option[Atom.Var] =
      k.source.filterNot(v => dropped(v.name))

    private def callClosureWithAtoms(
        call: Rhs.CallClosure,
        x: Var,
        body2: Expr,
        known: Map[String, Known],
        dropped: Set[String]
    ): Expr =
      withAvailableAtom(call.closure, known, dropped) { c =>
        withAvailableAtoms(call.args, known, dropped) { args =>
          Expr.Let(x, Rhs.CallClosure(c, args, call.exclusive), body2)
        }
      }

    private def directFallback(
        x: Var,
        call: Rhs.CallClosure,
        body2: Expr,
        k: Known,
        known: Map[String, Known],
        dropped: Set[String]
    ): Expr =
      availableSource(k, dropped).flatMap(src => ensureDirect(k.code).map((src, _))) match
        case Some((src, d)) =>
          withAvailableAtoms(src :: call.args, known, dropped) { args =>
            mkCall(x, d, args, body2)
          }
        case None => callClosureWithAtoms(call, x, body2, known, dropped)

    private def specializeArgs(fn: String, args: List[Atom], known: Map[String, Known]): List[(Int, Known)] =
      args.zipWithIndex.flatMap {
        case (a: Var, i) =>
          known
            .get(a.name)
            .filter(k =>
              (specialisable((fn, i)) || (closureOnlyAll((fn, i)) && containsHandler(k))) &&
                validKnown(k) && codeShape(k.code).isDefined && !isFipCode(k.code)
            )
            .map(k => (i, k))
        case _ => None
      }.sortBy(_._1)

    /** Specialise a direct or handler-subject call whose arguments hold known closures. */
    private def rwCallLike(
        fn: String,
        rawArgs: List[Atom],
        known: Map[String, Known],
        dropped: Set[String],
        spec: List[(Int, Known)]
    )(plain: (String, List[Atom]) => Expr, specialized: (String, List[Atom]) => Expr): Expr =
      def plainCall(): Expr =
        withAvailableAtoms(rawArgs, known, dropped)(args => plain(fn, args))
      if spec.isEmpty then plainCall()
      else
        copyOf(fn, spec) match
          case Some(target) =>
            val removed = spec.map(_._1).toSet
            val raw = rawArgs.zipWithIndex.collect { case (a, i) if !removed(i) => a }
            withKnownArgsFor(spec.map(_._2)) { captured =>
              withAvailableAtoms(raw ++ captured, known, dropped)(args => specialized(target, args))
            }
          case None => plainCall()

    private def rwDirect(
        x: Var,
        call: Rhs.Call | Rhs.Catch,
        body2: Expr,
        known: Map[String, Known],
        dropped: Set[String]
    ): Expr =
      val (fn, rawArgs, runtime, handlerSubject) = call match
        case c: Rhs.Call  => (c.fn, c.args, c.runtime, false)
        case c: Rhs.Catch => (c.fn, c.args, false, true)
      val spec = if runtime then Nil else specializeArgs(fn, rawArgs, known)
      def result(target: String, args: List[Atom]): Rhs =
        if handlerSubject then Rhs.Catch(target, args) else Rhs.Call(target, args, runtime)
      rwCallLike(fn, rawArgs, known, dropped, spec)(
        (target, args) => Expr.Let(x, result(target, args), body2),
        (target, args) =>
          if handlerSubject then Expr.Let(x, result(target, args), body2) else mkCall(x, target, args, body2)
      )

    private def rwCallClosure(
        x: Var,
        call: Rhs.CallClosure,
        body2: Expr,
        known: Map[String, Known],
        dropped: Set[String]
    ): Expr =
      call.closure match
        case c: Var =>
          known.get(c.name) match
            case Some(k) =>
              if isFipCode(k.code) || (isNestedCode(k.code) && availableSource(k, dropped).isDefined) then
                directFallback(x, call, body2, k, known, dropped)
              else if validKnown(k) && codeShape(k.code).isDefined then
                withKnownArgs(k) { capAtoms =>
                  val viaWrapper =
                    if !hasFun(k.captures) then wrapperCall(k.code, capAtoms, call.args) else None
                  viaWrapper match
                    case Some((callee, mapped, ret)) =>
                      withAvailableAtoms(mapped, known, dropped) { args =>
                        callVia(x, callee, args, ret, body2)
                      }
                    case None =>
                      ensureExplicit(k) match
                        case Some(explicitFn) =>
                          val origin = explicitOrigins.get(explicitFn)
                          val spec = origin.toList.flatMap { case (code, capCount) =>
                            call.args.zipWithIndex.flatMap {
                              case (a: Var, i) =>
                                val codeParam = i + 1
                                if specialisable((code, codeParam)) ||
                                  (closureOnlyAll((code, codeParam)) && known.get(a.name).exists(containsHandler))
                                then
                                  known.get(a.name)
                                    .filter(kk => validKnown(kk) && codeShape(kk.code).isDefined && !isFipCode(kk.code))
                                    .map(kk => (capCount + i, kk))
                                else None
                              case _ => None
                            }
                          }.sortBy(_._1)
                          val (target, toCall) =
                            if spec.isEmpty then (explicitFn, capAtoms ++ call.args)
                            else
                              val removed = spec.map(_._1).toSet
                              val raw = (capAtoms ++ call.args).zipWithIndex.collect { case (a, i) if !removed(i) => a }
                              copyExplicitOf(explicitFn, spec) match
                                case Some(copy) => (copy, raw)
                                case None       => (explicitFn, capAtoms ++ call.args)
                          val capturedExpr =
                            if target == explicitFn then
                              withAvailableAtoms(toCall, known, dropped) { args => mkCall(x, target, args, body2) }
                            else
                              withKnownArgsFor(spec.map(_._2)) { captured =>
                                withAvailableAtoms(toCall ++ captured, known, dropped) { args =>
                                  mkCall(x, target, args, body2)
                                }
                              }
                          capturedExpr
                        case None => directFallback(x, call, body2, k, known, dropped)
                }
              else directFallback(x, call, body2, k, known, dropped)
            case None => callClosureWithAtoms(call, x, body2, known, dropped)
        case _ => callClosureWithAtoms(call, x, body2, known, dropped)

    private def rw(e: Expr, known: Map[String, Known], dropped: Set[String]): Expr =
      e match
        case Expr.Ret(_)            => e
        case Expr.Dup(x, b)         => Expr.Dup(x, rw(b, known, dropped))
        case Expr.Drop(x, b)        => Expr.Drop(x, rw(b, known, dropped))
        case Expr.Let(x, rhs, body) =>
          rhs match
            case cc: Rhs.CallClosure       => rwCallClosure(x, cc, rw(body, known, dropped), known, dropped)
            case c: Rhs.Call if !c.runtime =>
              rwDirect(x, c, rw(body, known, dropped), known, dropped)
            case c: Rhs.Catch =>
              rwDirect(x, c, rw(body, known, dropped), known, dropped)
            case other =>
              val rhs2 = other.mapBranches(rw(_, known, dropped))
              val (known2, droppable) = rhs2 match
                case Rhs.Closure(code, caps, _) =>
                  val droppable = !isFipCode(code) && (!isNestedCode(code) || codeShape(code).isDefined)
                  val resolved = resolveCaps(code, caps, known, dropped)
                  (known + (x.name -> Known(code, resolved, Some(x))), droppable)
                case Rhs.Move(v: Var) if known.contains(v.name) =>
                  (known + (x.name -> known(v.name).copy(source = Some(x))), true)
                case _ => (known, false)
              val body2 = rw(body, known2, dropped)
              if droppable && !mentions(x, body2) then body2
              else
                rhs2 match
                  case Rhs.Closure(code, caps, exclusive) =>
                    withAvailableAtoms(caps, known, dropped) { as =>
                      Expr.Let(x, Rhs.Closure(code, as, exclusive), body2)
                    }
                  case Rhs.Move(v: Var) if known.contains(v.name) =>
                    if dropped(v.name) then
                      withAvailableAtom(v, known, dropped) { avail =>
                        Expr.Let(x, Rhs.Move(avail), body2)
                      }
                    else Expr.Let(x, rhs2, body2)
                  case _ => Expr.Let(x, rhs2, body2)
