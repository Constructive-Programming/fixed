package fixed.backend

import fixed.core.{SymKind, Type, render}
import fixed.qtt.Ownership

/** Lists that cross from an imported package to the one being compiled (`spec/type_system.md` Rule 7.4.b.1,
  * `spec/compilation_model.md` Rule CM7.3.a): the code of a function that an importer calls is copied into the importer
  * from the Core that its package ships ([[Early]]), where a list fuses by it. A call by which none fuses stays a call.
  */
private[fixed] object ImportFusion:

  /** An imported package: its Core, and those of its public functions that an importer may copy. */
  final case class Import(early: Early, usable: Set[String])

  /** The functions of the importer, and by package the imported functions whose code they now have. */
  final case class Made(fns: List[Fn], copied: Map[String, Set[String]])

  /** Of each function among `exported` that an importer can copy from `e`, all that it copies: the code it reaches in its
    * package, and what lowering knew of that code. By one that reaches no derived member, here or in another package, no list fuses.
    */
  def copyable(e: Early, exported: Set[String]): Map[String, Early] =
    val byName = e.fns.map(f => f.name -> f).toMap
    exported.toList.filter(byName.contains).flatMap { f =>
      val code = inOrder(List(f), byName)
      Option.when(code.forall(_.exists(portable)) && code.flatten.exists(g => e.members.contains(g.name) || leads(g)))(
        f -> e.only(code.flatten)
      )
    }.toMap

  /** The functions of `byName` that those `from` reach, in the order in which their code names them, whatever the package
    * has besides; none for one that `byName` has not.
    */
  private def inOrder(from: List[String], byName: Map[String, Fn]): List[Option[Fn]] =
    @annotation.tailrec
    def go(left: List[String], seen: Set[String], done: List[Option[Fn]]): List[Option[Fn]] = left match
      case Nil                  => done.reverse
      case f :: rest if seen(f) => go(rest, seen, done)
      case f :: rest            =>
        go(byName.get(f).toList.flatMap(f => Core.named(f.body)) ++ rest, seen + f, byName.get(f) :: done)
    go(from, Set.empty, Nil)

  private def leads(f: Fn): Boolean = Core.lets(f.body).exists {
    case (_, Rhs.Call(g, _, true)) => Exports.imported(g)
    case _                         => false
  }

  /** Whether code of `f` can stand in another program than one that a link compiles whole: what it ships does not say under
    * which border it looks a handler up ([[HandlerBorders]]).
    */
  private def portable(f: Fn): Boolean = !Core.lets(f.body).exists {
    case (_, Rhs.Call("fx_ev_get", _, true)) => true
    case _                                   => false
  }

  /** `fns`, which `lower` made for package `pkg`, fused with the code of `imports`; nothing if no list fuses. */
  def apply(fns: List[Fn], lower: Lower, pkg: String, imports: List[Import]): Option[Made] =
    val named = imports.zipWithIndex.map((p, i) => p -> Early.Named(p.early, i + 1))
    val symbols = named.flatMap((p, n) => p.usable.map(f => s"${n.part.pkg}::$f" -> n.fn(f))).toMap

    /** The function of the importer by which its code calls each, with the same arguments. */
    val stubs = fns.collect {
      case Fn(name, ps, _, Expr.Let(x, Rhs.Call(f, as, true), Expr.Ret(y)), _)
          if symbols.contains(f) && ps == as && x == y => name -> f
    }.toMap
    val home = fns.map(f => f.name -> f).toMap
    val fixed = Core.reach(
      (lower.fips.keySet ++ lower.nestedFips.keySet).toSet ++ home.keySet.filter(Forks.lane),
      home
    )
    val tracked = Ownership.ownershipTracked(lower.symbols, lower.represent(_))
    def imported(x: Atom.Var, rhs: Rhs): Option[(String, List[Atom])] = rhs match
      case Rhs.Call(f, as, false)
          if !(x :: as.flatMap(Core.vars)).exists(v => lower.types.get(v.name).exists(tracked)) =>
        stubs.get(f).map(_ -> as)
      case _ => None
    val callers = fns.filter(f => !fixed(f.name) && Core.lets(f.body).exists(imported(_, _).isDefined))
    val failures = imports.flatMap(_.early.failures) ++ lower.failureKeys
    if callers.isEmpty || failures.distinct.distinctBy(_._1).sizeIs != failures.distinct.size then None
    else fused(fns, callers, lower, pkg, named.map(_._2), symbols, imported)

  private def fused(
      fns: List[Fn],
      callers: List[Fn],
      lower: Lower,
      pkg: String,
      named: List[Early.Named],
      symbols: Map[String, String],
      imported: (Atom.Var, Rhs) => Option[(String, List[Atom])]
  ): Option[Made] =
    val calls = callers.map(f => f.name -> Core.lets(f.body).flatMap(imported(_, _))).toMap
    val sources = calls.values.flatten.flatMap(_._2).collect { case w: Atom.StaticWitness => w.source }.flatten
    val (own, name) = Shape.names(lower, pkg, callers.flatMap(Early.variables).distinct, sources.toList.distinct)
    val shipped = Early.Joined(named, symbols, own)
    import shipped.types
    val opened = callers.map(f =>
      f.copy(body =
        Core.mapLets(f.body)((x, rhs) =>
          imported(x, rhs).fold(rhs)((g, as) => Rhs.Call(symbols(g), as.map(Early.witness(name, _)), runtime = false))
        )
      )
    )
    val home = fns.map(f => f.name -> f).toMap
    val cleanups = shipped.marked(Early.Mark.Cleanup) ++ lower.cleanupEvidenceVars
    val to = Instances(
      (home ++ opened.map(f => f.name -> f)).values.toList ++ shipped.fns,
      callers.map(_.name),
      types,
      cleanups,
      home.keySet
    )
    shipped.tell(lower, to)
    (types.of.filterNot(_._1.startsWith("w.of.")) ++ to.types).foreach((x, k) =>
      if !lower.types.contains(x) then lower.types(x) = Type.PrimType(k)
    )
    lower.shapes ++= types.shapes ++ to.shapes
    val members = shipped.members(to)
    val scope = lower.symbols.qualified(pkg)
    val known = lower.symbols.denotations.filter(_.kind == SymKind.Data)
      .map(d => scope.render(Type.TypeRef(d.id, Nil)) -> d.id).toMap
    val before = home ++ to.fns.map(f => f.name -> f)
    lower.fns ++= before
    val any = lower.fuseShipped(members.filter((f, _) => lower.fns.contains(f)), known)
    val changed = home.keySet.filter(f => lower.fns(f) != before(f))
    home.foreach((n, f) => if !changed(n) then lower.fns(n) = f)
    val run = Core.reach(changed, lower.fns)
    lower.fns.filterInPlace((n, _) => home.contains(n) || run(n))
    Option.when(any && changed.nonEmpty) {
      DirectEvidence.promote(lower.fns, lower.yieldClosures)
      val added = lower.fns.values.toList.filterNot(f => home.contains(f.name))
      lower.mandatoryDerived ++= added.filter(f => lower.derivedMembers(f.name) && !Early.open(f)).map(_.name)
      if named.exists(_.part.arithmetic) then lower.arithHandled += "Overflow"
      lower.failureKeys ++= named.flatMap(_.part.failures)

      /** ponytail: where a function fused by the code of a caller that it inlines, every caller counts. */
      val by = if changed.forall(calls.contains) then changed else calls.keySet
      Made(home.keys.toList.map(lower.fns) ++ added, copied(named, by.toList.flatMap(calls).map(_._1), symbols.keySet))
    }

  /** The functions of `named` that `called`, by their symbols, and the code of these call, by package. */
  private def copied(
      named: List[Early.Named],
      called: List[String],
      usable: collection.Set[String]
  ): Map[String, Set[String]] =
    val parts = named.map(n => n.part.pkg -> n.part.fns.map(f => f.name -> f).toMap).toMap
    def split(s: String): (String, String) =
      val at = s.indexOf("::")
      (s.take(at), s.drop(at + 2))
    @annotation.tailrec
    def all(from: Set[String]): Set[String] =
      val next = from ++ from.flatMap { s =>
        val (p, f) = split(s)
        Core.reach(Set(f), parts(p)).flatMap(parts(p).get).flatMap(g =>
          Core.lets(g.body).collect { case (_, Rhs.Call(h, _, true)) if usable(h) => h }
        )
      }
      if next == from then from else all(next)
    all(called.toSet).groupMap(split(_)._1)(split(_)._2)
