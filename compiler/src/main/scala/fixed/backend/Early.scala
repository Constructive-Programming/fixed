package fixed.backend

import fixed.backend.Expr.{Drop, Dup, Let, Ret}
import fixed.core.Type
import fixed.qtt.Ownership

/** The Core of a package before [[CodataFusion]], which a release link compiles with the Core of its callers
  * (`spec/compilation_model.md` Rules CM7.3, CM8.7), so that codata fuses across packages. It has `fns` that a link can
  * compile without their types, and of these what the passes ask of types, by name (`types`), and the facts of variables
  * and functions that lowering keeps ([[Early.Mark]]). `failures`: the identity of each failure that the code names;
  * `arithmetic`: whether it handles a failed check; `laws`: the identity of each associative operation ([[Reductions]]).
  */
final case class Early(
    pkg: String,
    fns: List[Fn],
    types: Shape.Names,
    marks: Map[Early.Mark, Set[String]],
    failures: Map[BigInt, String],
    arithmetic: Boolean,
    laws: Map[String, String],
    members: Map[String, LinkFusion.Member] = Map.empty
):

  /** Whether function `f` only calls the code that its package compiled for it ([[Early.forward]]). */
  private[backend] def forwards(f: Fn): Boolean = Exports.called(f).contains(s"$pkg::${f.name}")

  /** This with its functions `kept` alone, and what it says of them. */
  private[backend] def only(kept: List[Fn]): Early =
    val names = kept.map(_.name).toSet
    val known = names ++ kept.flatMap(Early.variables)
    val of = types.of.filter((x, _) => known(x))
    val sources = kept.flatMap(f => Early.atoms(f.body)).collect { case w: Atom.StaticWitness => w.source }.flatten
      .collect { case Type.PrimType(k) => k }
    copy(
      fns = kept,
      types =
        Shape.Names(of, types.shapes.view.filterKeys(Early.parts(of.values.toSet ++ sources, types.shapes)).toMap),
      marks = marks.map((m, xs) => m -> xs.intersect(known)),
      failures = Map.empty,
      laws = laws.view.filterKeys(names).toMap,
      members = members.view.filterKeys(names).toMap
    )

object Early:

  /** The names of the types that `k` has as parts, with it. */
  @annotation.tailrec
  private def parts(from: Set[String], shapes: Map[String, Shape]): Set[String] =
    val next = from ++ from.flatMap(shapes.get).flatMap(s => s.slots.flatten ++ s.words.flatten ++ s.fields.flatten)
    if next == from then from else parts(next, shapes)

  /** What the names of variables (up to `Cleanup`) or of functions are listed for. */
  enum Mark:
    case YieldClosure, YieldTable, Evidence, Unproved, Cleanup
    case Diverging, Pure, Derived, FoldLoop, Handler

  import Mark.*

  /** The sets in which `lower` keeps each fact. */
  private[backend] def kept(lower: Lower): List[(Mark, scala.collection.mutable.Set[String])] = List(
    YieldClosure -> lower.yieldClosures,
    YieldTable -> lower.yieldTables,
    Evidence -> lower.evidenceVars,
    Unproved -> lower.unprovedUnfolds,
    Cleanup -> lower.cleanupEvidenceVars,
    Diverging -> lower.diverging,
    Pure -> lower.pureCode,
    Derived -> lower.derivedMembers,
    FoldLoop -> lower.foldLoops,
    Handler -> lower.handlerCodes
  )

  private[backend] def variables(f: Fn): List[String] = (f.params ++ Core.lets(f.body).map(_._1)).map(_.name)

  /** What a package ships of `fns`, just lowered: each that a link can compile, and that calls only such functions and
    * those with a [[forward]]. A public function that is left out has one.
    */
  def of(fns: List[Fn], lower: Lower, pkg: String): Option[Early] = Option.when(lower.flat) {
    lower.markRowVariableClosures()
    val tracked = Ownership.ownershipTracked(lower.symbols, lower.represent(_))
    def untracked(f: Fn) = !variables(f).exists(x => lower.types.get(x).exists(tracked))
    val compiled = fns.map(borderless).filter(f =>
      !lower.fips.contains(f.name) && !lower.nestedFips.contains(f.name) && !Forks.lane(f.name) &&
        Core.lets(f.body).forall((_, r) => alone(r)) && untracked(f)
    )
    val forwarded = fns.filter(f => f.name != "main" && lower.exported(f.name))
      .flatMap(forward(_, lower, pkg)).filter(untracked)
    val (home, public) = (fns.map(_.name).toSet, forwarded.map(_.name).toSet)
    val calls = compiled.map(f => f.name -> Core.callees(f.body).intersect(home)).toMap
    val whole = Core.fix(calls.keySet)(s => s.filter(calls(_).forall(g => s(g) || public(g))))
    val shipped = compiled.filter(f => whole(f.name)) ++ forwarded.filterNot(f => whole(f.name))
    val all = shipped.flatMap(variables).distinct
    val sources = shipped.flatMap(f => atoms(f.body)).collect { case w: Atom.StaticWitness =>
      w.source
    }.flatten.distinct
    val names = all.toSet ++ shipped.map(_.name)
    val (types, name) = Shape.names(lower, pkg, all, sources)
    Early(
      pkg,
      shipped.map(f => f.copy(body = mapped(f.body)(witness(name, _)))),
      types,
      kept(lower).map((m, s) => m -> s.toSet.intersect(names)).toMap,
      lower.failureKeys.toMap,
      lower.arithHandled.nonEmpty,
      lower.laws.filter((f, z) => names(f) && names(z)),
      lower.shippedMembers(names, pkg)
    )
  }

  /** In place of public function `f` of `pkg`: a call of the code that its package compiled, as an importer has it. None
    * where `lower` does not know the type of its result.
    */
  private def forward(f: Fn, lower: Lower, pkg: String): Option[Fn] =
    val result: Atom.Var = Atom.Var(s"forward.${f.name}", f.ret)
    val t = Core.result(f.body) match
      case v: Atom.Var => lower.types.get(v.name)
      case _           => None
    t.foreach(lower.types(result.name) = _)
    Option.when(t.isDefined || !f.ret.counted)(
      f.copy(body = Let(result, Rhs.Call(s"$pkg::${f.name}", f.params, runtime = true), Ret(result)))
    )

  /** Runtime calls of a handler that captures, of a border, of a printer of a payload, and of a fork. */
  private val apart = List("fx_yield", "fx_prompt", "fx_kframe", "fx_ev_view", "fx_diag_", "fx_panic_", "fx_fork")

  /** Whether a link can compile `r` from Core alone. */
  private def alone(r: Rhs): Boolean = r match
    case Rhs.Call(f, _, true) => !apart.exists(f.startsWith)
    case _                    => true

  /** `f` as a program without a border has it, which one of such functions is: a function value looks a handler up where
    * it is made ([[HandlerBorders]]).
    */
  private def borderless(f: Fn): Fn =
    f.copy(body = Core.mapLets(f.body) {
      case (_, Rhs.Call("fx_ev_get", effect :: op :: _, true)) =>
        Rhs.Call("fx_ev_get", List(effect, op), runtime = true)
      case (_, rhs) => rhs
    })

  /** `a` with the name of a witness's type for the type, and no printer of values, which is not shipped. */
  private[backend] def witness(name: Type => String, a: Atom): Atom = a match
    case w: Atom.StaticWitness =>
      val size = if w.name.startsWith("diag") then w.name.drop(4).dropWhile(_.isDigit) else w.name
      val source = w.source.map(t => Type.PrimType(name(t)))
      Atom.StaticWitness(if size.isEmpty then "ref" else size)(w.of, source)
    case _ => a

  private[fixed] def atoms(e: Expr): List[Atom] =
    def parts(a: Atom): List[Atom] = a match
      case Atom.DynTable(_, cs) => cs.flatMap(parts)
      case _                    => List(a)
    Core.lets(e).flatMap((_, r) => Core.atoms(r)).flatMap(parts)

  /** `e` with `to` of each operand, and of those of a table's layout. */
  private def mapped(e: Expr)(to: Atom => Atom): Expr =
    def atom(a: Atom): Atom = a match
      case Atom.DynTable(layout, parts) => Atom.DynTable(layout, parts.map(atom))
      case _                            => to(a)
    e match
      case Let(x, r, b) => Let(x, r.mapAtoms(atom).mapBranches(mapped(_)(to)), mapped(b)(to))
      case Dup(x, b)    => Dup(x, mapped(b)(to))
      case Drop(x, b)   => Drop(x, mapped(b)(to))
      case Ret(a)       => Ret(atom(a))

  /** `parts` with that of `main` first. */
  private[backend] def ordered(parts: List[Early]): List[Early] = parts.sortBy(p => !p.fns.exists(_.name == "main"))

  /** `parts` as one program, in which each function has copies for the types it is used at ([[Instances]]), and the
    * lowering `make` of what is known of its types, with the facts of all packages; or why the link cannot compile it so.
    */
  def linked(parts: List[Early], make: (Map[String, Shape], Int) => Lower): Either[String, Program] =
    val named = ordered(parts).zipWithIndex.map((p, i) => Named(p, i))
    val symbols = named.flatMap(n =>
      n.part.fns.filterNot(n.part.forwards).map(f =>
        s"${n.part.pkg}::${f.name}" -> n.fn(f.name)
      )
    ).toMap
    val compiled = parts.flatMap(p => p.fns.filter(p.forwards).map(f => s"${p.pkg}::${f.name}")).toSet
    val program = Joined(named, symbols)
    import program.{types, fns as all}
    val byName = all.map(f => f.name -> f).toMap
    val run = Core.reach(Set("main"), byName)
    val missing =
      run.toList.sorted.flatMap(f => byName.get(f).fold(List(f))(Exports.called(_).filterNot(compiled))).headOption
    val failures = parts.flatMap(_.failures).distinct
    if parts.count(_.fns.exists(_.name == "main")) != 1 then Left("there is not one `main`")
    else if byName.sizeIs != all.size then Left("two functions have one name")
    else if missing.isDefined then Left(s"no Core of `${missing.get}` is shipped that a link can compile")
    else if failures.distinctBy(_._1).sizeIs != failures.size then Left("two failures have one number")
    else
      val to = Instances(
        all,
        List("main"),
        types,
        program.marked(Cleanup),
        whole = all.filter(Exports.called(_).nonEmpty).map(_.name).toSet
      )
      val lower = make(types.shapes ++ to.shapes, 1 + to.fns.map(largest).maxOption.getOrElse(0))
      program.tell(lower, to)
      lower.types ++= (types.of.filterNot(_._1.startsWith("w.of.")) ++ to.types).view.mapValues(Type.PrimType(_))
      lower.failureKeys ++= failures
      for n <- named; (f, z) <- n.part.laws; t = Type.PrimType(n.fn(f)) do
        lower.monoids ++= List((t, "combine") -> n.fn(f), (t, "zero") -> n.fn(z))
      if parts.exists(_.arithmetic) then lower.arithHandled += "Overflow"
      val fused = lower.fuseLinked(to.fns, program.members(to))
      lower.mandatoryDerived ++= lower.derivedMembers
      lower.mandatoryDerived --= fused.filter(open).map(_.name)
      Right(Program(fused, lower, fused.flatMap(Exports.called).toSet))

  /** A program of several packages, and the functions that it calls in the code that their packages compiled, as
    * `package::function`.
    */
  final case class Program(fns: List[Fn], lower: Lower, compiled: Set[String])

  /** Whether `f` is compiled for types that only its callers know. */
  private[backend] def open(f: Fn): Boolean = f.params.exists(p => p.ctype.slot || p.ctype == CType.Witness)

  /** The packages `named` as parts of one program: their functions, which `symbols` gives by the symbols of public ones,
    * their types beside those `own`, and the facts of them, all by the names they have in that program.
    */
  final private[backend] class Joined(
      named: List[Named],
      symbols: Map[String, String],
      own: Shape.Names = Shape.Names()
  ):
    val types: Shape.Names = named.foldLeft(own)((all, n) => all ++ n.part.types.marked(n.mark))
    val fns: List[Fn] = named.flatMap(n => n.part.fns.map(Renaming(n.mark, n.fn, symbols.get, n.mark)(_)))

    val marked: Map[Mark, Set[String]] =
      named.flatMap(n => n.part.marks.toList.map((m, names) => m -> names.map(n.marked(m, _))))
        .groupMapReduce(_._1)(_._2)(_ ++ _).withDefaultValue(Set.empty)

    /** Tells `lower` the facts of these functions and of their copies `to`. */
    def tell(lower: Lower, to: Instances.Made): Unit =
      kept(lower).foreach { (m, s) =>
        s ++= marked(m)
        s ++= (to.functions ++ to.variables).collect { case (x, of) if marked(m)(of) => x }
      }
      lower.idle ++= to.idle

    /** The derived members among these functions and their copies `to`. */
    def members(to: Instances.Made): Map[String, LinkFusion.Member] =
      val all = named.flatMap(n => n.part.members.map((f, m) => n.fn(f) -> m)).toMap
      all ++ to.functions.flatMap((f, of) => all.get(of).map(f -> _))

  /** The largest number in a name that `f` has or binds: lowering makes new names by counting. */
  private def largest(f: Fn): Int = (f.name :: variables(f)).flatMap(
    _.split('.').flatMap(p => p.takeWhile(_.isDigit).toIntOption)
  ).maxOption.getOrElse(0)

  /** The names of package number `i` in the program: those of the first stay. A function's keeps the parts that passes
    * read, which are its beginning and, after the last dot, its end unless that is a number.
    */
  final private[backend] class Named(val part: Early, i: Int):
    val mark: String = if i == 0 then "" else s".p$i"

    def fn(name: String): String =
      val at = name.lastIndexOf('.')
      val own = s":${part.pkg.replace('.', '/')}"
      if i == 0 then name
      else if at < 0 then s"$name[${own.tail}]"
      else if name.drop(at + 1).forall(_.isDigit) then name + own
      else name.take(at) + own + name.drop(at)

    def marked(m: Mark, name: String): String = if m.ordinal <= Cleanup.ordinal then name + mark else fn(name)
