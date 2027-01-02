package fixed.backend

import scala.collection.mutable
import scala.util.boundary

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Drop, Dup, Let, Ret}
import fixed.core.Type

/** Polymorphic Core at the types that a program uses it at (`spec/compilation_model.md` Rule CM8.7): each function gets a
  * copy for the witnesses and tables that a call gives it, in which a value in a slot is one of the type known there, a
  * call through a known table is a call of its entry, and data whose layout a witness decides is built and read as such.
  * [[Lower]] does the same from types where it has them ([[Specialise]]); here there is Core alone, of several packages.
  *
  * The variables of a copy have names of their own, as they have other types there ([[Shape.Names]]).
  *
  * A copy also knows which closures do nothing, such as the cleanup of a type that needs none, and has no boundary
  * around code after which nothing is cleaned up.
  *
  * What this does not know how to copy stays polymorphic and is called as such: no answer depends on a copy.
  */
private[backend] object Instances:

  /** What is known of a variable. */
  private enum Known:

    /** The witness `name` of type `of`, whose name is `source` if it has a [[Shape]]; for data whose layout is computed, the types of its variants' fields, and whether
      * this very function computes it: a static witness says how large such data is but not where its fields are.
      */
    case Witness(
        name: String,
        of: CType,
        source: Option[String] = None,
        variants: List[List[CType]] = Nil,
        own: Boolean = false
    )
    case Table(atom: Atom)

    /** A closure, or the unit of a call, that does nothing. */
    case Idle

    /** The environment of a closure whose code this is: what is known of its captures, their types before and, of those
      * that it still holds, `left`; `idle` while this asks whether the closure does nothing.
      */
    case Env(captures: List[Option[Known]], types: List[CType], left: List[Option[CType]], idle: Boolean)

  import Known.*

  private type Facts = Map[String, Known]

  /** One function at what is known of its parameters. */
  private type Key = (String, List[Option[Known]])

  /** A function that is copied, what the names of its copy's variables end in, and what is known of the types that its
    * own are of and that no variable of its stands for: a lambda holds the witnesses that its code needs, and no other.
    */
  final private case class Copied(of: String, mark: String, outer: Facts)

  /** The copies, or a function that has something which no copy of it can have: it stays as it is. */
  private type Outcome = Either[String, Made]

  /** The most copies, and the most of one function that are made one for the other: a function that calls itself at a type
    * that grows has no last one.
    */
  private val most = 2000
  private val chain = 4

  /** Functions with copies; what each copy, and each variable of one, was made from; and the names of the types of these
    * variables, with the shapes of those that no package has; and the variables that are closures that do nothing (`idle`).
    */
  final case class Made(
      fns: List[Fn],
      functions: Map[String, String],
      variables: Map[String, String],
      types: Map[String, String],
      shapes: Map[String, Shape],
      idle: Set[String]
  )

  /** The functions of `fns`, whose types are `types`, that `roots` reach, with their copies; `cleanups` are the variables
    * with the evidence of a `Cleanup`. Of the functions `home`, which the compile of a package has lowered itself, none
    * is copied, and only the calls in `roots` are of the copies. Nor is one of `whole`, which must be as it is.
    */
  def apply(
      fns: List[Fn],
      roots: List[String],
      types: Shape.Names,
      cleanups: Set[String],
      home: Set[String] = Set.empty,
      whole: Set[String] = Set.empty
  ): Made =
    val base = fns.map(f => f.name -> f).toMap

    @annotation.tailrec
    def settle(whole: Set[String]): Made =
      val made = boundary[Outcome] {
        val maker = Maker(base, types, cleanups, whole, home, roots.toSet)
        roots.foreach(maker.instance(_, Nil))
        Right(maker.all)
      }
      made match
        case Left(f)   => settle(whole + f)
        case Right(to) => to
    settle(whole)

  /** `whole`: the functions that have no copies. */
  final private class Maker(
      base: Map[String, Fn],
      types: Shape.Names,
      cleanups: Set[String],
      whole: Set[String],
      home: Set[String],
      roots: Set[String]
  )(using
      boundary.Label[Outcome]
  ):
    private val made = mutable.LinkedHashMap.empty[String, Fn]
    private val origins = mutable.HashMap.empty[String, String]
    private val variables = mutable.HashMap.empty[String, String]
    private val sources = mutable.HashMap.empty[String, String]
    private val idles = mutable.HashSet.empty[String]
    private val named = mutable.HashMap.empty[(Key, Facts), String]

    private val shapes = mutable.HashMap.from(types.shapes)

    /** The types of the fields of each variant that a copy builds as a cell of a type, and the type of a flat one. */
    private val built = mutable.HashMap.empty[String, Map[Int, List[CType]]].withDefaultValue(Map.empty)
    private val flats = mutable.HashMap.empty[String, CType.Flat]

    private def laid(k: String): Shape =
      if types.shapes.contains(k) then shapes(k)
      else
        shapes(k).laid(built(k), flats.get(k))((n, size) =>
          val words = if size > 1 && shapes.contains(n) then laid(n).words else List(Some(n))
          if words.sizeIs == size then words else List.fill(size)(None)
        )

    def all: Made =
      val laidOut = shapes.keys.map(k => k -> laid(k)).toMap
      Made(made.values.toList, origins.toMap, variables.toMap, sources.toMap, laidOut, idles.toSet)

    /** The functions being copied, each for the next. */
    private val at = scala.util.DynamicVariable(List.empty[Copied])
    private def mark: String = at.value.headOption.fold("")(_.mark)
    private def refuse(f: String = at.value.head.of): Nothing =
      if whole(f) then sys.error(s"internal: `$f` cannot be linked as it is") else boundary.break(Left(f))

    /** `f` with the names that its variables have in a copy. */
    private def own(f: Fn, mark: String): Fn =
      if mark.isEmpty then f else Renaming(mark, identity, _ => None)(f)

    private def hidden(k: Option[Known]): Boolean = k.exists {
      case _: (Witness | Table) => true
      case _                    => false
    }

    /** The type parameters in the types of each function's variables that no variable of its stands for. */
    private val lacking = mutable.HashMap.empty[String, Set[String]]
    private def lacks(f: String): Set[String] = lacking.getOrElseUpdate(
      f, {
        val names = (base(f).params ++ Core.lets(base(f).body).map(_._1)).map(_.name)
        names.flatMap(types.of.get).flatMap(Shape.parameters).toSet -- names
      }
    )

    /** What is known of the type with witness `w` in the function being copied, where `facts` are. */
    private def standing(w: String, mark: String, facts: Facts): Option[Witness] =
      facts.get(s"$w$mark").orElse(at.value.headOption.flatMap(_.outer.get(w))).collect { case k: Witness => k }

    /** The name of `f` at `known`, of its parameters in order, for the function being copied, where `facts` are known. It is
      * made if it is new.
      */
    def instance(f: String, known: List[Option[Known]], facts: Facts = Map.empty): String =
      val outer = if whole(f) || home(f) then Map.empty
      else
        lacks(f).flatMap(w =>
          standing(w, mark, facts).filter(_.source.nonEmpty).map(k => w -> k.copy(own = false))
        ).toMap
      val none = whole(f) || home(f) || known.forall(_.isEmpty) && outer.isEmpty || origins.sizeIs >= most ||
        at.value.count(_.of == f) >= chain
      val key = (f, if none then Nil else known) -> (if none then Map.empty else outer)
      if home(f) && !roots(f) then f
      else
        named.getOrElse(
          key, {
            val name = if none then f else s"$f[${origins.count(_._2 == f) + 1}]"
            val mark = if none then "" else s".c${origins.size}"
            if !none then origins(name) = f
            val fn = own(base(f), mark)
            val taken = fn.params.zip(key._1._2).collect { case (p, Some(k)) => p.name -> k }.toMap
            idles ++= taken.collect { case (p, Idle) => p }
            val facts = if whole(f) then Map.empty else loaded(fn.body, taken)
            val copied = Copied(f, mark, key._2) :: at.value
            val to = at.withValue(copied)(Fn(
              name,
              fn.params.filterNot(p => hidden(facts.get(p.name))).map(placed(_, facts)),
              Typed(facts).tpe(fn.ret),
              fn.body
            ))
            made(name) = to
            named(key) = name
            if !whole(f) then made(name) = to.copy(body = at.withValue(copied)(body(fn.body, facts)))
            val asIs =
              if whole(f) then Core.callees(fn.body).filter(base.contains) else Core.tableEntries(made(name).body)
            at.withValue(Nil)(asIs.foreach(instance(_, Nil)))
            name
          }
        )

    /** `facts` with the witnesses and tables that code `e` takes from its closure or computes before any branch ends it: its
      * parameters and its result may be of their types.
      */
    @annotation.tailrec
    private def loaded(e: Expr, facts: Facts): Facts = e match
      case Let(x, rhs, b) if x.ctype == CType.Witness || x.ctype == CType.Table =>
        loaded(b, facts ++ learnt(x, rhs, facts).filter(k => hidden(Some(k))).map(x.name -> _))
      case Let(_, _, b) => loaded(b, facts)
      case _            => facts

    /** `x` as the function being copied has it, whose type and origin are recorded. */
    private def placed(x: Var, facts: Facts): Var =
      if mark.nonEmpty then
        val of = x.name.stripSuffix(mark)
        variables(x.name) = of
        sources ++= types.of.get(of).fold(x.ctype match
          case CType.Slot(w) => facts.get(w).collect { case k: Witness => k.source }.flatten
          case _             => None)(filled(_, mark, facts)).map(x.name -> _)
      val to = Typed(facts).variable(x)
      for case f: CType.Flat <- Some(to.ctype); k <- sources.get(x.name) do flats(k) = f
      to

    /** The name that type `k` of a function whose variables end in `mark` has where `facts` are known, if what the passes
      * ask of it is.
      */
    private def filled(k: String, mark: String, facts: Facts): Option[String] =
      val known = Shape.parameters(k).distinct
        .flatMap(w => standing(w, mark, facts).map(w -> _)).toMap
      val several = known.values.filter(_.of.words.sizeIs > 1)
      val name = Shape.filled(k, known.get(_).flatMap(_.source))
      if !shapes.contains(name) then
        types.shapes.get(k).foreach { one =>
          val parts = known.values.flatMap(_.source).flatMap(shapes.get).toList
          shapes(name) = one
          shapes(name) = Shape.made(one, parts, s => filled(s, mark, facts).getOrElse(s))
        }
      Option.when(several.forall(_.source.nonEmpty) && (shapes.contains(name) || !Shape.open(name)))(name)

    /** [[filled]], if no type parameter is left in it: the name of one says nothing in another function. */
    private def closed(k: String, mark: String, facts: Facts): Option[String] =
      filled(k, mark, facts).filterNot(Shape.open)

    /** Types and atoms where `facts` are known. */
    final private class Typed(facts: Facts):
      def tpe(t: CType): CType = t match
        case CType.Slot(w) => facts.get(w).collect { case w: Witness => w.of }.getOrElse(t)
        case other         => other

      def variable(x: Var): Var = Var(x.name, tpe(x.ctype))

      def atom(a: Atom): Atom = a match
        case x: Var => facts.get(x.name) match
            case Some(w: Witness) =>
              Atom.StaticWitness(w.name)(Some(w.of), w.source.map(Type.PrimType(_)))
            case Some(Table(t))                      => t
            case Some(Idle) if x.ctype == CType.Unit => Atom.UnitC
            case _                                   => variable(x)
        case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(atom))
        case other                => other

      /** `a` for code that stays polymorphic, which may read data by the layout that a witness computed here has. */
      def open(a: Atom): Atom =
        val own = Some(a).collect { case x: Var => facts.get(x.name) }.flatten.collect {
          case w: Witness if w.variants.nonEmpty => w.own
        }
        own.fold(atom(a))(if _ then a else refuse())

      def known(a: Atom): Option[Known] = a match
        case x: Var => facts.get(x.name).flatMap {
            case e: Env     => Option.when(e.idle)(Idle)
            case w: Witness => Some(w.copy(own = false))
            case k          => Some(k)
          }
        case w: Atom.StaticWitness =>
          val source = w.source.collect { case Type.PrimType(k) => k }.flatMap(closed(_, mark, facts))
          w.of.map(Witness(w.name, _, source))
        case t: Atom.StaticTable                                      => Some(Table(t))
        case Atom.DynTable(_, cs) if cs.forall(c => hidden(known(c))) => Some(Table(atom(a)))
        case _                                                        => None

    /** What `x = rhs` says of `x`. */
    private def learnt(x: Var, rhs: Rhs, facts: Facts): Option[Known] =
      val typed = Typed(facts)
      rhs match
        case Rhs.Move(a)                => typed.known(a)
        case Rhs.Field(o: Var, slot, _) =>
          facts.get(o.name) match
            case Some(Env(captures, types, _, _))       => captures.lift(Layout.slots(types).indexOf(slot)).flatten
            case Some(Table(Atom.DynTable(layout, cs))) =>
              typed.known(cs(slot - Layout.captured(layout.entries.size, 0)))
            case _ => None
        case Rhs.Call(Accessors.instance, count :: fields, true) =>
          val own = if x.name.endsWith(mark) then mark else ""
          val name = types.of.get(x.name.stripSuffix(own)).flatMap(closed(_, own, facts))
          data(count, fields.map(a => typed.known(a) -> a), name)
        case Rhs.Closure(code, cs, "") if x.ctype.boxed =>
          val env = Env(cs.map(typed.known), cs.map(_.tpe), Nil, idle = true)
          Option.when(base(code).ret == CType.Unit && idle(code, Some(env) :: Nil))(Idle)
        case _ => None

    /** The witness of data with the name `name`, if it is known, and `count` variants, each given by the number of its fields and their witnesses. */
    private def data(count: Atom, fields: List[(Option[Known], Atom)], name: Option[String]): Option[Known] =
      @annotation.tailrec
      def variants(left: List[(Option[Known], Atom)], done: List[List[(Option[Known], Atom)]])
          : List[List[(Option[Known], Atom)]] =
        left match
          case (_, Atom.IntC(n, _)) :: rest => variants(rest.drop(n.toInt), rest.take(n.toInt) :: done)
          case _                            => done.reverse
      val each = variants(fields, Nil).map(_.map {
        case (Some(w: Witness), _) => Size.of(w.name).map(_ -> w.of)
        case _                     => None
      })
      Option.when(count == Atom.IntC(each.size, count.tpe) && each.flatten.forall(_.isDefined)) {
        val (size, of) = Immediates.instance(each.map(_.flatten))
        Witness(Size.witness(size), of, name, each.map(_.flatten.map(_._2)), own = true)
      }

    /** Whether a call of closure `c` with `as` does nothing: also where `c` is not known, if it cleans a number up.
      *
      * ponytail: by the form of the value alone; by its type, if data without a resource needs it behind such a closure.
      */
    private def still(c: Atom, as: List[Atom], typed: Typed): Boolean = (c, as) match
      case _ if typed.known(c).contains(Idle) => true
      case (c: Var, List(a))                  =>
        cleanups(c.name.stripSuffix(mark)) &&
        (typed.atom(a).tpe match
          case _: (CType.Int | CType.Float) | CType.Bool | CType.Unit => true
          case _                                                      => false)
      case _ => false

    private val proved = mutable.HashMap.empty[Key, Boolean]

    /** Whether code `f` does nothing at `known`: what a cleanup is for a type that needs none. A walk of data that calls
      * itself ends, as data does; no other call is looked into, since a function may not end.
      */
    private def idle(f: String, known: List[Option[Known]], under: Set[Key] = Set.empty): Boolean =
      val key = (f, known)
      def quiet(rhs: Rhs, facts: Facts): Boolean =
        val typed = Typed(facts)
        rhs match
          case Rhs.Catch(g, as)         => base(g).ret == CType.Unit && idle(g, as.map(typed.known), under + key)
          case Rhs.CallClosure(c, v, _) => still(c, v, typed)
          case Rhs.If(_, t, e)          => silent(t, facts) && silent(e, facts)
          case Rhs.Switch(_, cases)     => cases.forall((_, c) => silent(c, facts))
          case Rhs.Call(g, _, true)     => Instances.quiet(g)
          case _                        => PlainLets.plain(rhs, closures = true)
      def silent(e: Expr, facts: Facts): Boolean = e match
        case Let(x, rhs, b) => quiet(rhs, facts) && silent(b, facts ++ learnt(x, rhs, facts).map(x.name -> _))
        case Ret(_)         => true
        case _              => false
      under(key) || proved.getOrElse(
        key, {
          val fn = base(f)
          val all = silent(fn.body, fn.params.zip(known).collect { case (p, Some(k)) => p.name -> k }.toMap)
          if under.isEmpty || !all then proved(key) = all
          all
        }
      )

    private def body(e: Expr, facts: Facts): Expr = e match
      case Ret(a)         => Ret(Typed(facts).atom(a))
      case Let(x, rhs, b) => let(x, rhs, b, facts)
      case Dup(x, b)      => Dup(Typed(facts).variable(x), body(b, facts))
      case Drop(x, b)     => Drop(Typed(facts).variable(x), body(b, facts))

    private def let(x: Var, rhs: Rhs, b: Expr, facts: Facts): Expr =
      val known = learnt(x, rhs, facts)
      val now = facts ++ known.map(x.name -> _)
      val typed = Typed(facts)
      def done: Expr = body(b, facts.updated(x.name, Idle))
      if known.contains(Idle) then idles += x.name
      rhs match
        case _ if hidden(known) =>
          val rest = body(b, now)
          rhs match
            case _: Rhs.Call if rest.freeVars(x) => Let(x, rhs.mapAtoms(typed.atom), rest)
            case _                               => rest
        case Rhs.Catch(g, as) if x.ctype == CType.Unit && idle(g, as.map(typed.known)) => done
        case Rhs.CallClosure(c, as, _) if x.ctype == CType.Unit && still(c, as, typed) => done
        case Rhs.Catch(g, as) if g.startsWith(Cleanups.protect) && !home(g)            => bounded(x, g, as, b, facts)
        case Rhs.Call(Cleanups.suspend, Nil, true)                                     =>
          body(b, facts) match
            case Let(_, Rhs.Call(Cleanups.resume, List(`x`), true), rest) => rest
            case rest                                                     => Let(x, rhs, rest)
        case Rhs.Call(Aborts.test, Nil, true) =>
          val rest = body(b, facts)
          if rest.freeVars(x) then Let(x, rhs, rest) else rest
        case _: (Rhs.If | Rhs.Switch) =>
          val to = rhs.mapAtoms(typed.atom).mapBranches(body(_, facts))
          if x.ctype == CType.Unit && Core.branches(to).forall(nothing) then done
          else Let(placed(x, facts), to, body(b, facts))
        case _ =>
          val y = placed(x, facts)
          val to = agreed(y, right(x, rhs, facts))
          (to, sources.get(y.name)) match
            case (Rhs.Con(tag, fs), Some(k)) if y.ctype.boxed => built(k) += tag -> fs.map(_.tpe)
            case _                                            => ()
          Let(y, to, body(b, now))

    /** `x`, what code `g` under a boundary gives, before `b`: in place, with no boundary, where `b` does not ask whether `g`
      * aborted: what follows then runs only if it did not ([[Aborts]]).
      */
    private def bounded(x: Var, g: String, as: List[Atom], b: Expr, facts: Facts): Expr =
      val rest = body(b, facts)
      val code = own(base(g), mark)
      def inPlace(after: Expr) =
        val (y, to) = (placed(x, facts), body(code.body, facts))
        val a = last(to)
        if !fits(a, y.ctype) && (after == Ret(y) || !a.tpe.slot && !y.ctype.slot) then refuse()
        Aborts.followed(to, y, Needs.instead(after, y, to))
      val asks = rest match
        case Let(_, Rhs.Call(Aborts.test | Cleanups.suspend, _, true), _) => true
        case _                                                            => false
      rest match
        case _ if asks || code.params != as =>
          Let(placed(x, facts), called(g, as, facts, Rhs.Catch(_, _)), rest)
        case Let(_, Rhs.Call(Cleanups.rejoin, _, true), after) => inPlace(after)
        case _                                                 => inPlace(rest)

    /** What `e` gives where no branch ends it. */
    @annotation.tailrec
    private def last(e: Expr): Atom = e match
      case Ret(a)       => a
      case Let(_, _, b) => last(b)
      case Dup(_, b)    => last(b)
      case Drop(_, b)   => last(b)

    /** A call of `g` with `as`, whose parameters of types known here are of those of `as`. */
    private def called(g: String, as: List[Atom], facts: Facts, call: (String, List[Atom]) => Rhs): Rhs =
      val typed = Typed(facts)
      val known = as.map(typed.known)
      val name = instance(g, known, facts)
      if name == g then call(g, as.map(typed.open))
      else
        val passed = as.zip(known).filterNot((_, k) => hidden(k)).map((a, _) => typed.atom(a))
        val open = base(g).params.zip(known).filterNot((_, k) => hidden(k)).map(_._1.ctype.slot)
        val params = made(name).params
        if passed.zip(params).zip(open).exists { case ((a, p), o) => o && !p.ctype.slot && !fits(a, p.ctype) } then
          refuse(g)
        call(name, passed)

    private def fits(a: Atom, t: CType): Boolean = a.tpe == t || a == Atom.UnitC

    /** `to`, which takes the place of `rhs`, unless a value would change its form there without a [[Rhs.Move]] that says so. */
    private def agreed(y: Var, to: Rhs): Rhs =
      to match
        case Rhs.Call(f, _, false) if origins.contains(f) && base(origins(f)).ret.slot && made(f).ret != y.ctype =>
          refuse(origins(f))
        case Rhs.Move(a) if !fits(a, y.ctype) && !a.tpe.slot && !y.ctype.slot => refuse()
        case _                                                                => to

    private def right(x: Var, rhs: Rhs, facts: Facts): Rhs =
      val typed = Typed(facts)
      def witness(a: Atom) = typed.known(a).collect { case w: Witness => w }

      /** Where field `i` of variant `tag` of `o`, data of the type that `w` is of, is. */
      def place(o: Atom, w: Witness, tag: Atom, i: Atom): Rhs = (tag, i) match
        case (Atom.IntC(tag, _), Atom.IntC(i, _)) if w.variants.nonEmpty =>
          Layout.read(typed.atom(o), Layout.fieldsOf(w.of, w.variants(tag.toInt), tag.toInt, flat = true)(i.toInt))
        case _ => refuse()
      rhs match
        case Rhs.Call(g, as, false) => called(g, as, facts, Rhs.Call(_, _, false))
        case Rhs.Catch(g, as)       => called(g, as, facts, Rhs.Catch(_, _))
        case Rhs.Call(Accessors.openGet, List(o, w, tag, i, _), true) if witness(w).isDefined =>
          place(o, witness(w).get, tag, i)
        case Rhs.Call(Accessors.build, w :: Atom.IntC(tag, _) :: fields, true) if witness(w).isDefined =>
          Rhs.Con(tag.toInt, fields.map(typed.atom))
        case Rhs.Call(Arrays.Element, List(w), true) if witness(w).isDefined =>
          Rhs.Move(Atom.IntC(Arrays.access(witness(w).get.of).getOrElse(refuse())._2, x.ctype))
        case Rhs.Call(g, as, true) if Arrays.inSlot(g) && witness(as.last).isDefined =>
          val (sfx, _) = Arrays.access(witness(as.last).get.of).getOrElse(refuse())
          Rhs.Call(g.stripSuffix(Arrays.slot) + sfx, as.init.map(typed.atom), true)
        case Rhs.Call(g, as, true) =>
          val open = (x :: as).exists(a => a.tpe.slot && !Typed(facts).atom(a).tpe.slot && a.tpe != CType.Unit)
          if open then refuse() else Rhs.Call(g, as.map(typed.atom), true)
        case Rhs.Field(o: Var, slot, past) => field(o, slot, past, facts)
        case Rhs.Closure(code, cs, "")     =>
          val left = cs.map(c => Option.when(!hidden(typed.known(c)))(typed.atom(c).tpe))
          val captures = cs.map(typed.known)
          val env = Env(captures, cs.map(_.tpe), left, idle = false)
          val known = if captures.exists(_.isDefined) then List(Some(env)) else Nil
          val name = instance(code, known, facts)
          if name == code then Rhs.Closure(code, cs.map(typed.open))
          else Rhs.Closure(name, cs.filterNot(c => hidden(typed.known(c))).map(typed.atom))
        case Rhs.CallTable(t, i, as, _) =>
          typed.known(t) match
            case Some(Table(table)) =>
              val code = table match
                case Atom.DynTable(l, _) => l.entries(i)._1
                case l: Atom.StaticTable => l.entries(i)._1
                case _                   => ""
              if !base.contains(code) || whole(code) || home(code) then rhs.mapAtoms(typed.open)
              else called(code, t :: as, facts, Rhs.Call(_, _, false))
            case _ => rhs.mapAtoms(typed.atom)
        case _: (Rhs.Hole | Rhs.Fill | Rhs.Reuse | Rhs.Closure) => refuse()
        case _                                                  => rhs.mapAtoms(typed.atom)

    /** Field `slot` of `o`, which lies `past` fields of unknown size: those known here take the words that they have, and
      * a closure holds no capture that its code knows.
      */
    private def field(o: Var, slot: Int, past: Past, facts: Facts): Rhs =
      val typed = Typed(facts)
      val (known, open) = past.witnesses.partition(w => hidden(typed.known(w)))
      facts.get(o.name) match
        case Some(Env(_, types, left, _)) =>
          val i = Layout.slots(types).indexOf(slot)
          val to = Layout.slots(left.flatten)(left.take(i).flatten.size)
          Rhs.Field(typed.variable(o), to, Past(open.map(typed.atom), Layout.most(left.flatten.size)))
        case _ =>
          val more = known.flatMap(typed.known).collect { case w: Witness => Layout.within(w.of, past.most).size - 1 }
          Rhs.Field(typed.atom(o), slot + more.sum, Past(open.map(typed.atom), past.most))

  /** Whether `e` gives no value and does nothing for one. */
  private def nothing(e: Expr): Boolean = e match
    case Let(_, rhs, b) => PlainLets.plain(rhs, closures = true) && nothing(b)
    case _              => e == Ret(Atom.UnitC)

  /** Whether runtime function `f` does nothing but read or build values, or ask or keep what the program aborts with. */
  private def quiet(f: String): Boolean =
    Set(Accessors.openGet, Accessors.instance, Accessors.build, Aborts.test, Cleanups.suspend, Cleanups.resume)(f) ||
      f == Cleanups.rejoin || f == "fx_array_len" || Arrays.reads(f)
