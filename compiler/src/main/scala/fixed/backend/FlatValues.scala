package fixed.backend

import scala.collection.mutable.{HashMap, LinkedHashSet}

import fixed.backend.Atom.{UnitC, Var}
import fixed.backend.Expr.{Drop, Dup, Let, Ret}
import fixed.core.render
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Flat values as their words (`spec/compilation_model.md` Rule CM3.9; `docs/plans/flat-values.md`, part 2b): Core to
  * Core, after lowering and before any analysis. Each variable of a [[CType.Flat]] type becomes one variable for each
  * word, so a constructor, a field read and a `match` of such a value cost nothing, and every later pass sees only
  * values it knows. Where a value is one thing to its receiver, its words travel together ([[CType.Words]]): the result
  * of a function, of an `if` or of a `match`, and a parameter of code that is called without being known (a closure's, a
  * table entry's). [[FlatValues.join]] takes over the words it joins and [[FlatValues.word]] gives an owned one, each
  * once. In a cell, a closure or a table the words lie one after another ([[Layout.slots]]).
  *
  * ponytail: code that does not know a type cannot hold a flat value of it yet (part 2c), so such a program is `B005`.
  */
final class FlatValues private (fns: List[Fn], lower: Lower):
  import FlatValues.*

  private val byName = fns.map(f => f.name -> f).toMap
  private val entries = Core.indirectEntries(fns)
  private val problems = LinkedHashSet.empty[(String, Diagnostic)]

  /** The cell and the slot of each hole bound so far. */
  private val holes = HashMap.empty[String, (Atom, Int)]
  private val emitting = scala.util.DynamicVariable("")

  /** What each variable is now: the words of a flat one, or the one value that took the place of another. */
  private type Env = Map[String, List[Atom]]

  /** What follows an expression: nothing, where its value is that of a function or a branch of this type, or code. */
  private enum Next:
    case End(of: CType)
    case Then(code: (Atom, Env) => Expr)

  /** The functions that run, on words: a baseline that every caller has a clone of may hold what it cannot. */
  def run(): Either[List[Diagnostic], List[Fn]] =
    val out = fns.map(f => emitting.withValue(f.name)(function(f)))
    val runs = Core.reach(Set("main"), out.map(f => f.name -> f).toMap)
    val kept = out.filter(f => runs(f.name))
    kept.foreach(f =>
      emitting.withValue(f.name)(
        Core.operands(f.body).flatMap(held).foreach(t => refuse(s"a value of type `$t`"))
      )
    )
    lower.unsized.foreach((f, t) => emitting.withValue(f)(refuse(s"a value of type `${lower.symbols.render(t)}`")))
    val found = problems.toList.collect { case (f, d) if runs(f) => d }.distinct
    Either.cond(found.isEmpty, kept, found)

  /** The flat types whose witness `a` is, or takes into a table. */
  private def held(a: Atom): List[String] =
    a match
      case Atom.StaticWitness(n) if n.startsWith(witness) => List(n.stripPrefix(witness))
      case Atom.DynTable(_, cs)                           => cs.flatMap(held)
      case _                                              => Nil

  private def refuse(what: String): Unit =
    val at = lower.spans.getOrElse(emitting.value, Span.NoSpan)
    val why = s"$what in code that does not know its type is not supported yet"
    problems += emitting.value -> Diagnostic(Severity.Error, DiagCode.B005, at, why)

  private def function(f: Fn): Fn =
    val together = entries(f.name)
    val (params, env, taken) = f.params.foldLeft((List.empty[Var], Map.empty: Env, identity[Expr])) {
      case ((ps, env, code), p) =>
        p.ctype match
          case t: CType.Flat =>
            val ws = split(p, t)
            val bound = env.updated(p.name, ws)
            if together && ws.sizeIs > 1 then
              val all = joined(p, t)
              (ps :+ all, bound, code.andThen(taking(all, ws)))
            else (ps ++ ws, bound, code)
          case _ => (ps :+ p, env, code)
    }
    val noted = lower.noted(f.body, Map.empty)
    f.copy(params = params, ret = result(f.ret), body = lower.marked(taken(walk(noted, env, Next.End(f.ret)))))

  /** A variable for each word of `x`, of flat type `t`, with the word's type and `x`'s place in the source. */
  private def split(x: Var, t: CType.Flat): List[Var] =
    val types = lower.types.get(x.name).map(lower.wordTypes).filter(_.sizeIs == t.words.size)
    val names = if t.words.sizeIs == 1 then List(x.name) else t.words.indices.map(i => s"${x.name}.$i").toList
    names.zip(t.words).zipWithIndex.map { case ((n, w), i) =>
      types.foreach(ts => lower.types(n) = ts(i))
      lower.spans.get(x.name).foreach(lower.spans(n) = _)
      Var(n, w)
    }

  private def joined(x: Var, t: CType.Flat): Var =
    val all = s"${x.name}.all"
    lower.spans.get(x.name).foreach(lower.spans(all) = _)
    Var(all, CType.Words(t.words))

  /** The type a function or a branch of type `t` gives now. */
  private def result(t: CType): CType =
    t match
      case f: CType.Flat => if f.words.sizeIs == 1 then f.words.head else CType.Words(f.words)
      case _             => t

  /** `a` as one value that is not flat. */
  private def one(a: Atom, env: Env): Atom =
    a match
      case Var(n, t) if !t.flat => env.get(n).fold(a)(_.head)
      case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(one(_, env)))
      case v: Var               =>
        refuse(s"`${v.name.takeWhile(_ != '.')}`, a value of several words,")
        UnitC
      case _ => a

  /** `a` as the values that a receiver of type `t` gets: its words where that is flat. A unit is dead code's. */
  private def as(a: Atom, t: CType, env: Env): List[Atom] =
    (t, a) match
      case (f: CType.Flat, v: Var) if v.ctype == f => env.getOrElse(v.name, sys.error(s"internal: no words of $v"))
      case (f: CType.Flat, UnitC)                  => f.words.map(_ => UnitC)
      case (_: CType.Flat, _)                      =>
        refuse("a value of several words")
        t.words.map(_ => UnitC)
      case _ => List(one(a, env))

  private def own(as0: List[Atom], env: Env): List[Atom] = as0.flatMap(a => as(a, a.tpe, env))

  /** `ws`, the words of one value of type `t`, as one operand for `k`. */
  private def gathered(ws: List[Atom], t: CType, base: String)(k: Atom => Expr): Expr =
    ws match
      case List(w)                    => k(w)
      case _ if ws.forall(_ == UnitC) => k(UnitC)
      case _                          =>
        val all = lower.fresh(base, result(t))
        Let(all, Rhs.Call(join, ws, runtime = true), k(all))

  /** `args`, each flat one as one operand, for `k`. */
  private def together(args: List[Atom], env: Env)(k: List[Atom] => Expr): Expr =
    args match
      case Nil       => k(Nil)
      case a :: rest => gathered(as(a, a.tpe, env), a.tpe, "words")(w => together(rest, env)(ws => k(w :: ws)))

  private def walk(e: Expr, env: Env, next: Next): Expr =
    e match
      case Ret(a) =>
        next match
          case Next.End(t)     => gathered(as(a, t, env), t, "result")(Ret(_))
          case Next.Then(code) => code(a, env)
      case Let(x, rhs, b) =>
        val last = b == Ret(x) &&
          (next match
            case Next.End(t) => t == x.ctype
            case _           => false)
        let(x, rhs, env, last)(next, walk(b, _, next))
      case Dup(x, b)  => Dup(x, walk(b, env, next))
      case Drop(x, b) => Drop(x, walk(b, env, next))

  /** `x = rhs`, then `k`; where it is `last`, its value is what `end` is given. */
  private def let(x: Var, rhs: Rhs, env: Env, last: Boolean)(end: Next, k: Env => Expr): Expr =
    def is(ws: List[Atom]) = k(env.updated(x.name, ws))
    def bound(ws: List[Rhs], t: CType.Flat) =
      val vs = split(x, t)
      vs.zip(ws).foldRight(is(vs))((v, b) => Let(v._1, v._2, b))
    (rhs, x.ctype) match
      /** The one variant's case runs. */
      case (Rhs.Switch(s, cases), t) if s.tpe.flat =>
        if last then walk(cases.head._2, env, end)
        else
          walk(
            cases.head._2,
            env,
            Next.Then((a, in) =>
              t match
                case f: CType.Flat            => k(in.updated(x.name, as(a, f, in)))
                case _ if one(a, in).tpe == t => k(in.updated(x.name, List(one(a, in))))
                case _                        => Let(x, Rhs.Move(one(a, in)), k(in))
            )
          )
      case (Rhs.Move(a), t: CType.Flat) if a.tpe != CType.Boxed => is(as(a, t, env))

      /** A payload comes from its handler in a cell. */
      case (Rhs.Move(a), t: CType.Flat)          => bound(t.words.indices.map(Rhs.Field(one(a, env), _)).toList, t)
      case (Rhs.Con(_, fs), t: CType.Flat)       => is(fs.zip(t.fields).flatMap((a, f) => as(a, f, env)))
      case (Rhs.Field(o, slot), t) if o.tpe.flat =>
        val ws = as(o, o.tpe, env).slice(slot, slot + t.words.size)
        if t.flat || ws.head.tpe == t then is(ws) else Let(x, Rhs.Move(ws.head), k(env))
      case (Rhs.Field(o, slot), t: CType.Flat) =>
        bound(t.words.indices.map(i => Rhs.Field(one(o, env), slot + i)).toList, t)
      case (Rhs.Call(note, _, true), _) if Relied.note(rhs).isDefined =>
        val read = Relied.note(rhs).toList.flatten.map {
          case v @ Var(_, t: CType.Flat) if t.words.sizeIs != 1 => joined(v, t)
          case Var(n, t: CType.Flat)                            => Var(n, t.words.head)
          case a                                                => a
        }
        Let(x, Rhs.Call(note, read, runtime = true), k(env))
      case (Rhs.Hole(c, slot), _) =>
        holes(x.name) = (c, slot)
        Let(x, rhs, k(env))
      case (Rhs.Fill(h: Var, v), _) if v.tpe.flat =>
        val (cell, slot) = holes(h.name)
        as(v, v.tpe, env).zipWithIndex.foldRight(k(env)) { case ((w, i), b) =>
          val at = lower.fresh("hole", CType.Hole)
          Let(at, Rhs.Hole(cell, slot + i), Let(lower.fresh("u", CType.Unit), Rhs.Fill(at, w), b))
        }
      case (Rhs.Move(a), CType.Boxed) if a.tpe.flat => Let(x, Rhs.Con(0, as(a, a.tpe, env)), k(env))
      case (_, t: CType.Flat) if t.words.sizeIs > 1 =>
        val all = joined(x, t)
        val ws = split(x, t)
        right(rhs, t, env)(r => Let(all, r, if last then Ret(all) else taking(all, ws)(is(ws))))
      case (_, t: CType.Flat) =>
        val w = split(x, t).head
        right(rhs, t, env)(r => Let(w, r, is(List(w))))
      case (_, t) => right(rhs, t, env)(r => Let(x, r, k(env)))

  /** `rhs`, which gives a value of type `t`, on words, for `k`. */
  private def right(rhs: Rhs, t: CType, env: Env)(k: Rhs => Expr): Expr =
    def call(f: String, args: List[Atom])(to: List[Atom] => Rhs): Expr =
      byName.get(f) match
        case Some(g) if g.params.sizeIs == args.size =>
          if g.ret.flat != t.flat then refuse(s"the result of `$f`")
          val passed = args.zip(g.params).map((a, p) => p.ctype -> as(a, p.ctype, env))
          if entries(f) then all(passed)(ws => k(to(ws))) else k(to(passed.flatMap(_._2)))
        case _ => k(to(own(args, env)))
    rhs match
      case Rhs.Call(f, args, false) => call(f, args)(Rhs.Call(f, _, runtime = false))
      case Rhs.Catch(f, args)       => call(f, args)(Rhs.Catch(f, _))
      case Rhs.If(c, a, b)          => k(Rhs.If(one(c, env), walk(a, env, Next.End(t)), walk(b, env, Next.End(t))))
      case Rhs.Switch(s, cases)     =>
        k(Rhs.Switch(one(s, env), cases.map((tag, c) => tag -> walk(c, env, Next.End(t)))))
      case Rhs.Con(tag, fs)                  => k(Rhs.Con(tag, own(fs, env)))
      case Rhs.Closure(c, cs, x)             => k(Rhs.Closure(c, own(cs, env), x))
      case Rhs.CallClosure(c, args, x)       => together(args, env)(ws => k(Rhs.CallClosure(one(c, env), ws, x)))
      case Rhs.CallTable(table, at, args, x) => together(args, env)(ws => k(Rhs.CallTable(one(table, env), at, ws, x)))
      case _                                 => k(rhs.mapAtoms(one(_, env)))

  private def all(args: List[(CType, List[Atom])])(k: List[Atom] => Expr): Expr =
    args match
      case Nil             => k(Nil)
      case (t, ws) :: rest => gathered(ws, t, "words")(w => all(rest)(more => k(w :: more)))

object FlatValues:

  /** The operations on [[CType.Words]], which the emitter writes in place: the words given as one value, and word `i` of
    * a value.
    */
  val join = "fx_words"
  val word = "fx_word"

  /** What the name of the witness of a flat type begins with. */
  val witness = "flat:"

  /** `fns` on words. */
  def apply(fns: List[Fn], lower: Lower): Either[List[Diagnostic], List[Fn]] = new FlatValues(fns, lower).run()

  /** The words joined by `rhs`. */
  object Joined:
    def unapply(rhs: Rhs): Option[List[Atom]] =
      rhs match
        case Rhs.Call(`join`, as, true) => Some(as)
        case _                          => None

  /** The joined words that `rhs` reads one of, and which. */
  object Word:
    def apply(of: Atom, i: Int): Rhs =
      Rhs.Call(word, List(of, Atom.IntC(i, CType.Int(32, signed = false))), runtime = true)
    def unapply(rhs: Rhs): Option[(Atom, Int)] =
      rhs match
        case Rhs.Call(`word`, List(of, Atom.IntC(i, _)), true) => Some((of, i.toInt))
        case _                                                 => None

  /** `ws` taken out of `all`, before `rest`. */
  private def taking(all: Var, ws: List[Var])(rest: Expr): Expr =
    ws.zipWithIndex.foldRight(rest) { case ((w, i), b) => Let(w, Word(all, i), b) }

  /** `fns` with the parameters that are joined words as one parameter for each word, but for code that is called without
    * being known: once the closures that code calls are known ([[Steps]], [[Dispatch]]), most of it is not.
    */
  def spread(fns: List[Fn]): List[Fn] =
    val entries = Core.indirectEntries(fns)
    val changed = fns.collect {
      case f if !entries(f.name) && f.params.exists(p => types(p).isDefined) => f.name -> f.params.map(types)
    }.toMap
    val ids = Iterator.from(1)

    def fresh(base: String, ts: List[CType]): List[Var] =
      val n = ids.next()
      ts.zipWithIndex.map((t, i) => Var(s"$base.w$n.$i", t))

    /** `known`: the words of each variable that joins some. */
    def walk(e: Expr, known: Map[Atom, List[Atom]]): Expr =
      e match
        case Let(x, Joined(ws), b) => walk(b, known.updated(x, ws.map(swap(_, known))))
        case Let(x, Rhs.Move(p), b) if types(p).isDefined && known.contains(p) => walk(b, known.updated(x, known(p)))
        case Let(x, Word(of, i), b) if known.contains(of)                      =>
          val w = known(of)(i)
          if w.tpe == x.ctype then walk(b, known.updated(x, List(w))) else Let(x, Rhs.Move(w), walk(b, known))
        case Let(x, rhs, b) =>
          val inner = rhs.mapBranches(walk(_, known))
          val to = rhs match
            case Rhs.Call(g, _, false) => changed.get(g)
            case Rhs.Catch(g, _)       => changed.get(g)
            case _                     => None
          operands(Core.atoms(inner), to.getOrElse(Nil), known)(as =>
            Let(x, over(inner, as), walk(b, known))
          )
        case Ret(a)     => operands(List(a), Nil, known)(as => Ret(as.head))
        case Dup(x, b)  => Dup(x, walk(b, known))
        case Drop(x, b) => Drop(x, walk(b, known))

    def swap(a: Atom, known: Map[Atom, List[Atom]]): Atom =
      a match
        case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(swap(_, known)))
        case _                    => known.get(a).filter(_ => types(a).isEmpty).fold(a)(_.head)

    /** `as` for a receiver that wants one operand for each word where `to` says so, and one for each value elsewhere. */
    def operands(
        as: List[Atom],
        to: List[Option[List[CType]]],
        known: Map[Atom, List[Atom]]
    )(k: List[Atom] => Expr): Expr =
      as match
        case Nil       => k(Nil)
        case a :: rest =>
          val next = (ws: List[Atom]) => operands(rest, to.drop(1), known)(more => k(ws ++ more))
          (to.headOption.flatten, known.get(a).filter(_ => types(a).isDefined), a) match
            case (Some(_), Some(ws), _)   => next(ws)
            case (Some(ts), None, v: Var) =>
              val ws = fresh(v.name, ts)
              taking(v, ws)(next(ws))
            case (Some(ts), None, _) => next(ts.map(_ => UnitC))
            case (None, Some(ws), _) =>
              val v = fresh("words", List(a.tpe)).head
              Let(v, Rhs.Call(join, ws, runtime = true), next(List(v)))
            case (None, None, _) => next(List(swap(a, known)))

    fns.map { f =>
      changed.get(f.name) match
        case None     => f.copy(body = walk(f.body, Map.empty))
        case Some(to) =>
          val words = f.params.zip(to).map((p, ts) => ts.fold(List(p))(named(p, f.body, _)))
          val known = f.params.zip(to).zip(words).collect { case ((p, Some(_)), ws) => (p: Atom) -> (ws: List[Atom]) }
          f.copy(params = words.flatten, body = walk(f.body, known.toMap))
    }

  private def types(a: Atom): Option[List[CType]] =
    a.tpe match
      case CType.Words(ts) => Some(ts)
      case _               => None

  /** The variables that `body` gives the words of `p` first, so that they keep their names and types. */
  private def named(p: Var, body: Expr, ts: List[CType]): List[Var] =
    val taken = Core.lets(body).collect { case (x, Word(`p`, i)) => i -> x }.toMap
    ts.zipWithIndex.map((t, i) => taken.getOrElse(i, Var(s"${p.name}.$i", t)))

  /** `rhs` with `as` in place of its own operands, which may be more than they were for a call. */
  private def over(rhs: Rhs, as: List[Atom]): Rhs =
    rhs match
      case Rhs.Call(f, _, runtime) => Rhs.Call(f, as, runtime)
      case Rhs.Catch(f, _)         => Rhs.Catch(f, as)
      case _                       =>
        val from = Core.atoms(rhs).zip(as).toMap
        rhs.mapAtoms(a => from.getOrElse(a, a))
