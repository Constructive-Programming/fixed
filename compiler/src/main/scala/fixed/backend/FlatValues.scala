package fixed.backend

import scala.collection.mutable.{HashMap, HashSet, LinkedHashSet}

import fixed.backend.Atom.{UnitC, Var}
import fixed.backend.Expr.{Drop, Dup, Let, Ret}
import fixed.diagnostics.*
import fixed.source.Span

/** Flat values as their words (`spec/compilation_model.md` Rule CM3.9; `docs/plans/flat-values.md`, part 2b): Core to
  * Core, after lowering and before any analysis. Each variable of a [[CType.Flat]] type becomes one variable for each
  * word, so a constructor, a field read and a `match` of such a value cost nothing, and every later pass sees only
  * values it knows. Where a value is one thing to its receiver, its words travel together ([[CType.Words]]): the result
  * of a function, of an `if` or of a `match`, and a parameter of code that is called without being known (a closure's, a
  * table entry's). [[FlatValues.join]] takes over the words it joins and [[FlatValues.word]] gives an owned one, each
  * once. In a cell or a closure the words lie one after another ([[Layout.slots]]), or behind a reference where there
  * is no room ([[Layout.most]]). Code that does not know a type has a value of it in a slot, whose words a witness
  * counts: a flat value that such code gets is joined and moved into one ([[slotted]]).
  */
final class FlatValues private (fns: List[Fn], lower: Lower):
  import FlatValues.*

  private val byName = fns.map(f => f.name -> f).toMap
  private val entries = Core.indirectEntries(fns)
  private val problems = LinkedHashSet.empty[Diagnostic]

  /** The cell and the place of each hole bound so far. */
  private val holes = HashMap.empty[String, (Atom, Int, Past)]

  /** The flat variables that hold nothing until a hole is filled ([[hole]]). */
  private val vacant = HashSet.empty[String]
  private val emitting = scala.util.DynamicVariable("")

  /** What each variable is now: the words of a flat one, or the one value that took the place of another. */
  private type Env = Map[String, List[Atom]]

  /** What follows an expression: nothing, where its value is that of a function or a branch of this type, or code. */
  private enum Next:
    case End(of: CType)
    case Then(code: (Atom, Env) => Expr)

  private val variants = Variants(lower.fresh)

  private def single(t: CType): Boolean = t match
    case t: CType.Flat => t.variants.sizeIs == 1
    case _             => false

  /** The functions, on words. */
  def run(): Either[List[Diagnostic], List[Fn]] =
    val out = fns.map(f => emitting.withValue(f.name)(function(f)))
    Either.cond(problems.isEmpty, out, problems.toList)

  private def refuse(what: String): Unit =
    val at = lower.spans.getOrElse(emitting.value, Span.NoSpan)
    val why = s"$what where one word is expected is not supported yet"
    problems += Diagnostic(Severity.Error, DiagCode.B005, at, why)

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
    val body = loaded(f, walk(f.body, env, Next.End(f.ret)))(taken)
    val bound = Core.lets(body).map(_._1.name).toSet
    f.copy(
      params = params,
      ret = result(f.ret),
      body = Needs.renamed(body, n => Some(all(n)).filter(!bound(n) && bound(_)))
    )

  /** `code` before what follows the loads of `f`'s captures, which stay first ([[Lifted.loaded]]). */
  private def loaded(f: Fn, body: Expr)(code: Expr => Expr): Expr =
    body match
      case Let(x, load @ Rhs.Field(o: Var, _, _), b) if f.params.headOption.contains(o) =>
        Let(x, load, loaded(f, b)(code))
      case other => code(other)

  /** A variable for each word of `x`, of flat type `t`, with the word's type and `x`'s place in the source. */
  private def split(x: Var, t: CType.Flat): List[Var] =
    val source = lower.types.get(x.name)
    val types = source.map(lower.wordTypes).filter(_.sizeIs == t.words.size)
    val fields = source.map(lower.wordFields).filter(_.sizeIs == t.words.size)
    val held = lower.fieldOf.get(x.name)
    val names = if t.words.sizeIs == 1 then List(x.name) else t.words.indices.map(i => s"${x.name}.$i").toList
    names.zip(t.words).zipWithIndex.map { case ((n, w), i) =>
      types.flatMap(_(i)).foreach(lower.types(n) = _)
      fields.flatMap(_(i)).foreach { f =>
        lower.fieldOf(n) = held.fold(f -> Var(x.name.takeWhile(_ != '.'), t))((outer, of) => s"$outer.$f" -> of)
      }
      lower.spans.get(x.name).foreach(lower.spans(n) = _)
      Var(n, w)
    }

  /** The variable that has all words of `x` at once. */
  private def all(x: String): String = s"$x.all"

  private def joined(x: Var, t: CType.Flat): Var =
    val all = this.all(x.name)
    lower.spans.get(x.name).foreach(lower.spans(all) = _)
    Var(all, CType.Words(t.words))

  /** `a` as one value that is not flat. */
  private def one(a: Atom, env: Env): Atom =
    a match
      case Var(n, t) if !t.flat => env.get(n).fold(a)(_.head)
      case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(one(_, env)))
      case v: Var               =>
        refuse(s"`${v.name.takeWhile(_ != '.')}`, a value of several words,")
        UnitC
      case _ => a

  /** `a` as the values that a receiver of type `t` gets: its words where that is flat. A unit is dead code's, after an abort. */
  private def as(a: Atom, t: CType, env: Env): List[Atom] =
    (t, a) match
      case (f: CType.Flat, v: Var) if v.ctype == f   => env.getOrElse(v.name, sys.error(s"internal: no words of $v"))
      case (f: CType.Flat, _) if a.tpe == CType.Unit => f.words.map(_ => UnitC)
      case (_: CType.Flat, _)                        =>
        refuse("a value of several words, for one of another type,")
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
    passed(args.map(a => (a, a.tpe)), entry = true, env)(k)

  /** `ws`, the words of a value of type `t`, for `k` as a slot whose witness says how many they are. */
  private def slotted(ws: List[Atom], t: CType.Flat)(k: Atom => Expr): Expr =
    gathered(ws, t, "words")(all => inSlot(t, Rhs.Move(all))(k))

  /** The value `rhs` of type `t`, for `k` as a slot. */
  private def inSlot(t: CType.Flat, rhs: Rhs)(k: Atom => Expr): Expr =
    val w = lower.fresh("w", CType.Witness)
    val s = lower.fresh("slot", CType.Slot(w.name))
    Let(w, Rhs.Move(sized(t)), Let(s, rhs, k(s)))

  /** The witness of [[slotted]]: the numbers of words and references are all that is read of it. */
  private def sized(t: CType.Flat): Atom =
    Atom.StaticWitness(Size.Words(t.words.map(_.counted), Spare(0, 0, 0)).name)()

  /** The values `as`, on words, as a cell or a closure with one field for each holds them. */
  private def stored(as0: List[Atom], env: Env)(k: List[Atom] => Expr): Expr =
    val most = Layout.most(as0.size)
    def go(rest: List[Atom], out: List[Atom]): Expr =
      rest match
        case Nil       => k(out)
        case a :: more => boxed(a, most, env)(ws => go(more, out ++ ws))
    go(as0, Nil)

  /** The words of `a`, or, if they are more than `most`, a reference to a cell of them. */
  private def boxed(a: Atom, most: Int, env: Env)(k: List[Atom] => Expr): Expr =
    def cell(base: String, rhs: Rhs) =
      val b = lower.fresh(base, CType.Boxed)
      Let(b, rhs, k(List(b)))
    (a, a.tpe) match
      case (v: Var, t: CType.Flat) if t.words.sizeIs > most =>
        if vacant.contains(v.name) then cell("hole", Rhs.Call(hole, Nil, runtime = true))
        else cell("boxed", Rhs.Con(0, as(a, t, env)))
      case (v: Var, CType.Slot(w)) if most < Size.most =>
        fitted(w, most) { f =>
          val b = lower.fresh("fitted", CType.Slot(f.name))
          Let(b, Rhs.Call(Accessors.fit, List(v, Var(w, CType.Witness), long(most)), runtime = true), k(List(b)))
        }
      case (Atom.IntC(n, _), CType.Slot(w)) if most < Size.most =>
        fitted(w, most)(f => k(List(Atom.IntC(n, CType.Slot(f.name)))))
      case (_, t) => k(as(a, t, env))

  private def long(n: Int): Atom = Atom.IntC(n, CType.Int(64, signed = true))

  /** The witness of a value with witness `w` where there is room for `most` words. */
  private def fitted(w: String, most: Int)(k: Var => Expr): Expr =
    val f = lower.fresh("w.fit", CType.Witness)
    Let(f, Rhs.Call(Accessors.fits, List(Var(w, CType.Witness), long(most)), runtime = true), k(f))

  /** `past` with the witnesses of what the cell holds. */
  private def fitted(past: Past)(k: Past => Expr): Expr =
    def go(ws: List[Atom], out: List[Atom]): Expr =
      ws match
        case Nil               => k(Past(out, Size.most))
        case Var(w, _) :: more => fitted(w, past.most)(f => go(more, out :+ f))
        case w :: more         => go(more, out :+ w)
    if past.most >= Size.most then k(past) else go(past.witnesses, Nil)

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
      case (Rhs.Switch(s, cases), t) if single(s.tpe) =>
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
      case (Rhs.Move(a), t: CType.Flat) if a.tpe.flat || a == UnitC => is(as(a, t, env))

      /** A payload of several words comes from its handler in a cell. */
      case (Rhs.Move(a), t: CType.Flat) if a.tpe == CType.Boxed && t.words.sizeIs > 1 =>
        bound(t.words.indices.map(Rhs.Field(one(a, env), _)).toList, t)
      case (Rhs.Move(a), CType.Boxed) if a.tpe.flat =>
        as(a, a.tpe, env) match
          case List(w) => Let(x, Rhs.Move(w), k(env))
          case ws      => Let(x, Rhs.Con(0, ws), k(env))
      case (Rhs.Move(a), _: CType.Slot) if a.tpe.flat =>
        gathered(as(a, a.tpe, env), a.tpe, "words")(all => Let(x, Rhs.Move(all), k(env)))
      case (Rhs.Con(tag, fs), t: CType.Flat) =>
        variants.built(t, tag, fs.zip(t.variants(tag)).map((a, f) => as(a, f, env)))(is)
      case (Rhs.Con(tag, fs), CType.Boxed) => stored(fs, env)(ws => Let(x, Rhs.Con(tag, ws), k(env)))
      case (Rhs.Closure(code, cs, own), _) => stored(cs, env)(ws => Let(x, Rhs.Closure(code, ws, own), k(env)))
      case (Rhs.Call(`hole`, _, true), t: CType.Flat) =>
        vacant += x.name
        val vs = split(x, t)
        vs.filter(_.ctype.counted).foldRight(is(vs.map(v => if v.ctype.counted then v else Core.zero(v.ctype))))(
          (v, b) =>
            Let(v, rhs, b)
        )
      case (Rhs.Field(o, slot, _), t) if o.tpe.flat =>
        val (tag, i) = Layout.inVariant(slot)
        variants.field(o.tpe, as(o, o.tpe, env), tag, i)(ws =>
          if t.flat || ws.head.tpe == t then is(ws) else Let(x, Rhs.Move(ws.head), k(env))
        )
      case (Rhs.Field(o, slot, past), t: CType.Flat) =>
        fitted(past)(p =>
          if t.words.sizeIs <= past.most then
            bound(t.words.indices.map(i => Rhs.Field(one(o, env), slot + i, p)).toList, t)
          else
            val cell = lower.fresh("boxed", CType.Boxed)
            Let(cell, Rhs.Field(one(o, env), slot, p), bound(t.words.indices.map(Rhs.Field(cell, _)).toList, t))
        )
      case (Rhs.Field(o, slot, past), CType.Slot(w)) if past.most < Size.most =>
        fitted(past)(p =>
          fitted(w, past.most) { f =>
            val there = lower.fresh("fitted", CType.Slot(f.name))
            Let(
              there,
              Rhs.Field(one(o, env), slot, p),
              Let(x, Accessors.unfit(there, Var(w, CType.Witness), past.most), k(env))
            )
          }
        )
      case (Rhs.Field(o, slot, past), _) if past.most < Size.most =>
        fitted(past)(p => Let(x, Rhs.Field(one(o, env), slot, p), k(env)))

      /** What is read of a slot is borrowed until it is counted, which its words are only one by one. */
      case (Rhs.Call(Accessors.openGet, _, true), t: CType.Flat) if t.words.sizeIs > 1 =>
        val (all, ws) = (joined(x, t), split(x, t))
        inSlot(t, rhs)(s => Let(all, Rhs.Move(s), taking(all, ws)(is(ws))))
      case (Rhs.Call(`read`, List(a, i), true), t: CType.Flat) =>
        elements(one(i, env), t)(at =>
          bound(at.zip(t.words).map((j, w) => access("get", w, List(one(a, env), j))), t)
        )
      case (Rhs.Call(`write`, List(a, i, v), true), _) =>
        val t = v.tpe
        val ws = as(v, t, env)
        elements(one(i, env), t)(at =>
          val puts = at.zip(ws).map((j, w) => access("put", w.tpe, List(one(a, env), j, w)))
          puts.init.foldRight(Let(x, puts.last, k(env)))(Let(lower.fresh("put", CType.Unit), _, _))
        )
      case (Rhs.Hole(c, slot, past), _) =>
        holes(x.name) = (c, slot, past)
        fitted(past)(p => Let(x, Rhs.Hole(c, slot, p), k(env)))
      case (Rhs.Fill(h: Var, v), _) if holes.contains(h.name) =>
        val (cell, slot, past) = holes(h.name)
        boxed(v, past.most, env) {
          case List(w) => Let(x, Rhs.Fill(h, w), k(env))
          case ws      =>
            fitted(past)(p =>
              ws.zipWithIndex.foldRight(k(env)) { case ((w, i), b) =>
                val at = lower.fresh("hole", CType.Hole)
                Let(at, Rhs.Hole(cell, slot + i, p), Let(lower.fresh("u", CType.Unit), Rhs.Fill(at, w), b))
              }
            )
        }
      case (_, t: CType.Flat) if t.words.sizeIs > 1 =>
        val all = joined(x, t)
        val ws = split(x, t)
        right(rhs, t, env)(r => Let(all, r, if last then Ret(all) else taking(all, ws)(is(ws))))
      case (_, t: CType.Flat) =>
        val w = split(x, t).head
        right(rhs, t, env)(r => Let(w, r, is(List(w))))
      case (_, t) => right(rhs, t, env)(r => Let(x, r, k(env)))

  /** The places of the words of element `i` of an array whose elements are of type `t`, in words, for `k`. */
  private def elements(i: Atom, t: CType)(k: List[Atom] => Expr): Expr =
    val n = t.words.size
    def number(v: Int) = Atom.IntC(v, i.tpe)
    val first = lower.fresh("at", i.tpe)
    val rest = (1 until n).map(j => lower.fresh("at", i.tpe) -> j).toList
    if n == 1 then k(List(i))
    else
      val all = rest.foldRight(k(first :: rest.map(_._1))) { case ((at, j), b) =>
        Let(at, Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(first, number(j))), b)
      }
      Let(first, Rhs.Prim(PrimOp.Exact(PrimOp.Mul), List(i, number(n))), all)

  private def access(what: String, word: CType, as: List[Atom]): Rhs =
    Rhs.Call(s"fx_array_${what}_${EmitArrays.word(word)}", as, runtime = true)

  /** `rhs`, which gives a value of type `t`, on words, for `k`. */
  private def right(rhs: Rhs, t: CType, env: Env)(k: Rhs => Expr): Expr =
    def call(f: String, args: List[Atom])(to: List[Atom] => Rhs): Expr =
      byName.get(f) match
        case Some(g) if g.params.sizeIs == args.size =>
          passed(args.zip(g.params.map(_.ctype)), entries(f), env)(ws => k(to(ws)))
        case _ => k(to(own(args, env)))
    rhs match
      case Rhs.Call(f, args, false) => call(f, args)(Rhs.Call(f, _, runtime = false))
      case Rhs.Catch(f, args)       => call(f, args)(Rhs.Catch(f, _))
      case Rhs.If(c, a, b)          => k(Rhs.If(one(c, env), walk(a, env, Next.End(t)), walk(b, env, Next.End(t))))
      case Rhs.Switch(s, cases)     =>
        val on = (tag: Atom) => k(Rhs.Switch(tag, cases.map((tag, c) => tag -> walk(c, env, Next.End(t)))))
        s.tpe match
          case of: CType.Flat => variants.tag(of, as(s, of, env))(on)
          case _              => on(one(s, env))
      case Rhs.Con(tag, fs)                            => k(Rhs.Con(tag, own(fs, env)))
      case Rhs.Call(f, args, _) if Exports.imported(f) => k(Rhs.Call(f, own(args, env), runtime = true))
      case Rhs.Call(Accessors.build, as, _) => together(as, env)(ws => k(Rhs.Call(Accessors.build, ws, runtime = true)))
      case Rhs.CallClosure(c, args, x)      => together(args, env)(ws => k(Rhs.CallClosure(one(c, env), ws, x)))
      case Rhs.CallTable(table, at, args, x) => together(args, env)(ws => k(Rhs.CallTable(one(table, env), at, ws, x)))
      case _                                 => k(rhs.mapAtoms(one(_, env)))

  /** The operands of a call for `args`, each with its parameter's type: a value's words one by one, or as one where the
    * callee is `known` to nobody; in a slot where the parameter is one.
    */
  private def passed(args: List[(Atom, CType)], entry: Boolean, env: Env)(k: List[Atom] => Expr): Expr =
    args match
      case Nil            => k(Nil)
      case (a, p) :: rest =>
        val next = (ws: List[Atom]) => passed(rest, entry, env)(more => k(ws ++ more))
        (a.tpe, p) match
          case (t: CType.Flat, _: CType.Slot) if t.words.sizeIs > 1 => slotted(as(a, t, env), t)(s => next(List(s)))
          case (t: CType.Flat, _: CType.Slot)                       => next(as(a, t, env))
          case _ if entry => gathered(as(a, p, env), p, "words")(w => next(List(w)))
          case _          => next(as(a, p, env))

object FlatValues:

  /** The operations on [[CType.Words]], which the emitter writes in place: the words given as one value, and word `i` of
    * a value.
    */
  val join = "fx_words"
  val word = "fx_word"

  /** The same where no reference changes hands: the words joined are lent, and so is each taken out ([[Results]]). Reference
    * counting writes these.
    */
  val joinLent = "fx_words_lent"
  val wordLent = "fx_word_lent"
  val operations: Set[String] = Set(join, word, joinLent, wordLent)

  /** The read and the write of an array's element of a flat type ([[Arrays.flat]]). */
  private val read = s"fx_array_get_${Arrays.flat}"
  private val write = s"fx_array_put_${Arrays.flat}"

  /** What the name of a static witness begins with that is no witness of the runtime's: the numbers of a size follow. */
  val witness = "flat:"

  /** What a field holds that is filled later. */
  val hole = "fx_hole"

  /** The type a function or a branch of type `t` gives on words. */
  def result(t: CType): CType =
    t match
      case f: CType.Flat => if f.words.sizeIs == 1 then f.words.head else CType.Words(f.words)
      case _             => t

  /** `fns` on words. */
  def apply(fns: List[Fn], lower: Lower): Either[List[Diagnostic], List[Fn]] =
    new FlatValues(fns, lower).run()

  /** The words joined by `rhs`. */
  object Joined:
    def apply(ws: List[Atom]): Rhs = Rhs.Call(join, ws, runtime = true)
    def unapply(rhs: Rhs): Option[List[Atom]] =
      rhs match
        case Rhs.Call(`join` | `joinLent`, as, true) => Some(as)
        case _                                       => None

  /** The joined words that `rhs` reads one of, and which. */
  object Word:
    def apply(of: Atom, i: Int, lent: Boolean = false): Rhs =
      Rhs.Call(if lent then wordLent else word, List(of, Atom.IntC(i, CType.Int(32, signed = false))), runtime = true)
    def unapply(rhs: Rhs): Option[(Atom, Int)] =
      rhs match
        case Rhs.Call(`word` | `wordLent`, List(of, Atom.IntC(i, _)), true) => Some((of, i.toInt))
        case _                                                              => None

  /** `ws` taken out of `all`, before `rest`. */
  private def taking(all: Var, ws: List[Var])(rest: Expr): Expr =
    ws.zipWithIndex.foldRight(rest) { case ((w, i), b) => Let(w, Word(all, i), b) }

  /** `as`, arguments of a closure, for `k`, a call of its code that takes each word of a value alone; `base` names them. */
  def apart(base: String, as: List[Atom])(k: List[Atom] => Expr): Expr =
    as.zipWithIndex.foldLeft(k) {
      case (k, (v @ Var(_, CType.Words(ts)), i)) =>
        val ws: List[Var] = ts.zipWithIndex.map((t, j) => Var(s"$base.a$i.$j", t))
        more => taking(v, ws)(k(ws ++ more))
      case (k, (a, _)) => more => k(a :: more)
    }(Nil)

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
        case Let(x, Rhs.Move(p), b) if types(x).isDefined && known.contains(p) => walk(b, known.updated(x, known(p)))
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
