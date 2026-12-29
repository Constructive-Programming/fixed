package fixed.backend

import scala.collection.mutable.{HashMap, LinkedHashMap}

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** Closures as data, in a program whose every closure is known (`spec/memory_management.md` Rule PR5.6.a). A closure is
  * a cell of its captures, whose tag says which code it has, and a call of one a call of a function that branches on the
  * tag: `fn.<k>`, one for each number and kind of arguments. So the passes after this one know no closure: who frees it,
  * what is borrowed and reused, and which call is a jump follow from the rules for data and for functions. A package
  * does not know the closures its callers make: the link writes its
  * calls ([[ClosureLink]]).
  */
private[backend] object Dispatch:

  /** Whether `f` calls the closure it is given. */
  def calls(f: String): Boolean = f.startsWith("fn.")

  /** The closures of a program: the code of the one each variable is bound to where it is built, and those used as
    * values, each by a function that `main` or a root reaches.
    */
  final case class Closures(built: Map[String, String] = Map.empty, used: List[Used] = Nil)

  /** Function `by` uses `closure`, of code `code`, as a value: it passes, stores, returns or calls it, and not by the
    * name of a nested function.
    */
  final case class Used(by: Fn, closure: Var, code: String)

  /** The variable and the code of each closure that `fns` make. */
  def built(fns: List[Fn]): List[(Var, String)] =
    fns.flatMap(f => Core.lets(f.body)).collect { case (x, Rhs.Closure(code, _, _)) => x -> code }

  def closures(fns: List[Fn], roots: Iterable[String]): Closures =
    val byName = fns.map(f => f.name -> f).toMap
    val made = built(fns)
    val codes = made.map(_._2).toSet
    Closures(
      made.map((x, code) => x.name -> code).toMap,
      Uses(Core.reach(roots.toSet + "main", byName).toList.sorted.flatMap(byName.get), codes).all
    )

  /** `fns` with no closure left. A call may be one of the closures that can reach it ([[Reaching]]), or, in code that
    * `main` does not run, of those used as values; `shown` is what a diagnostic prints for the closure of a code.
    */
  def apply(fns: List[Fn], closures: Closures, shown: String => Option[String]): List[Fn] =
    Rewriter(fns, closures, shown).run()

  /** Whether a call with such arguments and result may be one of `code`: where both are known, the types are equal. */
  def takes(code: Fn, args: List[CType], ret: CType): Boolean =
    val same = (a: CType, b: CType) => a.slot || b.slot || a == b
    code.params.size == args.size + 1 && code.params.drop(1).map(_.ctype).zip(args).forall(same(_, _)) &&
    same(code.ret, ret)

  /** A type as a call of unknown code passes it: a slot's witness is the caller's. */
  private def kind(t: CType): Option[CType] = Option.unless(t.slot)(t)

  /** The closure that `f`, a closure's code or its direct copy, reads its captures from, and that code. */
  private def own(f: Fn, code: String => Boolean): Option[(Var, String)] =
    val of = Steps.origin(f.name)
    if code(of) && !Steps.isExplicit(f.name) then f.params.headOption.map(_ -> of) else None

  /** The closures `fns` use as values: not a nested function's that only calls by its name take, also from a function
    * nested beside or in it, which captures the closure.
    */
  final private class Uses(fns: List[Fn], code: String => Boolean):

    /** The code of the closure that a capture of a code is, by its slot; another one captured there is used. */
    private val captured = HashMap.empty[(String, Int), String]

    /** Read again until no capture is new: a function may be read before the one that captures for it. */
    @annotation.tailrec
    def all: List[Used] =
      val before = captured.size
      val found = fns.flatMap(valued)
      if captured.size == before then found else all

    private def valued(f: Fn): List[Used] =
      val holds = HashMap.from(own(f, code))
      val env = holds.keySet.toSet
      val used = (a: Atom) => Core.countedVar(a).flatMap(v => holds.get(v).map(Used(f, v, _)))
      def uses(e: Expr): List[Used] =
        e match
          case Let(x, rhs, b) =>
            val here = rhs match
              case Rhs.Closure(c, as, _) =>
                holds += x -> c
                as.zipWithIndex.flatMap((a, i) =>
                  used(a).filter(u => captured.getOrElseUpdate((c, i), u.code) != u.code)
                )
              case Rhs.Field(o: Var, slot, _) =>
                if env(o) then captured.get((holds(o), slot)).foreach(holds += x -> _)
                Nil
              case Rhs.Call(g, c :: as, false) if used(c).exists(_.code == Steps.origin(g)) => as.flatMap(used(_))
              case other => Core.atoms(other).flatMap(used(_)) ++ Core.branches(other).flatMap(uses)
            here ++ uses(b)
          case Ret(a)     => used(a).toList
          case Dup(_, b)  => uses(b)
          case Drop(_, b) => uses(b)
      uses(f.body)

  final private class Rewriter(fns: List[Fn], closures: Closures, shown: String => Option[String]):
    private val byName = fns.map(f => f.name -> f).toMap
    private val tags = built(fns).map(_._2)
      .distinct.zipWithIndex
    private val tagOf = tags.toMap
    private val used = closures.used.map(_.code).toSet
    private val reaching = Reaching(fns)

    /** The function for calls with arguments and a result of these kinds that these closures can reach; none is made for
      * a call that no closure can reach, which is in code that never runs.
      */
    private val made = LinkedHashMap.empty[(List[Option[CType]], Option[CType], List[Int]), Fn]

    def run(): List[Fn] =
      val rewritten = fns.map(f => f.copy(body = body(f.name, f.body)))
      rewritten ++ made.values

    /** `e`, of function `f`. */
    private def body(f: String, e: Expr): Expr =
      e match
        case Let(x, Rhs.Call("fx_diag_closure", List(c), true), b) => Let(x, printed(c), body(f, b))
        case Let(x, rhs, b)                                        =>
          val now = rhs match
            case Rhs.Closure(code, captures, _) => Rhs.Con(tagOf(code), captures)
            case Rhs.CallClosure(c, as, _)      =>
              val witnesses = (as.collect { case v: Var => v } :+ x).flatMap(Core.witnessOf)
              caller(as.map(_.tpe), x.ctype, reaching.codes(f, x.name).getOrElse(used)).fold(Rhs.Switch(c, Nil))(to =>
                Rhs.Call(to.name, c :: as ++ witnesses, runtime = false)
              )
            case other => other.mapBranches(body(f, _))
          Let(x, now, body(f, b))
        case Dup(x, b)  => Dup(x, body(f, b))
        case Drop(x, b) => Drop(x, body(f, b))
        case Ret(_)     => e

    /** A branch for each closure: its text. */
    private def printed(c: Atom): Rhs =
      Rhs.Switch(
        c,
        tags.map { (code, tag) =>
          val x: Var = Atom.Var(s"fn.shown.$tag", CType.Unit)
          val text = Atom.StrC(s"<fn ${shown(code).getOrElse("?")}>")
          tag -> Let(x, Rhs.Call("fx_diag_text", List(text), runtime = true), Ret(Atom.UnitC))
        }
      )

    private def caller(args: List[CType], ret: CType, codes: Set[String]): Option[Fn] =
      val possible = tags.filter((code, _) => codes(code) && takes(byName(code), args, ret))
      Option.when(possible.nonEmpty)(made.getOrElseUpdate(
        (args.map(kind), kind(ret), possible.map(_._2)), {
          val name = s"fn.${made.size}"
          val own = (t: CType, at: String) => if t.slot then CType.Slot(s"$name.w$at") else t
          val self: Var = Atom.Var(s"$name.f", CType.Boxed)
          val params = args.zipWithIndex.map((t, i) => Atom.Var(s"$name.a$i", own(t, i.toString)): Var)
          val result: Var = Atom.Var(s"$name.r", own(ret, "r"))
          val witnesses = (params :+ result).flatMap(Core.witnessOf)
          val choices = possible.map((code, tag) =>
            tag -> choice(byName(code), self, params, result.ctype, s"$name.$tag")
          )
          val chosen = choices match
            case List((_, only)) => only
            case _               => Let(result, Rhs.Switch(self, choices), Ret(result))
          Fn(name, self :: params ++ witnesses, result.ctype, chosen)
        }
      ))

    /** The call of `code`, converted where a slot meets a known type (Rule CM3.3). */
    private def choice(code: Fn, self: Var, args: List[Var], ret: CType, at: String): Expr =
      val moved = args.zip(code.params.drop(1)).zipWithIndex.map { case ((a, p), i) =>
        if a.ctype.slot && !p.ctype.slot then Atom.Var(s"$at.a$i", p.ctype) -> Some(a) else a -> None
      }
      val r: Var = Atom.Var(s"$at.r", if ret.slot && !code.ret.slot then code.ret else ret)
      val out: Var = Atom.Var(s"$at.out", ret)
      val after = if r.ctype == ret then Ret(r) else Let(out, Rhs.Move(r), Ret(out))
      val call = Let(r, Rhs.Call(code.name, self :: moved.map(_._1), runtime = false), after)
      moved.foldRight(call: Expr) {
        case ((v, Some(a)), e) => Let(v, Rhs.Move(a), e)
        case (_, e)            => e
      }
