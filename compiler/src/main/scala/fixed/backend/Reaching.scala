package fixed.backend

import scala.collection.mutable.{HashMap, LinkedHashSet}

import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** Which closures can reach each call of one, in the code that `main` runs (`spec/memory_management.md` Rule PR5.6.a):
  * every cell is followed from where it is built, through variables, fields, parameters and results, until nothing new
  * arrives anywhere. All cells built by one `let` count as one, and so do all calls of one function. What is given to the
  * runtime, but for its functions on strings, or to an entry of a capability table, may come back from any of them: a
  * handler's payload, for one.
  *
  * [[Yields]] splits the code after this, so a resumed computation has no code here yet. The value given to `resume` is
  * given to the runtime, and is what the operation gives. What `resume` gives is what the handled computation gives,
  * wherever a `handle` with that prompt runs it.
  *
  * The words of a flat value (Rule CM3.9) are joined into one, and lie in a cell one after another. Code that knows the
  * type reads one of them, and code that does not the value as a whole, so both find what the other put there: from a field
  * of unknown size on, a cell's parts are [[Reaching.anywhere]] in it.
  */
final private[backend] class Reaching(fns: List[Fn]):
  import Reaching.{Cell, Place, anywhere, words}

  private val byName = fns.map(f => f.name -> f).toMap
  private val held = HashMap.empty[Place, Set[Cell]]

  /** Where each cell has parts. */
  private val slots = HashMap.empty[Cell, Set[Int]]
  private val run = LinkedHashSet.from(List("main").filter(byName.contains))
  private val called = HashMap.empty[(String, String), Set[String]]
  settle()

  /** The codes of the closures that the call bound to `x` in `f` may call, if `main` runs `f`. */
  def codes(f: String, x: String): Option[Set[String]] =
    Option.when(run(f))(called.getOrElse((f, x), Set.empty))

  @annotation.tailrec
  private def settle(): Unit =
    val before = size
    run.toList.flatMap(byName.get).foreach { f =>
      Core.tableEntries(f.body).flatMap(byName.get).foreach { entry =>
        entry.params.foreach(p => put(Place.Local(entry.name, p.name), at(Place.Outside)))
        put(Place.Outside, result(entry))
      }
      follow(f.name, f.body, Place.Result(f.name))
    }
    held.toList.foreach {
      case (Place.Part(c, _), cells) if at(Place.Outside)(c) => put(Place.Outside, cells)
      case _                                                 => ()
    }
    if size != before then settle()

  private def size: Int = run.size + held.valuesIterator.map(_.size).sum

  private def at(p: Place): Set[Cell] = held.getOrElse(p, Set.empty)

  private def put(p: Place, cells: Set[Cell]): Unit =
    if cells.nonEmpty then
      held(p) = at(p) ++ cells
      p match
        case Place.Part(c, slot) => slots(c) = slots.getOrElse(c, Set.empty) + slot
        case _                   => ()

  /** What `c` holds, wherever. */
  private def parts(c: Cell): Set[Cell] = slots.getOrElse(c, Set.empty).flatMap(i => at(Place.Part(c, i)))

  /** `cells`, and the words of those that are joined ones. */
  @annotation.tailrec
  private def loose(cells: Set[Cell], found: Set[Cell] = Set.empty): Set[Cell] =
    if cells.isEmpty then found
    else
      val all = found ++ cells
      loose(cells.filter(_.code == words).flatMap(parts) -- all, all)

  /** `cells` of a value of type `from`, for code that has it as one of type `to`: where only that code knows the type, it
    * takes the one word of a value that the other joined.
    */
  private def known(cells: Set[Cell], from: CType, to: CType): Set[Cell] =
    if from.slot && !to.slot then loose(cells) else cells

  /** What code that knows the type of part `slot` of `cells` finds there. */
  private def part(cells: Set[Cell], slot: Int): Set[Cell] =
    cells.flatMap(c => at(Place.Part(c, slot))) ++ loose(cells.flatMap(c => at(Place.Part(c, anywhere))))

  /** What a call of `f` returns; `main` runs it. */
  private def result(f: Fn): Set[Cell] =
    run += f.name
    at(Place.Result(f.name))

  /** Follow `e`, of function `f`, whose value goes to `into`. */
  private def follow(f: String, e: Expr, into: Place): Unit =
    e match
      case Ret(a)         => put(into, of(f, a))
      case Dup(_, b)      => follow(f, b, into)
      case Drop(_, b)     => follow(f, b, into)
      case Let(x, rhs, b) =>
        put(Place.Local(f, x.name), made(f, x, rhs))
        rhs match
          case Rhs.Call("fx_yield_start" | "fx_yield_start_op", _, true) => put(into, at(Place.Outside))
          case Rhs.Catch(g, _)                                           =>
            Reaching.prompt(b).map(Place.Subject(_)).foreach { subject =>
              if byName.contains(g) then put(subject, at(Place.Local(f, x.name)))
              else put(Place.Local(f, x.name), at(subject))
            }
          case _ => ()
        Core.branches(rhs).foreach(follow(f, _, Place.Local(f, x.name)))
        follow(f, b, into)

  private def of(f: String, a: Atom): Set[Cell] =
    a match
      case v: Atom.Var => at(Place.Local(f, v.name))
      case _           => Set.empty

  /** What `rhs`, bound to `x` in `f`, gives, but for its branches. */
  private def made(f: String, x: Atom.Var, rhs: Rhs): Set[Cell] =
    def cell(code: String, fields: List[Atom]): Set[Cell] =
      val c = Cell(f, x.name, code)
      val known = if code == words && x.ctype.slot then 0 else fields.takeWhile(!_.tpe.slot).size
      fields.zipWithIndex.foreach((a, i) => put(Place.Part(c, if i < known then i else anywhere), of(f, a)))
      Set(c)
    def outside(as: List[Atom]): Set[Cell] =
      as.foreach(a => put(Place.Outside, of(f, a)))
      at(Place.Outside)
    rhs match
      case Rhs.Move(a)                                    => of(f, a)
      case _: Rhs.Con | _: Rhs.Reuse if x.ctype.immediate => Set.empty
      case Rhs.Con(_, as)                                 => cell("", as)
      case Rhs.Reuse(_, _, as, _)                         => cell("", as)
      case Rhs.Closure(code, as, _)                       => cell(code, as)
      case Rhs.Field(o, slot, past)                       =>
        if x.ctype.slot || past.witnesses.nonEmpty then of(f, o).flatMap(parts) else part(of(f, o), slot)
      case Accessors.Read(o, _)                => loose(of(f, o) ++ of(f, o).flatMap(parts))
      case Rhs.Call(Accessors.build, as, true) => cell(words, as)
      case Rhs.Call(Accessors.fit, as, true)   => of(f, as.head) ++ cell(words, as.take(1))
      case Rhs.Call(g, as, false)              => call(f, g, as, x).getOrElse(outside(as))
      case Rhs.Catch(g, as)                    => call(f, g, as, x).getOrElse(outside(as))
      case FlatValues.Joined(as)               => cell(words, as)
      case FlatValues.Word(o, i)               =>
        val (joined, whole) = of(f, o).partition(_.code == words)
        whole ++ part(joined, i)
      case Rhs.Call("fx_array_new", _, true)                               => cell("", Nil)
      case Rhs.Call(Arrays.Own | Arrays.Alone | Arrays.Part, a :: _, true) => of(f, a)
      case Rhs.Call(g, a :: _ :: v :: _, true) if Arrays.writes(g)         =>
        of(f, a).foreach(c => put(Place.Part(c, anywhere), of(f, v)))
        Set.empty
      case Rhs.Call(g, _, true) if Reaching.plain(g) => Set.empty
      case Rhs.Call(_, as, true)                     => outside(as)
      case Rhs.CallTable(_, _, as, _)                => outside(as)
      case Rhs.CallClosure(c, as, _)                 =>
        of(f, c).filter(o => byName.get(o.code).exists(Dispatch.takes(_, as.map(_.tpe), x.ctype))).flatMap { o =>
          called((f, x.name)) = called.getOrElse((f, x.name), Set.empty) + o.code
          byName(o.code).params.headOption.foreach(self => put(Place.Local(o.code, self.name), Set(o)))
          call(f, o.code, Atom.UnitC :: as, x).getOrElse(Set.empty)
        }
      case Rhs.Hole(c, slot, past) =>
        val hole = Cell(f, x.name, "")
        of(f, c).foreach { o =>
          put(Place.Part(o, if past.witnesses.isEmpty then slot else anywhere), at(Place.Part(hole, 0)))
          put(Place.Part(o, anywhere), at(Place.Part(hole, anywhere)))
        }
        Set(hole)
      case Rhs.Fill(h, v) =>
        of(f, h).foreach(hole => put(Place.Part(hole, if v.tpe.slot then anywhere else 0), of(f, v)))
        Set.empty
      case _: Rhs.Prim | _: Rhs.If | _: Rhs.Switch | _: Rhs.Panic | _: Rhs.Field | _: Rhs.Static | _: Rhs.Needs =>
        Set.empty

  /** What the call `x` of `g` in `f` gives, if `g` is known. */
  private def call(f: String, g: String, as: List[Atom], x: Atom.Var): Option[Set[Cell]] =
    byName.get(g).map { to =>
      to.params.zip(as).foreach((p, a) => put(Place.Local(g, p.name), known(of(f, a), a.tpe, p.ctype)))
      known(result(to), to.ret, x.ctype)
    }

private[backend] object Reaching:

  /** The code of a cell that stands for the joined words of a value. */
  private val words = "words"

  /** The slot of a part that nobody knows the place of. */
  private val anywhere = -1

  /** The cells that the `let` of `x` in `fn` builds: closures of code `code`, or, if it is empty, data; or the hole there. */
  final case class Cell(fn: String, x: String, code: String)

  /** Where a cell can be: in a variable of a function, in a field of a cell, in what a function returns, in what the
    * computation that a `handle` with a prompt runs returns, or in what the runtime and the entries of capability tables
    * hold.
    */
  enum Place:
    case Local(fn: String, x: String)
    case Part(cell: Cell, slot: Int)
    case Result(fn: String)
    case Subject(prompt: String)
    case Outside

  /** Whether runtime function `g` neither keeps what it is given nor returns a part of it. */
  private def plain(g: String): Boolean = RuntimeCalls.pure(g) || g == "fx_hole"

  /** The prompt of the `handle` whose subject was run just before `after`, if one of its clauses captures. */
  private def prompt(after: Expr): Option[String] =
    Core.lets(after).collectFirst { case (_, Rhs.Call("fx_yield_catch", List(v: Atom.Var), true)) => v.name }
