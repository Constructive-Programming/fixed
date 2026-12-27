package fixed.backend

import scala.collection.mutable.{HashMap, LinkedHashSet}

import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** Which closures can reach each call of one, in the code that `main` runs (`spec/memory_management.md` Rule PR5.6.a):
  * every cell is followed from where it is built, through variables, fields, parameters and results, until nothing new
  * arrives anywhere. All cells built by one `let` count as one, and so do all calls of one function. What is given to the
  * runtime, but for its functions on strings, or to an entry of a capability table, may come back from any of them: a
  * handler's payload, for one.
  */
final private[backend] class Reaching(fns: List[Fn]):
  import Reaching.{Cell, Place}

  private val byName = fns.map(f => f.name -> f).toMap
  private val held = HashMap.empty[Place, Set[Cell]]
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

  private def put(p: Place, cells: Set[Cell]): Unit = if cells.nonEmpty then held(p) = at(p) ++ cells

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
      fields.zipWithIndex.foreach((a, i) => put(Place.Part(c, i), of(f, a)))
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
      case Accessors.Read(o, slot)                        => of(f, o).flatMap(c => at(Place.Part(c, slot)))
      case Rhs.Call(g, as, false)                         => call(f, g, as).getOrElse(outside(as))
      case Rhs.Catch(g, as)                               => call(f, g, as).getOrElse(outside(as))
      case FlatValues.Joined(as)                          => cell("", as)
      case FlatValues.Word(o, i)                          => of(f, o).flatMap(c => at(Place.Part(c, i)))
      case Rhs.Call(g, _, true) if Reaching.plain(g)      => Set.empty
      case Rhs.Call(_, as, true)                          => outside(as)
      case Rhs.CallTable(_, _, as, _)                     => outside(as)
      case Rhs.CallClosure(c, as, _)                      =>
        of(f, c).filter(o => byName.get(o.code).exists(Dispatch.takes(_, as.map(_.tpe), x.ctype))).flatMap { o =>
          called((f, x.name)) = called.getOrElse((f, x.name), Set.empty) + o.code
          byName(o.code).params.headOption.foreach(self => put(Place.Local(o.code, self.name), Set(o)))
          call(f, o.code, Atom.UnitC :: as).getOrElse(Set.empty)
        }
      case Rhs.Hole(c, slot) =>
        val hole = Cell(f, x.name, "")
        of(f, c).foreach(o => put(Place.Part(o, slot), at(Place.Part(hole, 0))))
        Set(hole)
      case Rhs.Fill(h, v) =>
        of(f, h).foreach(hole => put(Place.Part(hole, 0), of(f, v)))
        Set.empty
      case _: Rhs.Prim | _: Rhs.If | _: Rhs.Switch | _: Rhs.Panic | _: Rhs.Field | _: Rhs.Static => Set.empty

  /** What the call of `g` in `f` gives, if `g` is known. */
  private def call(f: String, g: String, as: List[Atom]): Option[Set[Cell]] =
    byName.get(g).map { to =>
      to.params.zip(as).foreach((p, a) => put(Place.Local(g, p.name), of(f, a)))
      result(to)
    }

private[backend] object Reaching:

  /** The cells that the `let` of `x` in `fn` builds: closures of code `code`, or, if it is empty, data; or the hole there. */
  final case class Cell(fn: String, x: String, code: String)

  /** Where a cell can be: in a variable of a function, in a field of a cell, in what a function returns, or in what the
    * runtime and the entries of capability tables hold.
    */
  enum Place:
    case Local(fn: String, x: String)
    case Part(cell: Cell, slot: Int)
    case Result(fn: String)
    case Outside

  /** Whether runtime function `g` neither keeps what it is given nor returns a part of it. */
  private def plain(g: String): Boolean = RuntimeCalls.pure(g) || g == "fx_hole"
