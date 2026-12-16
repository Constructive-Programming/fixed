package fixed.backend

import fixed.util.Diagnostic

/** The use of a nested `fip fn` as a value ([[FipCalls]], Rule MM18.3). */
object FipValues:

  /** A nested `fip fn` that reuses an argument in place, used as a value (passed, stored, returned, called through
    * its closure), not by its name: a call through the closure cannot give it its arguments alone, and its one body
    * takes no other (Rule MM18.3). Its own closure handed to its code, as a call by name does, is not a use.
    */
  def apply(a: Analysed, f: Fn, caller: String): List[Diagnostic] =
    val lets = Core.lets(f.body)
    lets.collect {
      case (x, Rhs.Closure(code, _, _)) if a.nested.contains(code) && reuses(a, code) => (x, code)
    }.filter((x, code) => escapes(x, code, lets) || FipHeap.tails(f.body).contains(x)).map {
      (x, code) =>
        FipCheck.broken(
          a,
          code,
          FipCheck.at(a, x, f, code),
          s"a value at a call (Rule MM18.3): $caller uses `${a.shown(code)}` as a value, and a call through it " +
            "cannot give it its arguments alone; call it by its name"
        )
    }

  private def escapes(x: Atom.Var, code: String, lets: List[(Atom.Var, Rhs)]) =
    lets.exists {
      case (_, Rhs.Call(g, (c: Atom.Var) :: rest, false)) if Steps.origin(g) == code && c == x => rest.contains(x)
      case (_, _: Rhs.Closure)                                                                 => false
      case (_, rhs) => Core.atoms(rhs).contains(x) && Core.branches(rhs).isEmpty
    }

  /** Whether nested `fip fn` `code` reuses a part of an argument in place: a shared one would be overwritten. */
  private def reuses(a: Analysed, code: String) =
    a.demands.params.getOrElse(code, Nil).drop(1).exists(n =>
      n.root == Demand.Excl || n.parts.valuesIterator.contains(Demand.Excl)
    )
