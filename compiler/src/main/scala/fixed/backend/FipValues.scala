package fixed.backend

import fixed.diagnostics.Diagnostic

/** The use of a nested `fip fn` as a value ([[FipCalls]], Rule MM18.3). */
object FipValues:

  /** A nested `fip fn` that reuses an argument in place, used as a value ([[Dispatch.Used]]), not by its name: a call
    * through the closure cannot give it its arguments alone, and its one body takes no other (Rule MM18.3).
    */
  def apply(a: Analysed): List[Diagnostic] =
    a.closures.used.filter(u => a.nested.contains(u.code) && reuses(a, u.code)).map(u =>
      FipCheck.broken(
        a,
        u.code,
        FipCheck.at(a, u.closure, u.by, u.code),
        s"a value at a call (Rule MM18.3): `${a.shown(Steps.origin(u.by.instance))}` uses `${a.shown(u.code)}` as a " +
          "value, and a call through it cannot give it its arguments alone; call it by its name"
      )
    )

  /** Whether nested `fip fn` `code` reuses a part of an argument in place: a shared one would be overwritten. */
  private def reuses(a: Analysed, code: String) =
    a.demands.params.getOrElse(code, Nil).drop(1).exists(n =>
      n.root == Demand.Excl || n.parts.valuesIterator.contains(Demand.Excl)
    )
