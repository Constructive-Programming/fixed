package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** `s.concat(x.show())` for a `u32` `x`, with no text for `x` alone (`spec/memory_management.md` Rule PR8.2.b): in
  * reference-counted code, where the drop right after the `concat` says that nothing else reads that text. `show` is
  * known by its body: a program may give `u32` one of its own.
  */
private[backend] object Digits:

  val calls: Map[String, String] =
    Map("fx_str_concat" -> "fx_str_concat_u32", RuntimeCalls.append -> "fx_str_append_u32")

  def apply(fns: List[Fn]): List[Fn] =
    val shown = fns.filter(shows).map(_.name).toSet
    if shown.isEmpty then fns
    else
      fns.map(f =>
        f.copy(body = Core.rebuilt(f.body) {
          case (s, Rhs.Call(show, List(x), false), Let(r, Rhs.Call(add, List(a, b), true), rest))
              if shown(show) && calls.contains(add) && b == s && a != s && Rc.undropped(rest, s) != rest =>
            Let(r, Rhs.Call(calls(add), List(a, x), runtime = true), Rc.undropped(rest, s))
          case (x, rhs, rest) => Let(x, rhs, rest)
        })
      )

  /** Whether `f` is the prelude's `show` of `u32`: `$natural(self.toU64(), false)`, a name no program can write, or the
    * same of another package ([[Relink]]).
    */
  private def shows(f: Fn): Boolean = (f.params, f.body) match
    case (
          List(x @ Atom.Var(_, CType.Int(32, false))),
          Let(w, Rhs.Prim(PrimOp.Widen | PrimOp.Convert, List(y)), Let(r, Rhs.Call(natural, as, false), Ret(z)))
        ) => natural.takeWhile(c => c != ':' && c != '[') == "$natural" && x == y && as == List(w, Atom.BoolC(false)) &&
      r == z
    case _ => false
