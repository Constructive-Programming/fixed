package fixed.parsing

import fixed.parsing.Parser.*

/** What `par` makes of the call after it (`spec/quantities.md` Rule Q5.13.e.1): the same call, each argument that takes
  * something to compute marked as a lane ([[Trees.Lane]]). An operator gets here only in parentheses: without them it is
  * read after the `par`. A `tabulate` or a `fold` is one lane as a whole, and its steps are what runs in parallel.
  */
private[parsing] object Lanes:

  /** `call` with its lanes, or `call` itself and `P020`. */
  def apply(par: Span, call: Tree)(using Reporter): Tree =
    def lane(t: Tree): Tree = if free(t) then t else Trees.Ascribed(t, Trees.Lane(par, t.span), t.span)
    val marked = call match
      case t: Trees.Apply      => Some(t.copy(args = t.args.map(lane)))
      case t: Trees.StaticCall => Some(t.copy(selection = in(t.selection, lane)))
      case t: Trees.MethodCall =>
        Some(t.copy(receiver = lane(t.receiver), selection = in(t.selection, lane)))
      case t: Trees.TupleExpr => Some(t.copy(elements = t.elements.map(lane)))
      case t: Trees.ListExpr  => Some(t.copy(elements = t.elements.map(lane)))
      case t: Trees.StructLit => Some(t.copy(fields = t.fields.map((n, v) => n -> lane(v))))
      case t: Trees.BinOp if !Set(Trees.BinOperator.And, Trees.BinOperator.Or)(t.op) =>
        Some(t.copy(lhs = lane(t.lhs), rhs = lane(t.rhs)))
      case _ => None
    def refused(what: String): Tree =
      val unread = Trees.subtrees(call).exists {
        case _: Trees.Error => true
        case _              => false
      }
      if !unread then
        summon[Reporter].error(
          DiagCode.P020,
          par,
          s"`par` computes the arguments of a call in parallel, $what",
          Some("a name, a literal and a lambda are no lanes; `par` binds tighter than an operator: `par (f(x) + g(y))`")
        )
      call
    marked match
      case _ if Trees.tabulates(call) || Trees.folds(call) =>
        Trees.Ascribed(call, Trees.Lane(par, call.span, whole = true), call.span)
      case None    => refused("and there is no call here")
      case Some(t) =>
        val n = Trees.children(t).count {
          case Trees.Ascribed(_, Trees.Lane(`par`, _, _), _) => true
          case _                                             => false
        }
        if n >= 2 && n <= 8 then t
        else refused(s"two to eight of them, and here ${if n == 1 then "is one" else s"are $n"} to compute")

  /** `lhs |> rhs`: with a `par` before a `fold` on the right, the pipe as a whole is the lane. */
  def piped(lhs: Tree, rhs: Tree, at: Span): Tree = rhs match
    case Trees.Ascribed(call, l: Trees.Lane, _) if l.whole && Trees.folds(call) =>
      Trees.Ascribed(Trees.Pipe(lhs, call, at), l.copy(span = at), at)
    case _ => Trees.Pipe(lhs, rhs, at)

  private def in(s: Trees.Selection, lane: Tree => Tree) = s.copy(args = s.args.map(_.map(lane)))

  /** Whether `t` takes nothing to compute: a name, that of a constructor included, a literal or a lambda. */
  private def free(t: Tree): Boolean =
    Trees.bare(t) match
      case _: (Trees.Ident | Trees.LambdaExpr | Trees.UnitLit | Trees.Error)                    => true
      case _: (Trees.IntLit | Trees.FloatLit | Trees.StringLit | Trees.CharLit | Trees.BoolLit) => true
      case Trees.UnaryOp(_, _: (Trees.IntLit | Trees.FloatLit), _)                              => true
      case Trees.StaticCall(_, name, None, _)                                                   => name.head.isUpper
      case _                                                                                    => false
