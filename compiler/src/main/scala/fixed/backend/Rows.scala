package fixed.backend

import fixed.backend.Atom.Var

/** The loop that fills an array ([[Lanes.loop]]) row by row, where its step takes a position `i` apart into `i % w` and
  * `i / w`, as `Grid.tabulate` does. The emitted loop counts both: one division at its start, which each lane has its
  * own of, and none for an element. It is a loop over the rows with one over the columns inside, so that LLVM computes
  * once for a row what does not depend on the column.
  */
private[backend] object Rows:

  /** In a function: `index % width` is `column` and `index / width` is `line`. */
  final case class Row(index: Var, width: Var, column: Var, line: Var)

  /** The code to emit, with the row of each loop that counts it and of each step that is given it. */
  final case class Counted(fns: List[Fn], loops: Map[String, Row], steps: Map[String, Row]):

    /** The variable that holds `op(args)` in the function `f`, if it is counted. */
    def quotient(f: String, op: PrimOp, args: List[Atom]): Option[Var] = (loops.get(f) ++ steps.get(f)).find(r =>
      args.startsWith(List(r.index, r.width))
    ).flatMap(r =>
      op match
        case PrimOp.Rem => Some(r.column)
        case PrimOp.Div => Some(r.line)
        case _          => None
    )

  /** The function `step` divides the position of the loop `loop`, which calls it, or is it. */
  final private case class Found(loop: String, outer: Row, step: String, inner: Row)

  /** `fns`, each step given the column and the line after its own parameters. Only a step that nothing else calls is, and
    * the functions of `named` stay as they are.
    *
    * ponytail: one width for a loop, divided by in the loop or in a function it calls; follow deeper calls if a program
    * needs it.
    */
  def apply(fns: List[Fn], named: Set[String]): Counted =
    val byName = fns.map(f => f.name -> f).toMap
    val called = fns.map(f => f.name -> Core.lets(f.body).flatMap((_, r) => LoopHints.started(r))).toMap
    val times = called.values.flatten.groupMapReduce(_._1)(_ => 1)(_ + _)
    val found = fns.flatMap { f =>
      val steps = (f -> f.params) :: called(f.name).collect {
        case (g, as) if times(g) == 1 && !named(g) && byName.contains(g) => byName(g) -> as
      }
      Lanes.loop(f).filterNot(_ => named(f.name)).flatMap(at =>
        steps.flatMap((g, as) => divided(f, f.params(at.index), g, g.params.zip(as).toMap)).headOption
      )
    }
    val loops = found.map(r => r.loop -> r).toMap
    val steps = found.filter(r => r.step != r.loop).map(r => r.step -> r.inner).toMap
    val counted = fns.map { f =>
      val body = loops.get(f.name).fold(f.body)(r =>
        def both(as: List[Atom]) = as ++ List(r.outer.column, r.outer.line)
        Core.mapLets(f.body) { (_, rhs) =>
          rhs match
            case Rhs.Call(r.step, as, false) if r.step != f.name => Rhs.Call(r.step, both(as), runtime = false)
            case Rhs.Catch(r.step, as)                           => Rhs.Catch(r.step, both(as))
            case _                                               => rhs
        }
      )
      f.copy(params = f.params ++ steps.get(f.name).toList.flatMap(r => List(r.column, r.line)), body = body)
    }
    Counted(counted, loops.map((f, r) => f -> r.outer), steps)

  /** The first division in `step`, given `args` by the loop `f`, of `f`'s position `index` by what `f` passes on. */
  private def divided(f: Fn, index: Var, step: Fn, args: Map[Var, Atom]): Option[Found] =
    val standing = Lanes.standing(f).map(f.params(_))
    Core.lets(step.body).collectFirst(Function.unlift {
      case (_, Rhs.Prim(op, (i: Var) :: (w: Var) :: _)) if divides(op) && args.get(i).contains(index) =>
        args.get(w).collect { case by: Var if standing(by) => Found(f.name, row(index, by), step.name, row(i, w)) }
      case _ => None
    })

  @annotation.tailrec
  private def divides(op: PrimOp): Boolean =
    op match
      case PrimOp.Div | PrimOp.Rem        => true
      case PrimOp.Checked(inner, _, _, _) => divides(inner)
      case PrimOp.Saturating(inner, _)    => divides(inner)
      case _                              => false

  private def row(i: Var, w: Var): Row =
    Row(i, w, i.copy(name = s"column.${i.name}"), i.copy(name = s"line.${i.name}"))

  /** What the emitter declares for [[head]]. */
  val declarations: String = "declare i64 @llvm.umin.i64(i64, i64)\ndeclare i64 @llvm.umax.i64(i64, i64)"

  /** From the entry to the block `loop`, the inner loop: the outer one's block, `rows`, which starts at the loop's first
    * position or at a row's, and finds where the row or the array ends. `next`: the position after the one that the
    * inner loop did last; `end`: the parameter with the array's size. A width of 0 counts as 1: no step then divides.
    */
  def head(r: Row, end: Var, next: String): String =
    val (c, l, i) = (r.column.name, r.line.name, r.index.name)
    s"""  %by.$c = call i64 @llvm.umax.i64(i64 %${r.width.name}.in, i64 1)
       |  %first.$c = urem i64 %$i.in, %by.$c
       |  %first.$l = udiv i64 %$i.in, %by.$c
       |  br label %rows
       |rows:
       |  %start.$i = phi i64 [ %$i.in, %entry ], [ $next, %row.next ]
       |  %start.$c = phi i64 [ %first.$c, %entry ], [ 0, %row.next ]
       |  %$l = phi i64 [ %first.$l, %entry ], [ %next.$l, %row.next ]
       |  %left.$c = sub i64 %by.$c, %start.$c
       |  %left.$i = sub i64 %${end.name}.in, %start.$i
       |  %size.$c = call i64 @llvm.umin.i64(i64 %left.$c, i64 %left.$i)
       |  %end.$c = add i64 %start.$i, %size.$c
       |  br label %loop
       |""".stripMargin

  /** What parameter `p` is when the inner loop starts, and from where. */
  def first(r: Row, p: Var): String = s"%${if p == r.index then s"start.${p.name}" else s"${p.name}.in"}, %rows"

  /** The column in the inner loop, whose last block is `from`. */
  def phi(r: Row, from: String): String =
    val c = r.column.name
    s"  %$c = phi i64 [ %start.$c, %rows ], [ %next.$c, %$from ]\n"

  /** The jump back to the inner loop, or at the end of a row to the outer one; `next` as for [[head]]. */
  def back(r: Row, next: String): String =
    val (c, l) = (r.column.name, r.line.name)
    s"""  %next.$c = add nuw i64 %$c, 1
       |  %more.$c = icmp ult i64 $next, %end.$c
       |  br i1 %more.$c, label %loop, label %row.next
       |row.next:
       |  %next.$l = add nuw i64 %$l, 1
       |  br label %rows""".stripMargin
