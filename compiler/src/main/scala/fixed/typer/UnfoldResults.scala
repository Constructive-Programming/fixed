package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.source.Span

/** The refinement of what a derived `fold` gives of an `unfold` it is called on (`spec/effects.md` Rule E3.6.e, "Where a
  * refinement is established"). By induction on the value that the `unfold` builds: an integer field has the refinement
  * where each constructor that the step returns gives it one that has, and a recursive field is folded to a value that
  * has it. So the result has it where each function of the `fold` returns one that has, of such fields.
  */
object UnfoldResults:

  /** The constructors of the value that `D.unfold(…)` or `D.unfoldN(…)` builds. */
  private def built(s: TyperState, data: SymbolId, t: Tree): Option[List[Trees.StaticCall]] =
    def constructors(value: Tree): Option[List[Trees.StaticCall]] =
      val found = Ranges.tails(value).filterNot(s.typeOf(_).contains(Type.NeverType)).map {
        case Trees.StaticCall(_, Unfolding.skip, _, _)                              => Some(Nil)
        case c: Trees.StaticCall if UnfoldTermination.isDataConstructor(s, c, data) => Some(List(c))
        case _                                                                      => None
      }
      Option.when(found.forall(_.isDefined))(found.flatten.flatten)
    for
      call <- Option(Trees.bare(t)).collect { case c: Trees.StaticCall => c }
      how <- Unfolding.layered(call.method)
      args <- call.args
      step <- args.lift(how.step).collect { case l: Trees.LambdaExpr => constructors(l.body) }.flatten
      end <- if how.bounded then args.lastOption.flatMap(constructors) else Some(Nil)
    yield step ++ end

  /** `direct`, `s` after the prover was asked for the refinements of `met` on `arg` itself, unless it did not show them
    * and `arg` is a `fold` of an `unfold`: then they are established of each value they rest on, with `E107` at the ones
    * that the functions of the `fold` return without them. The result has them once the code of `arg` has returned, on
    * which the code at `at` relies ([[Reliance]]).
    */
  def established(s: TyperState, met: Met, ty: Type, arg: Tree, at: Span, direct: TyperState)(using
      ctx: Context
  ): TyperState =
    if direct.errors == s.errors then direct
    else
      inducted(s, met, ty, arg).fold(direct) { found =>
        val reliance = Reliance(s, ctx, at, callee = false)
        reliance.needed(reliance.code(arg, ctx.local))
        found
      }

  private def inducted(s: TyperState, met: Met, ty: Type, arg: Tree): Option[TyperState] =
    for
      fold <- Option(Trees.bare(arg)).collect { case m: Trees.MethodCall => m }
      data <- s.types.resolution(fold).collect { case Resolution.DerivedFold(d, Paras.Form.Fold) => d }
      made <- built(s, data, fold.receiver)
      variants = s.symbols.variantsOf(data).toList
      steps = fold.args.toList.flatten.collect { case l: Trees.LambdaExpr => l } if steps.size == variants.size
    yield
      def shown(si: TyperState, e: Tree, more: Map[SymbolId, Met]): TyperState =
        s.contextOf(e).fold(si)(at => Ranges.establish(si, met, ty, e, e.span)(using at.copy(met = at.met ++ more)))
      variants.zip(steps).foldLeft(s) { case (before, (v, step)) =>
        val values = made.filter(_.method == v.name).map(_.args.getOrElse(Nil))
        val (after, having) = s.symbols.fieldsOf(v.id).toList.zipWithIndex.foldLeft((before, Set.empty[Int])) {
          case ((si, has), (f, i)) if f.info == Members.declaredSelf(s.symbols, data) => (si, has + i)
          case ((si, has), (f, i)) if f.info == s.unifier.resolve(ty)                 =>
            val tried = values.flatMap(_.lift(i)).foldLeft(si)(shown(_, _, Map.empty))
            if tried.errors == si.errors then (tried, has + i) else (si, has)
          case (kept, _) => kept
        }
        Ranges.tails(step.body).filterNot(s.typeOf(_).contains(Type.NeverType)).foldLeft(after) { (si, e) =>
          val names = step.params.zipWithIndex.collect { case (p, i) if having(i) => p.name }
          val ids = s.contextOf(step.body).toList.flatMap(at => names.flatMap(at.local.get))
          shown(si, e, ids.map(_ -> met).toMap)
        }
      }
