package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type}
import fixed.source.Span

import Origins.{Found, Place, Scope, Source, Step}
import Weights.{Fields, Functions, Weight}

/** How much a value of a data type weighs: what its constructors weigh together (`spec/type_system.md` Rule 7.4.h,
  * point 1). A constructor weighs nothing where no field of it counts, else the number of its fields of the type itself,
  * at least 1. A field counts that may hold a value of a data type, and one of a type parameter only where `deep`: a
  * list of trees weighs its length, or with `deep` its length and what its trees weigh.
  *
  * It is a number of the compiler's own, with no limit, where `xs.size()` is a `u64` that wraps. What is known of it is
  * a bound from above over the weights of what the names in scope are bound to, and no prover is asked.
  */
final private[typer] class Weights(s: TyperState, places: Origins, functions: Functions, deep: Boolean):

  private def light(t: Type): Boolean = s.unifier.resolve(t) match
    case _: (Type.PrimType | Type.ArrowType | Type.Generic) | Type.UnitType => true
    case of                                                                 => Ranges.isArray(s, of)

  private def counts(field: Type): Boolean = !light(field) &&
    (deep ||
      (field match
        case Type.TypeRef(p, _) => s.symbols(p).kind != SymKind.TypeParam
        case _                  => true))

  private val constructors = mutable.Map.empty[SymbolId, Fields]

  /** What a constructor of `variant`, or of a tuple of `size` elements, weighs, and which of its fields count. */
  private def constructor(variant: Option[SymbolId], size: Int): Fields =
    variant.fold(Fields(0, List.fill(size)(true)))(v =>
      constructors.getOrElseUpdate(
        v, {
          val fields = s.symbols.fieldsOf(v).map(_.info).toList
          val counted = fields.map(counts)
          val same = fields.count(_ == Members.declaredSelf(s.symbols, s.symbols(v).owner))
          Fields(if counted.contains(true) then same.max(1) else 0, counted)
        }
      )
    )

  /** `w` with what the constructors `at` say in place of the values they build. */
  private def spread(w: Weight, at: Map[Place, Step]): Weight =
    Weight.sum(Weight(w.least) :: w.parts.toList.map { (p, k) =>
      at.get(p).fold(Weight(0, Map(p -> k))) { step =>
        val of = constructor(step.variant, step.fields)
        val inside = of.counted.zipWithIndex.collect { case (true, i) => p / step.copy(field = i) -> k }
        spread(Weight(of.weight * k, inside.toMap), at)
      }
    })

  /** `w`, spread, with what it has of `p` as so many times `p`; none where a part of that does not count in `p`. */
  private def gathered(w: Weight, p: Place, at: Map[Place, Step]): Option[Weight] =
    val (in, rest) = w.parts.partition((q, _) => q.root == p.root && q.steps.startsWith(p.steps))
    val whole = spread(Weight.of(p), at)
    val k = in.values.maxOption.getOrElse(0)
    Option.when(in.keySet.subsetOf(whole.parts.keySet))(Weight(w.least - k * whole.least, rest) + Weight.of(p) * k)

  /** `w` with, for what a `let` binds or a pattern takes apart, what the code that gives it weighs. */
  private def settled(w: Weight, at: Map[Place, Step]): Option[Weight] =
    def source(root: Either[SymbolId, Source]) =
      root.fold(s.lets.get, from => s.contextOf(from.code).map(from.code -> _.local))
    val flat = spread(w, at)
    flat.parts.keysIterator.map(_.root).flatMap(r => source(r).map(r -> _)).nextOption() match
      case None                        => Some(flat)
      case Some((root, (code, scope))) =>
        for
          g <- gathered(flat, Place(root), at)
          of <- weight(code, scope)
          (whole, rest) = g.parts.partition(_._1.root == root)
          all <- settled(Weight(g.least, rest) + of * whole.values.sum, at)
        yield all

  /** `w`, what a value weighs at the end of code with the names `inner`, over what is known where `outer` are the names. */
  private def leaving(w: Weight, inner: Scope, outer: Scope): Option[Weight] =
    val (in, out) = (places.known(inner), places.known(outer))
    def stays(p: Place) = p.steps.indices.forall(i => out.contains(p.copy(steps = p.steps.take(i))))
    settled(w, in).flatMap(flat =>
      in.keysIterator.filter(p => !out.contains(p) && stays(p))
        .foldLeft(Option(flat))((w, p) => w.flatMap(gathered(_, p, in)))
    )

  /** The most that `t` weighs in `scope`; none where nothing says it. */
  private def weight(t: Tree, scope: Scope): Option[Weight] =
    if s.typeOf(t).exists(light) then Some(Weight(0))
    else
      places.of(t, scope).map(Weight.of).orElse(t match
        case Trees.Ascribed(a, _, _)                           => weight(a, scope)
        case places.Built(v, args)                             => built(constructor(v, args.size), args, scope)
        case Trees.ListExpr(es, _)                             => Weight.all(es.map(e => built(cons, List(e), scope)))
        case _: (Trees.IfExpr | Trees.MatchExpr | Trees.Block) =>
          branches(t)((w, in) => leaving(w, in, scope)).flatMap(_.reduceOption(_.max(_)))
        case m: Trees.MethodCall => member(m, scope).orElse(called(m, scope))
        case _                   => called(t, scope))

  private lazy val list: Option[SymbolId] = s.symbols.prelude.get("List")
  private lazy val cons: Fields = constructor(list.flatMap(s.symbols.variantsOf(_).find(_.name == "Cons")).map(_.id), 2)

  private def built(as: Fields, args: List[Tree], scope: Scope): Option[Weight] =
    Weight.all(as.counted.zip(args).collect { case (true, a) => weight(a, scope) }).map(_ + Weight(as.weight))

  /** What `read` makes of the weight at the end of each branch of `t` that returns and the names there, for every one. */
  private def branches[A](t: Tree)(read: (Weight, Scope) => Option[A]): Option[List[A]] =
    Ranges.leaves(s, t, 0).flatMap(ends =>
      val found = ends.map((end, _, in) => weight(end, in).flatMap(read(_, in)))
      Option.when(found.forall(_.isDefined))(found.flatten)
    )

  /** The most that what `t` holds at `steps` weighs. */
  def at(t: Tree, scope: Scope, steps: List[Step]): Option[Weight] = places.at(t, scope, steps).flatMap {
    case Found.Code(a, in) => weight(a, in)
    case Found.At(p)       => Some(Weight.of(p))
    case Found.Other       => None
  }

  /** Whether `next` is less than `now` where the names of `scope` are bound; none where it may be more. */
  def falls(next: Weight, now: Weight, scope: Scope): Option[Boolean] =
    val at = places.known(scope)
    val before = spread(now, at)
    settled(next, at).filter(_.within(before)).map(_.least < before.least)

  private def isList(t: Tree): Boolean = s.typeOf(t).flatMap(Ranges.dataType(s, _)).exists(list.contains)

  /** A call of a member that the compiler derives, or of `fold` or `foldRight` on a list. */
  private def member(m: Trees.MethodCall, scope: Scope): Option[Weight] =
    val beside = (s.types.resolution(m), Folds.start(s, m)) match
      case (Some(Resolution.DerivedFold(data, Paras.Form.Fold)), _) => folded(data, m.args.toList.flatten)
      case (_, Some((init, (step, passed)))) if isList(m.receiver)  =>
        weight(init, scope).filter(_ => adds(step, passed))
      case _ if s.memberOf(m).contains("Functor" -> "map") && derives(m, scope) =>
        val plain = s.typeOf(m).exists { case Type.TypeRef(_, as) => as.lastOption.exists(light); case _ => false }
        Option.when(!deep || plain)(Weight(0))
      case _ => None
    beside.flatMap(b => weight(m.receiver, scope).map(_ + b))

  /** Whether the `map` that `m` calls is the derived one, which keeps every constructor. */
  private def derives(m: Trees.MethodCall, scope: Scope): Boolean =
    isList(m.receiver) || functions.of(m, scope).isEmpty &&
      s.typeOf(m.receiver).flatMap(Ranges.dataType(s, _)).exists(s.symbols(_).owner == SymbolId.Root)

  /** Whether the step `l` of a `fold` of a list gives at most what was `passed` to it, its element and one constructor. */
  private def adds(l: Trees.LambdaExpr, passed: String): Boolean =
    s.contextOf(l.body).map(_.local).exists { in =>
      val passes = l.params.filter(p => deep || p.name == passed).flatMap(p => in.get(p.name))
      weight(l.body, in).flatMap(falls(_, Weight(1) + Weight.each(passes), in)).isDefined
    }

  /** What a derived `fold` by `steps` of a value of type `data` weighs at most beside that value: what the steps add for
    * a variant with nothing folded, where no step adds more to what its variant weighs.
    */
  private def folded(data: SymbolId, steps: List[Tree]): Option[Weight] =
    val self = Members.declaredSelf(s.symbols, data)
    val each = s.symbols.variantsOf(data).toList.zip(steps).map { (v, step) =>
      val fields = s.symbols.fieldsOf(v.id).map(_.info).toList
      val plain = fields.forall(f => f == self || Members.foldedSelf(s.symbols, data, f, Type.UnitType) == f)
      step match
        case l: Trees.LambdaExpr if plain =>
          for
            in <- s.contextOf(l.body).map(_.local)
            made <- weight(l.body, in).flatMap(settled(_, places.known(in)))
          yield
            val params = l.params.map(p => in.get(p.name))
            val of = constructor(Some(v.id), fields.size)
            val inside = params.zip(of.counted).collect { case (Some(id), true) => id }
            val again = params.zip(fields).collect { case (Some(id), `self`) =>
              made.parts.getOrElse(Place(Left(id)), 0)
            }
            (
              made,
              Weight(of.weight) + Weight.each(inside),
              Option.when(fields.contains(self))(again.sum),
              params.flatten
            )
        case _ => None
    }
    Option.when(each.nonEmpty && each.forall(_.isDefined))(each.flatten).flatMap { all =>
      val more = all.collect { case (made, whole, None, _) => made.beyond(whole) }.foldLeft(Weight(0))(_.max(_))
      val own = all.flatMap(_._4).map(Left(_)).toSet[Either[SymbolId, Source]]
      Option.when(
        !more.parts.keySet.map(_.root).exists(own) &&
          all.forall((made, whole, again, _) => (made + more * again.getOrElse(0)).within(whole + more))
      )(more)
    }

  /** What a call of a function whose body is known weighs, over its arguments. */
  private def called(t: Tree, scope: Scope): Option[Weight] =
    functions.of(t, scope).flatMap { (fn, args) =>
      val passes =
        parameters(fn).zip(args).collect { case (Some(id), a) => Left(id) -> a }.toMap[Either[SymbolId, Source], Tree]
      result(fn).flatMap(w =>
        Weight.all(w.parts.toList.map((p, k) => passes.get(p.root).flatMap(at(_, scope, p.steps)).map(_ * k)))
          .map(_ + Weight(w.least))
      )
    }

  private def names(fn: Trees.FnLike): Scope = fn.body.flatMap(s.contextOf).fold(Map.empty)(_.local)
  private def parameters(fn: Trees.FnLike): List[Option[SymbolId]] = Totality.parameters(fn).map(names(fn).get)

  /** What the result of a function, by its place and name, weighs at most over its parameters, once it was read. */
  private val results = mutable.Map.empty[(Span, String), Option[Weight]]
  private val (reading, again) = (mutable.Set.empty[(Span, String)], mutable.Set.empty[(Span, String)])

  /** For one that calls itself: the first of its parameters, or all of them together, that its body does not exceed where
    * its own calls do not.
    */
  private def result(fn: Trees.FnLike): Option[Weight] =
    val key = fn.span -> fn.name
    if reading(key) then again += key
    results.getOrElse(
      key,
      if reading(key) then None
      else
        reading += key
        val before = results.toMap
        def reset() =
          results.clear()
          results ++= before
        def supposing(w: Weight) =
          reset()
          results(key) = Some(w)
          fn.body.exists(branches(_)((end, in) => falls(end, w, in)).isDefined) || { reset(); false }
        val params = parameters(fn).flatten
        val found = fn.body.flatMap(b => weight(b, names(fn)).flatMap(leaving(_, names(fn), names(fn)))).orElse(
          if again(key) then (params.map(List(_)) :+ params).map(Weight.each).find(supposing) else None
        )
        reading -= key
        results(key) = found
        found
    )

private[typer] object Weights:
  /** A constructor: its own weight, and which of its fields count. */
  final case class Fields(weight: Int, counted: List[Boolean])

  /** `least` and each of `parts` so many times. */
  final case class Weight(least: Int, parts: Map[Place, Int] = Map.empty):
    private def joined(that: Weight)(f: (Int, Int) => Int) =
      val all = (parts.keySet ++ that.parts.keySet).map(p => p -> f(parts.getOrElse(p, 0), that.parts.getOrElse(p, 0)))
      Weight(f(least, that.least), all.toMap.filter(_._2 > 0))
    def +(that: Weight): Weight = joined(that)(_ + _)
    def max(that: Weight): Weight = joined(that)(_ max _)
    def beyond(that: Weight): Weight = joined(that)((a, b) => (a - b).max(0))
    def within(that: Weight): Boolean = beyond(that) == Weight(0)
    def *(k: Int): Weight = Weight(least * k, parts.map((p, n) => p -> n * k).filter(_._2 > 0))

  object Weight:
    def of(p: Place): Weight = Weight(0, Map(p -> 1))
    def each(ids: List[SymbolId]): Weight = sum(ids.map(id => of(Place(Left(id)))))
    def sum(ws: List[Weight]): Weight = ws.foldLeft(Weight(0))(_ + _)
    def all(ws: List[Option[Weight]]): Option[Weight] = Option.when(ws.forall(_.isDefined))(sum(ws.flatten))

  /** The functions of `tree` and the prelude that a call names or runs, with their bodies. */
  final class Functions(s: TyperState, tree: Tree, places: Origins):
    private lazy val named: Map[SymbolId, Trees.FnLike] =
      Stdlib.functions(Some(tree), s.symbols) ++ Trees.subtrees(tree)
        .collect { case f: Trees.FnLike if f.body.isDefined => s.bodies.symbolOf(f).map(_ -> f) }.flatten

    /** The bodies of the prelude's data types, by the type and the member's name. */
    private lazy val members: Map[(String, String), List[Trees.FnLike]] =
      TyperPhase.preludeSatisfactions
        .flatMap(d => d.mappings.collect { case f: Trees.FnLike if f.body.isDefined => (d.typeName, f.name) -> f })
        .groupMap(_._1)(_._2)

    /** The function whose body call `t` runs, and what it passes. */
    def of(t: Tree, scope: Scope): Option[(Trees.FnLike, List[Tree])] =
      s.contextOf(t).flatMap(at => Ranges.run(s, t)(using at.copy(local = scope))).flatMap((id, args) =>
        named.get(id).orElse(places.function(id)).map(_ -> args.map(_._2))
      ).orElse(t match
        case m: Trees.MethodCall =>
          for
            data <- s.typeOf(m.receiver).flatMap(Ranges.dataType(s, _))
            _ <- s.memberOf(m).filter(_._1.nonEmpty)
            case List(fn) <- members.get(s.symbols.preludeName(data) -> m.method)
          yield fn -> (m.receiver :: m.args.toList.flatten)
        case _ => None)
