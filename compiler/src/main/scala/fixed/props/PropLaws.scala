package fixed.props

import fixed.ast.{PropDecls, Trees}
import fixed.core.{Type, TypeF, render}
import fixed.prover.Laws.{calls, over, renamed}
import fixed.prover.{IntSort, Law, Laws, Obligation, VarType}
import fixed.typer.{Members, Program, PropTyper, TyperPhase}

/** The props of a typed program as laws ([[Law]]). */
object PropLaws:
  /** The props at the top level of `unit` that are laws, in their order: over integers alone, by a type or by bounds of
    * the prelude, and of `+`, `-`, `*`, `/`, `%` and comparisons. A capability of the program may have props that the integers
    * break, so a prop over one says nothing of them.
    */
  def declared(unit: Program): List[(Trees.PropDecl, Law)] =
    val prelude = unit.symbols.prelude.values.toSet
    def known(t: Type): Boolean = !t.any {
      case TypeF.TypeRefF(id, _)                   => !Members.boundsOf(unit.symbols, id).forall(known)
      case TypeF.CapRefF(id, _, _) if !prelude(id) => true
    }
    PropDecls.declaredIn(unit.items).flatMap { p =>
      val binders = Trees.subtrees(p.body).collect { case f: Trees.ForallExpr => f.binders }.flatten
      val typed = binders.flatMap(unit.typeOf).forall(known)
      val lowered = PropBody.lowered(unit, p.body, Ambient(None, None)).toOption.filter(_ => typed)
      lowered.flatMap(b => Laws.of(p.name, b.vars, b.value)).map(p -> _)
    }

  /** The props of the capability `d`, typed in `unit`, as laws at its `Self`, or at the type `at`. */
  def ofCap(unit: Program, d: Trees.CapDecl, at: Option[Type] = None): List[Law] =
    val self = unit.symbols.prelude.get(d.name).map(PropTyper.capSelf(unit.symbols, _))
    PropDecls.declaredIn(d.body).flatMap(p =>
      PropBody.lowered(unit, p.body, Ambient(self, at)).toOption
        .map(b => Law(p.name, b.vars.collect { case (n, t: IntSort) => n -> t }, b.value))
    )

  /** The prop `p` of a capability, typed in `unit` with `self` as its `Self`, as a law of the members it calls, each
    * named `Self.Cap.member`.
    */
  def ofMembers(unit: Program, p: Trees.PropDecl, self: Type): Option[Law] =
    PropBody.lowered(unit, p.body, Ambient(Some(self), None)).toOption.map { b =>
      val own = unit.symbols.render(self) + "."
      val body = renamed(b.value, f => if f.startsWith(own) then s"Self.${f.drop(own.length)}" else f)
      over(p.name, b.vars, body)
    }.filter(l => l.others.nonEmpty && calls(l.body).nonEmpty)

  /** The laws that the prelude's `Integral` states of its members (`spec/stdlib.md` Rule S4.9.k), at each integer type
    * whose members `ob` calls.
    */
  def ofIntegers(ob: Obligation): List[Law] =
    val called = (ob.goal :: ob.hypotheses).flatMap(calls).map(_.fn.takeWhile(_ != '.')).distinct
    called.flatMap(memberLaws.getOrElse(_, Nil))

  /** The laws of `Integral` that speak of a member, by the name of each integer type, whose `==` is identity. */
  private lazy val memberLaws: Map[String, List[Law]] =
    val unit = TyperPhase.preludeProps
    VarType.values.toList.map(_.spelling).map { name =>
      val laws = unit.items.collect { case d: Trees.CapDecl if d.name == "Integral" => d }
        .flatMap(ofCap(unit, _, Some(Type.PrimType(name))))
      name -> laws.filter(l => calls(l.body).nonEmpty).map(l => l.copy(name = s"Integral.${l.name}[$name]"))
    }.toMap
