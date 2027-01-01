package fixed.backend

import fixed.backend.Atom.Var
import fixed.core.Type

/** Core of a package as part of a program: each variable's name ends in `mark`, each function is `named`, a call of
  * another package's function is one of what `linked` says, if it does, and the name of each table, which has an object
  * of its own by it, ends in `tables`.
  */
final private[backend] class Renaming(
    mark: String,
    named: String => String,
    linked: String => Option[String],
    tables: String = ""
):

  private def tpe(t: CType): CType = t match
    case CType.Slot(w)   => CType.Slot(w + mark)
    case CType.Words(ts) => CType.Words(ts.map(tpe))
    case f: CType.Flat   => f.copy(variants = f.variants.map(_.map(tpe)), laid = f.laid.map(tpe))
    case other           => other

  private def variable(x: Var): Var = Var(x.name + mark, tpe(x.ctype))

  private def table(t: Atom.StaticTable): Atom.StaticTable =
    def entry(f: String) = if f.isEmpty then f else named(f)
    Atom.StaticTable(t.key + tables, t.entries.map((s, x) => (entry(s), entry(x))))

  private def atom(a: Atom): Atom = a match
    case x: Var                => variable(x)
    case Atom.IntC(v, t)       => Atom.IntC(v, tpe(t))
    case Atom.FloatC(v, t)     => Atom.FloatC(v, tpe(t))
    case t: Atom.StaticTable   => table(t)
    case Atom.DynTable(l, cs)  => Atom.DynTable(table(l), cs.map(atom))
    case w: Atom.StaticWitness => Atom.StaticWitness(w.name)(w.of, w.source.map(source))
    case other                 => other

  /** The type of a witness, whose type parameters are another package's only where the tables are. */
  private def source(t: Type): Type = t match
    case Type.PrimType(k) => Type.PrimType(Shape.marked(k, tables))
    case _                => t

  private def expr(e: Expr): Expr =
    e match
      case Expr.Let(x, r, b) =>
        val to = r.mapAtoms(atom).mapBranches(expr) match
          case Rhs.Call(f, as, false) => Rhs.Call(named(f), as, runtime = false)
          case Rhs.Call(f, as, true)  => linked(f).fold(Rhs.Call(f, as, runtime = true))(Rhs.Call(_, as, false))
          case Rhs.Catch(f, as)       => Rhs.Catch(named(f), as)
          case Rhs.Closure(f, cs, x)  => Rhs.Closure(named(f), cs, if x.isEmpty then x else named(x))
          case other                  => other
        Expr.Let(variable(x), to, expr(b))
      case Expr.Ret(a)     => Expr.Ret(atom(a))
      case Expr.Dup(x, b)  => Expr.Dup(variable(x), expr(b))
      case Expr.Drop(x, b) => Expr.Drop(variable(x), expr(b))

  def apply(f: Fn): Fn =
    val body = Needs.renamed(expr(f.body), x => Some(x + mark))
    Fn(named(f.name), f.params.map(variable), tpe(f.ret), body)
