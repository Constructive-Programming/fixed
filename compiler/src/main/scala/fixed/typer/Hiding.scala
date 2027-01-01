package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.SymKind
import fixed.diagnostics.*

/** `W060` (`spec/type_system.md` Rule 4.3.a): a top-level declaration of the program that takes a name the prelude
  * declares hides the prelude's in the package, and is always warned of. A name of a module is no name of the prelude's.
  */
object Hiding:

  /** `s` with a `W060` for each declaration of `items` whose name the prelude declares. */
  def check(s: TyperState, items: List[Tree]): TyperState =
    val ofModules = s.symbols.modules.values.flatMap(_.values).toSet
    val warnings = items.flatMap(declared).flatMap { (name, d) =>
      s.symbols.prelude.get(name).filterNot(ofModules).map { p =>
        val message = s"`$name` hides the prelude's ${kind(s.symbols(p).kind)} `std.prelude.$name` in this package"
        Diagnostic(Severity.Warning, DiagCode.W060, d.span, message)
      }
    }
    if warnings.isEmpty then s else s.copy(diags = s.diags ++ warnings)

  /** A top-level declaration's name. */
  private[typer] def declared(t: Tree): Option[(String, Tree)] = t match
    case d: Trees.DataDecl   => Some(d.name -> d)
    case d: Trees.CapDecl    => Some(d.name -> d)
    case d: Trees.EffectDecl => Some(d.name -> d)
    case d: Trees.TypeAlias  => Some(d.name -> d)
    case f: Trees.FnDecl     => Some(f.sig.name -> f)
    case _                   => None

  private def kind(k: SymKind): String = k match
    case SymKind.Data      => "data type"
    case SymKind.Cap       => "capability"
    case SymKind.Effect    => "effect"
    case SymKind.TypeAlias => "type alias"
    case _                 => "function"
