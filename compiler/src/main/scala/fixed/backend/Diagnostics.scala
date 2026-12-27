package fixed.backend

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.backend.Atom.Var
import fixed.core.*
import fixed.util.Span

/** The diagnostic channel's runtime routines (spec/diagnostics.md Rules DG3.1–DG3.3): calls
  * through them read their value arguments and write only to the sink, so they count as absent
  * from `fip` contracts and do not consume or escape their arguments.
  */
object DiagnosticRuntime:
  def isRuntime(f: String): Boolean =
    f.startsWith("fx_diag_") || f == "fx_panic_begin" || f == "fx_panic_end"
  def isPrinter(f: String): Boolean = Steps.origin(f).startsWith("diag.print[")

/** `inspect`, `trace`, interpolated `unreachable`, and the generated diagnostic printers
  * (`spec/diagnostics.md` Rules DG3.1–DG3.6). A printer is Core code generated for a type; it
  * reads the value's representation and writes directly to the runtime's diagnostic sink, never
  * through `Show`. A value of an unbounded type parameter is printed through its value witness:
  * an immediate's witness prints the raw slot; a concrete cell type's witness points to the
  * printer generated for it. (The link-time type table of Rule CM8.8 is not built; this carries
  * the same information through the value witness.)
  */
private[backend] trait Diagnostics:
  this: Lower =>

  /** Per witness symbol emitted for a concrete printable type, the printer function it points at. */
  private val typeWitnessPrinters = mutable.LinkedHashMap.empty[String, (String, CType)]
  private val typeWitnessNames = mutable.LinkedHashMap.empty[Type, String]
  private val printerNames = mutable.LinkedHashMap.empty[Type, String]
  private val pathPrinters = mutable.LinkedHashMap.empty[(Type, List[FieldStep]), String]

  /** Forgets the printers recorded from here on, whose functions an abandoned [[Lower.attempt]] discards. */
  protected def printersMark(): () => Unit =
    def mark[K](m: mutable.Map[K, ?]): () => Unit =
      val held = m.keySet.toSet
      () => m.filterInPlace((k, _) => held(k))
    val undo = List(mark(typeWitnessPrinters), mark(typeWitnessNames), mark(printerNames), mark(pathPrinters))
    () => undo.foreach(_())

  /** Whether the unit uses a diagnostic sink at all. Units without one keep the existing witness symbols. */
  protected lazy val diagnosticsUsed: Boolean =
    lazy val sinkCall: Tree => Boolean = {
      case Trees.Ident(name, _) => preludeSink(name).isDefined
      case _                    => false
    }
    unit.items.exists(t =>
      Trees.subtrees(t).exists {
        case a: Trees.Apply if sinkCall(a.fn) => true
        case p: Trees.Pipe                    => sinkCall(p.rhs)
        case u: Trees.Unreachable             =>
          u.message.exists(lit =>
            unit.typing.flatMap(_.types.messageOf(lit)).exists(_.exists {
              case _: MessageValue => true
              case _               => false
            })
          )
        case _ => false
      }
    )

  /** The prelude sink a name denotes here: `inspect` or `trace`, unless a program declaration shadows it. */
  private[backend] def preludeSink(name: String): Option[String] =
    if name != "inspect" && name != "trace" then None
    else
      symbols.prelude.get(name).filter { id =>
        symbols(id).owner == SymbolId.Prelude && symbols(id).kind == SymKind.Fn &&
        symbols.scope.get(name).contains(id)
      }.map(_ => name)

  /** Roots to include in the produced program: every generated printer is referenced by a core
    * call or through a witness's diagnostic field, not necessarily by a `Rhs.Call`. */
  private[backend] def diagnosticRoots: List[String] = (printerNames.values ++ pathPrinters.values).toList.distinct

  private[backend] def diagnosticWitnesses: Map[String, (String, CType)] = typeWitnessPrinters.toMap

  /** A type-specific value witness for a concrete printable cell type, used only in units that
    * print (or interpolate) values through generic code. `None` keeps the standard witness.
    */
  protected def diagnosticWitness(t: Type): Option[Atom] =
    if !diagnosticsUsed || isTypeParam(t) || typeParamsIn(t).nonEmpty || !printable(t) then None
    else
      val c = ctype(t, Span.NoSpan)
      if !c.counted then None
      else Some(Atom.StaticWitness(typeWitnessName(t, c)))

  private def typeWitnessName(t: Type, c: CType): String =
    typeWitnessNames.getOrElseUpdate(
      t, {
        val size = if flat then sizeName(t).stripPrefix("ref") else ""
        val name = s"diag${typeWitnessNames.size + 1}$size"
        typeWitnessPrinters(name) = (printerFor(t), FlatValues.result(c))
        name
      }
    )

  /** Whether a diagnostic printer is generated for `t`. */
  private def printable(t: Type): Boolean =
    val arrow = t match
      case _: (Type.ArrowType | Type.Generic) => true
      case _                                  => false
    Scalars.scalar(t).isDefined || t == Type.UnitType || isStringType(t) || dataOf(t).isDefined ||
    arrow || productFields(t).isDefined || isByteBuffer(t)

  private def printerName(t: Type): String = s"diag.print[${symbols.render(t)}]"

  /** The Core printer for `t`, generated once. Its hidden parameters are the witnesses of the
    * type parameters `t` mentions; its value parameter is `i64` slot form (the ABI a witness's
    * diagnostic pointer needs for a concrete type). */
  private def printerFor(t: Type): String =
    printerNames.get(t) match
      case Some(name) => name
      case None       =>
        val name = printerName(t)
        printerNames(t) = name
        val hiddenParams = typeParamsIn(t).distinct.map(witnessVar)
        val value = typed(fresh("v", ctype(t, Span.NoSpan)), t, Span.NoSpan)
        val body = printRoot(t, value, Expr.Ret(Atom.UnitC))
        instance(name)(Fn(name, hiddenParams ++ List(value), CType.Unit, body))
        name

  /** Print a primitive, string, bytes or unit value; `None` for a data, product, function or
    * unsupported value. */
  private def printSimple(t: Type, a: Atom, rest: Expr): Option[Expr] =
    if t == Type.UnitType then Some(textThen("()", rest))
    else if isStringType(t) then Some(call(true, "fx_diag_string", List(a), rest))
    else if isByteBuffer(t) then Some(textThen("<Bytes>", rest))
    else Scalars.scalar(t).map(ct => printScalar(t, ct, a, rest))

  /** Print a concrete value of `t`, continuing with `rest`. Data and product values go through
    * the generated printer for `t`, so a recursive type calls itself rather than expanding. */
  private def printRoot(t: Type, x: Var, rest: Expr): Expr =
    printSimple(t, x, rest).getOrElse {
      t match
        case _: (Type.ArrowType | Type.Generic) => call(true, "fx_diag_closure", List(x), rest)
        case _                                  =>
          dataOf(t) match
            case Some((data, args)) => printData(data, args, x, rest)
            case None               =>
              productFields(t) match
                case Some((ctor, fields)) => printProduct(ctor, fields, x, rest)
                case None                 => textThen("<value>", rest)
    }

  /** Call the generated printer for `t` on `a`, passing its type parameters' witnesses. */
  private def printViaPrinter(t: Type, a: Atom, rest: Expr): Expr =
    val p = printerFor(t)
    val hidden = typeParamsIn(t).distinct.map(witnessAtom)
    call(false, p, hidden ++ List(a), rest)

  /** Print `a` of type `t`, then continue with `rest`. */
  private[backend] def printAtom(t: Type, a: Atom, rest: Expr): Expr =
    if isTypeParam(t) then
      withSlot(a)(slot => call(true, "fx_diag_witness", List(slot, witnessAtom(t)), rest))
    else
      printSimple(t, a, rest).getOrElse {
        t match
          case _: (Type.ArrowType | Type.Generic) =>
            withBoxed(a)(p => call(true, "fx_diag_closure", List(p), rest))
          case _ =>
            if dataOf(t).isDefined then printViaPrinter(t, a, rest)
            else
              productFields(t) match
                case Some(_) => printViaPrinter(t, a, rest)
                case None    => textThen("<value>", rest)
      }

  /** Bind `a` into a slot `i64` var when it is not already one, and hand it to `f`. */
  private def withSlot(a: Atom)(f: Atom => Expr): Expr =
    val already = a match
      case v: Var =>
        v.tpe match
          case _: CType.Slot => Some(v)
          case _             => None
      case _ => None
    already match
      case Some(v) => f(v)
      case None    =>
        val s = fresh("slot", CType.Slot("diag"))
        Expr.Let(s, Rhs.Move(a), f(s))

  /** Bind `a` into a boxed pointer var when needed, and hand it to `f`. */
  private def withBoxed(a: Atom)(f: Atom => Expr): Expr =
    a match
      case v: Var if v.tpe == CType.Boxed => f(v)
      case _                              =>
        val p = fresh("box", CType.Boxed)
        Expr.Let(p, Rhs.Move(a), f(p))

  private def printScalar(t: Type, ct: CType, a: Atom, rest: Expr): Expr =
    ct match
      case CType.Bool                                         => call(true, "fx_diag_bool", List(a), rest)
      case CType.Int(32, false) if t == Type.PrimType("char") =>
        call(true, "fx_diag_char", List(a), rest)
      case CType.Int(bits, signed) =>
        val flags = List(i32(bits), i32(if signed then 1 else 0))
        if bits == 64 then call(true, "fx_diag_int", a :: flags, rest)
        else widen(a, CType.Int(64, signed = signed))(w => call(true, "fx_diag_int", w :: flags, rest))
      case CType.Float(64) => call(true, "fx_diag_f64", List(a), rest)
      case CType.Float(_)  => widen(a, CType.Float(64))(w => call(true, "fx_diag_f64", List(w), rest))
      case _               => textThen("<value>", rest)

  private def widen(a: Atom, t: CType)(rest: Atom => Expr): Expr =
    val w = fresh("wide", t)
    Expr.Let(w, Rhs.Prim(PrimOp.Widen, List(a)), rest(w))

  private def printData(data: SymbolId, args: List[Type], v: Var, rest: Expr): Expr =
    val variants = symbols.variantsOf(data).toList
    val single = variants.sizeIs == 1
    val branches = perVariant(data, args, v, Span.NoSpan) { (tag, loaded) =>
      val variant = variants(tag)
      val fields = symbols.fieldsOf(variant.id).toList
      if loaded.isEmpty then textThen(variant.name, Expr.Ret(Atom.UnitC))
      else
        val fieldsText = loaded.zipWithIndex.foldRight(textThen(")", Expr.Ret(Atom.UnitC))) {
          case (((ft, fv), idx), acc) =>
            val sep = if idx == 0 then "" else ", "
            val label = if single then s"${fields(idx).name}: " else ""
            val prefix = sep + label
            val printed = printAtom(ft, fv, acc)
            if prefix.isEmpty then printed else textThen(prefix, printed)
        }
        textThen(variant.name, textThen("(", fieldsText))
    }
    val res = fresh("res", CType.Unit)
    Expr.Let(res, Rhs.Switch(v, branches), rest)

  private def printProduct(ctor: String, fields: List[(String, Type)], v: Var, rest: Expr): Expr =
    val types = fields.map((_, t) => ctype(t, Span.NoSpan))
    val slots = Layout.placed(types, flat)
    val parts = fields.zip(slots).map { case ((name, ft), slot) =>
      val fv = typed(fresh("f", ctype(ft, Span.NoSpan)), ft, Span.NoSpan)
      (name, ft, slot, fv)
    }
    val fieldsText = parts.zipWithIndex.foldRight(textThen(")", rest)) { case (((name, ft, slot, fv), idx), acc) =>
      val sep = if idx == 0 then "" else ", "
      val prefix = sep + s"$name: "
      Expr.Let(fv, Layout.read(v, slot), textThen(prefix, printAtom(ft, fv, acc)))
    }
    textThen(ctor, textThen("(", fieldsText))

  private def i32(n: Int): Atom = Atom.IntC(BigInt(n), CType.Int(32, signed = true))

  private def textThen(text: String, rest: Expr): Expr =
    call(true, "fx_diag_text", List(Atom.StrC(text)), rest)

  private def call(runtime: Boolean, name: String, args: List[Atom], rest: Expr): Expr =
    letUnit(Rhs.Call(name, args, runtime), rest)

  private def letUnit(rhs: Rhs, rest: Expr): Expr =
    val u = fresh("u", CType.Unit)
    Expr.Let(u, rhs, rest)

  /** Lower `inspect(arg)`: print the value, then return it unchanged. */
  private[backend] def inspectCall(arg: Tree, sc: Scope)(k: K): Expr =
    expr(arg, sc) { a =>
      val t = typeOf(arg, sc)
      printAtom(t, a, textThen("\n", k(a)))
    }

  private def planOf(lit: Trees.StringLit): List[MessagePart] =
    unit.typing.flatMap(_.types.messageOf(lit)).getOrElse(List(MessageText(lit.value)))

  /** Lower `trace(lit)`: write the literal, with interpolated paths, and its newline. */
  private[backend] def traceCall(arg: Tree, sc: Scope)(k: K): Expr =
    val parts = arg match
      case lit: Trees.StringLit => planOf(lit)
      case _                    => Nil
    emitParts(parts, sc, textThen("\n", k(Atom.UnitC)))

  /** Lower an interpolated `unreachable("...")` message. */
  private[backend] def interpolatedPanic(u: Trees.Unreachable, lit: Trees.StringLit, sc: Scope)(k: K): Expr =
    val plan = planOf(lit)
    val hasValues = plan.exists {
      case _: MessageValue => true
      case _               => false
    }
    if !hasValues then
      val text = plan.collect { case MessageText(t) => t }.mkString
      panic(text, u, sc)(k)
    else if pathExcluded(u) then panic(s"unreachable at ${position(u.span)}", u, sc)(k)
    else
      val x = typed(fresh("panic", CType.Unit), typeOf(u, sc), u.span)
      val end = Expr.Let(x, Rhs.Call("fx_panic_end", Nil, runtime = true), k(x))
      letUnit(Rhs.Call("fx_panic_begin", Nil, runtime = true), emitParts(plan, sc, end))

  private def emitParts(parts: List[MessagePart], sc: Scope, rest: => Expr): Expr =
    parts.foldRight(rest) { (part, acc) =>
      part match
        case MessageText(t)  => textThen(t, acc)
        case v: MessageValue => pathPrint(v, sc, acc)
    }

  private def pathPrint(v: MessageValue, sc: Scope, rest: Expr): Expr =
    sc.env.get(v.name) match
      case None       => textThen(s"<${v.name}>", rest)
      case Some(base) =>
        val baseType = typeAt(zonked(v.baseType), sc)
        val steps = v.steps.map { f =>
          FieldStep(f.index, typeAt(zonked(f.container), sc), typeAt(zonked(f.fieldType), sc))
        }
        if steps.isEmpty then printAtom(baseType, base, rest)
        else
          val p = pathPrinterFor(baseType, steps)
          val hidden = pathWitnessTypes(baseType, steps).map(witnessAtom)
          call(false, p, hidden ++ List(base), rest)

  private def pathWitnessTypes(baseType: Type, steps: List[FieldStep]): List[Type] =
    (baseType :: steps.flatMap(f => List(f.container, f.fieldType))).flatMap(typeParamsIn).distinct

  private def pathPrinterFor(baseType: Type, steps: List[FieldStep]): String =
    pathPrinters.getOrElseUpdate(
      (baseType, steps), {
        val name = s"diag.print[path.${pathPrinters.size + 1}]"
        val hidden = pathWitnessTypes(baseType, steps).map(witnessVar)
        val value = typed(fresh("v", ctype(baseType, Span.NoSpan)), baseType, Span.NoSpan)
        val body = pathTail(value, baseType, steps, Expr.Ret(Atom.UnitC))
        instance(name)(Fn(name, hidden ++ List(value), CType.Unit, body))
        name
      }
    )

  private def pathTail(atom: Atom, current: Type, steps: List[FieldStep], rest: Expr): Expr =
    steps match
      case Nil       => printAtom(current, atom, rest)
      case f :: tail =>
        val slot = fieldSlot(f.container, f.index, Span.NoSpan)
        val x = typed(fresh("f", ctype(f.fieldType, Span.NoSpan)), f.fieldType, Span.NoSpan)
        Expr.Let(x, Layout.read(atom, slot), pathTail(x, f.fieldType, tail, rest))

  private def fieldSlot(container: Type, index: Int, span: Span): Layout.Place =
    dataOf(container) match
      case Some((data, args)) =>
        val variant = symbols.variantsOf(data).next()
        val ts = fieldTypes(data, args, variant.id).map(ctype(_, span))
        Layout.fieldsOf(ctype(container, span), ts, 0, flat).lift(index).getOrElse((0, Past.none))
      case None => (index, Past.none)
