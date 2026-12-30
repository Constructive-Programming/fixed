package fixed.backend

import java.util.concurrent.atomic.AtomicReference

import scala.util.boundary
import scala.util.boundary.{Label, break}

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.backend.Expr.{Let, Ret}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Evaluation of the program's constants, the top-level `let`s (`spec/compilation_model.md` Rule CM5.9). A constant is
  * a function without parameters and without effects, so its code can run here, over Core before versions: its result
  * then takes the place of its body and of each call of it. One that needs what [[Evaluation]] does not have stays a
  * function, evaluated at each use, with the same results.
  *
  * ponytail: a tree walk with no string operation, and as many steps as the program allows; give it the runtime's
  * functions that a program's tables need when one does.
  */
object Constants:

  /** The `let`s that the evaluation of one constant runs at most, if the program says nothing: some tenths of a second. */
  val defaultSteps: Int = 5_000_000

  /** The cells of one constant at most, a shared one counted at each place that holds it. `clang` recurses along
    * a chain of globals and overflows an 8 MiB stack after some 35,000.
    */
  private val size = 10_000

  /** The bytes of an array of a constant at most. */
  private val storage = 1 << 20

  /** The calls and branches of one constant that wait for one in them at most: the stack of [[fixed.util.Deep]] has room
    * for more, so that the same program is refused on every machine.
    */
  private val depth = 100_000

  /** `fns` with each function among `constants` that can be evaluated replaced by its value, and why each other cannot. */
  def apply(fns: List[Fn], constants: Set[String], limit: Int): (List[Fn], Map[String, String]) =
    val (refused, known) =
      results(fns, constants, limit).partitionMap((f, v) => v.fold(e => Left(f -> e), w => Right(f -> w)))
    val values = known.toMap
    if values.isEmpty then (fns, refused.toMap)
    else
      val replaced = fns.map { f =>
        values.get(f.name) match
          case Some(words) => f.copy(body = body(f, words))
          case None        =>
            f.copy(body = Core.mapLets(f.body) {
              case (_, call @ Rhs.Call(g, Nil, false)) =>
                values.get(g) match
                  case Some(List(rhs)) => rhs
                  case _               => call
              case (_, rhs) => rhs
            })
      }
      (replaced, refused.toMap)

  /** The words of the value of each function among `constants`, or why it has none within `limit` steps. */
  private def results(fns: List[Fn], constants: Set[String], limit: Int): List[(String, Either[String, List[Rhs]])] =
    val byName = fns.map(f => f.name -> f).toMap
    fns.filter(f => constants(f.name)).map(f =>
      f.name -> boundary[Either[String, List[Rhs]]](Right(Evaluation(byName, limit).constant(f)))
    )

  /** The words of the value of each of the constants `names` of the typed `unit`, or why it has none. */
  def evaluated(unit: CompilationUnit, names: Set[String]): Map[String, Either[String, List[Rhs]]] =
    val found =
      for
        s <- Specialise(unit, Versions.budget, roots = names.toList.sorted, flat = true)
        fns <- FlatValues(s.fns, s.lower)
      yield (results(fns, names, unit.constantSteps).toMap, s.lower.unlowered)
    names.map(n =>
      n -> found.fold(
        ds => Left(ds.head.message),
        (values, unlowered) => values.getOrElse(n, Left(unlowered.getOrElse(n, "it has no code")))
      )
    ).toMap

  /** The code of constant `f`, whose value has these `words`. */
  private def body(f: Fn, words: List[Rhs]): Expr =
    val x: Atom.Var = Atom.Var(s"${f.name}.value", f.ret)
    words match
      case List(rhs) => Let(x, rhs, Ret(x))
      case _         =>
        val parts = f.ret.words.zipWithIndex.map((t, i) => Atom.Var(s"${x.name}.$i", t): Atom.Var)
        val all = Let(x, Rhs.Call(FlatValues.join, parts, runtime = true), Ret(x))
        parts.zip(words).foldRight(all: Expr)((p, b) => Let(p._1, p._2, b))

  /** The constants `unit` declares, each with its position. */
  def declared(unit: CompilationUnit): Map[String, Span] =
    unit.items.collect { case f: Trees.FnDecl if f.isConstant => f.name -> f.span }.toMap

  /** `W115` at each constant that the code of `a` evaluates at each use. */
  def warnings(unit: CompilationUnit, a: Analysed): List[Diagnostic] =
    declared(unit).toList.sortBy(_._2.start).flatMap { (name, at) =>
      a.unevaluated.get(name).map(why =>
        Diagnostic(Severity.Warning, DiagCode.W115, at, s"`$name` is evaluated at each use, not once: $why")
      )
    }

  /** A value of the program run here. An integer is its value, not its bits; `bool` is 0 or 1, `()` 0. */
  private enum Value:
    case Whole(value: BigInt)
    case Real(value: Double, single: Boolean)
    case Packed(bits: BigInt)
    case Text(value: String)

    /** A cell, a closure of code `code` or a table's captures; its fields are written once, some after it is built. */
    case Cell(tag: Int, fields: Array[Value], code: String = "")
    case Hole(cell: Cell, slot: Int)

    /** An array whose elements are `words` words of `width` bytes each, by the bits of all its words; a write gives it
      * others.
      */
    case Packing(words: Int, width: Int, elements: AtomicReference[Vector[BigInt]])
    case Words(all: List[Value])
    case Table(entries: List[(String, String)], captures: List[Value])
    case Witness

    /** A small variant's number in the place of a reference ([[Variants.mark]]). */
    case Mark(number: Int)

  /** The run of one constant's code. */
  final private class Evaluation(byName: Map[String, Fn], limit: Int)(using Label[Either[String, List[Rhs]]]):
    import Value.*

    private type Env = Map[String, Value]
    private val steps = Iterator.from(1)
    private val cells = Iterator.from(1)

    private def refuse(why: String): Nothing = break(Left(why))

    /** The words of the value of constant `f`, each as what a variable is bound to. */
    def constant(f: Fn): List[Rhs] =
      run(f.body, Map.empty, 0) match
        case Words(all) => all.zip(f.ret.words).map(constant(_, _))
        case v          => List(constant(v, f.ret))

    private def constant(v: Value, of: CType): Rhs =
      (v, of) match
        case (Whole(v), CType.Bool)        => Rhs.Move(Atom.BoolC(v == 1))
        case (_: Whole, CType.Unit)        => Rhs.Move(Atom.UnitC)
        case (Whole(v), t)                 => Rhs.Move(Atom.IntC(v, t))
        case (Packed(bits), t)             => Rhs.Move(Atom.IntC(BigInt(bits.toLong), t))
        case (Text(s), _)                  => Rhs.Move(Atom.StrC(s))
        case (Cell(tag, Array(), ""), _)   => Rhs.Con(tag, Nil)
        case (Cell(_, Array(), code), _)   => Rhs.Closure(code, Nil)
        case (Real(d, _), t) if decimal(d) => Rhs.Move(Atom.FloatC(BigDecimal(d), t))
        case (Real(d, _), _)               => refuse(s"its value is $d")
        case (c: Cell, _)                  =>
          stored(c) match
            case cell: Static.Cell => Rhs.Static(cell)
            case _                 => refuse("it is no cell")
        case (a: Packing, _)                              => Rhs.Static(array(a))
        case (Mark(n), _)                                 => Rhs.Call(Variants.mark, List(byte(n)), runtime = true)
        case (_: Hole | _: Table | _: Words | Witness, _) => refuse("its value is no value of the program")

    /** Whether a [[Atom.FloatC]] can hold `d`. */
    private def decimal(d: Double): Boolean =
      !d.isNaN && !d.isInfinite && java.lang.Double.doubleToRawLongBits(d) != Long.MinValue

    private def array(a: Packing): Static.Packed =
      val all = a.elements.get
      if all.size.toLong * a.width > storage then refuse(s"it has an array of more than $storage bytes")
      Static.Packed(a.width, all.map(_.toLong), all.size / a.words)

    private def stored(v: Value): Static =
      v match
        case Cell(tag, fields, "") =>
          if cells.next() > size then refuse(s"it has more than $size cells")
          Static.Cell(tag, fields.toList.map(stored))
        case _: Cell    => refuse("it holds a function")
        case Text(s)    => Static.Text(s)
        case Mark(n)    => Static.Mark(n)
        case a: Packing => array(a)
        case other      => Static.Bits(bits(other).toLong)

    /** The bits of `v` in a slot (Rule CM3.3), from 0 to 2^64 - 1. */
    private def bits(v: Value): BigInt =
      v match
        case Whole(n)       => n.mod(BigInt(1) << 64)
        case Packed(n)      => n
        case Real(d, true)  => BigInt(java.lang.Integer.toUnsignedLong(java.lang.Float.floatToRawIntBits(d.toFloat)))
        case Real(d, false) => BigInt(java.lang.Double.doubleToRawLongBits(d)).mod(BigInt(1) << 64)
        case _              => refuse("it reads a reference as a number")

    /** The value of `e`; what it does last, in a call or a branch too, takes no stack. */
    @annotation.tailrec
    private def run(e: Expr, env: Env, level: Int): Value =
      if steps.next() > limit then refuse(s"it takes more than $limit steps")
      if level > depth then refuse(s"its calls are nested more than $depth deep")
      e match
        case Ret(a)          => value(a, env)
        case Expr.Dup(_, b)  => run(b, env, level)
        case Expr.Drop(_, b) => run(b, env, level)
        case Let(x, rhs, b)  =>
          val last = b == Ret(x)
          rhs match
            case Rhs.Call(g, as, false) if last =>
              val f = known(g)
              run(f.body, bound(f, as.map(value(_, env))), level)
            case branch: (Rhs.If | Rhs.Switch) if last => run(taken(branch, env), env, level)
            case _ => run(b, env.updated(x.name, right(x, rhs, env, level + 1)), level)

    private def known(g: String): Fn = byName.getOrElse(g, refuse(s"it calls `$g`, whose code is not here"))

    private def bound(f: Fn, as: List[Value]): Env = f.params.map(_.name).zip(as).toMap

    private def call(g: String, as: List[Value], level: Int): Value =
      val f = known(g)
      run(f.body, bound(f, as), level)

    private def value(a: Atom, env: Env): Value =
      a match
        case Atom.Var(x, _)                  => env.getOrElse(x, refuse(s"internal: no value of `$x`"))
        case Atom.IntC(v, _: CType.Imm)      => Packed(v.mod(BigInt(1) << 64))
        case Atom.IntC(v, _)                 => Whole(v)
        case Atom.FloatC(v, CType.Float(32)) => Real(v.toFloat.toDouble, single = true)
        case Atom.FloatC(v, _)               => Real(v.toDouble, single = false)
        case Atom.BoolC(b)                   => truth(b)
        case Atom.UnitC                      => Whole(0)
        case Atom.StrC(s)                    => Text(s)
        case _: Atom.StaticWitness           => Witness
        case Atom.StaticTable(_, entries)    => Table(entries, Nil)
        case Atom.DynTable(layout, captures) => Table(layout.entries, captures.map(value(_, env)))

    private def truth(b: Boolean): Value = Whole(if b then 1 else 0)

    private def taken(branch: Rhs.If | Rhs.Switch, env: Env): Expr =
      branch match
        case Rhs.If(c, t, f)      => if value(c, env) == Whole(1) then t else f
        case Rhs.Switch(s, cases) => chosen(s, cases, env)

    private def chosen(s: Atom, cases: List[(Int, Expr)], env: Env): Expr =
      val tag = (value(s, env), s.tpe) match
        case (Cell(tag, _, _), _)                => tag
        case (Packed(bits), CType.Imm(_, true))  => (bits & 255).toInt
        case (_: Packed, CType.Imm(_, false))    => 0
        case (_: Packed, _) if cases.sizeIs == 1 => 0
        case (Packed(bits), _)                   => (bits & 255).toInt
        case _                                   => refuse("it branches on what has no variant")
      cases.find(_._1 == tag).orElse(cases.lastOption).fold(refuse("it has a `match` without a case"))(_._2)

    private def right(x: Atom.Var, rhs: Rhs, env: Env, level: Int): Value =
      rhs match
        case Rhs.Move(a)      => value(a, env)
        case Rhs.Prim(op, as) =>
          primitive(op, as.map(value(_, env)), as.headOption.map(_.tpe).getOrElse(x.ctype), x.ctype)
        case branch: (Rhs.If | Rhs.Switch) => run(taken(branch, env), env, level)
        case Rhs.Call(g, as, false)        => call(g, as.map(value(_, env)), level)
        case Rhs.Con(tag, fs)              =>
          x.ctype match
            case CType.Imm(_, tagged) => packed(tag, fs.map(a => (value(a, env), a.tpe)), tagged)
            case _                    => Cell(tag, fs.map(value(_, env)).toArray)
        case Accessors.Read(o, slot) if slot != Accessors.element => field(value(o, env), slot, o.tpe, x.ctype)
        case Rhs.Closure(code, cs, _)                             => Cell(0, cs.map(value(_, env)).toArray, code)
        case Rhs.CallClosure(c, as, _)                            =>
          value(c, env) match
            case self @ Cell(_, _, code) if code.nonEmpty => call(code, self :: as.map(value(_, env)), level)
            case _                                        => refuse("it calls what is no function")
        case Rhs.CallTable(t, entry, as, _) =>
          value(t, env) match
            case self @ Table(entries, _) => call(entries(entry)._1, self :: as.map(value(_, env)), level)
            case _                        => refuse("it calls through what is no table")
        case Rhs.Call("fx_hole", _, true) => Whole(0)
        case Rhs.Hole(c, slot, _)         =>
          value(c, env) match
            case cell: Cell => Hole(cell, slot)
            case _          => refuse("it fills what is no cell")
        case Rhs.Fill(h, v) =>
          value(h, env) match
            case Hole(cell, slot) =>
              cell.fields(slot) = value(v, env)
              Whole(0)
            case _ => refuse("it fills what is no field")
        case FlatValues.Joined(ws)  => Words(ws.map(value(_, env)))
        case FlatValues.Word(of, i) =>
          value(of, env) match
            case Words(all) => all(i)
            case _          => refuse("it reads a word of what has none")
        case Rhs.Call(Variants.mark, List(n), true)         => Mark(bits(value(n, env)).toInt)
        case Rhs.Call(Variants.markNumber, List(w), true)   => Whole(marked(w, env).getOrElse(0))
        case Rhs.Call(Variants.isMark, List(w, from), true) =>
          truth(marked(w, env).exists(_ >= bits(value(from, env)).toInt))
        case Rhs.Call("fx_abort_arith", _, true) => refuse("it reads or writes outside an array")
        case Rhs.Call(f, as, true)               =>
          onArray(f, if f.startsWith("fx_array_") then as.map(value(_, env)) else Nil, x.ctype).getOrElse {
            val by = RuntimeCalls.table.get(f).map(_.by).filter(_.nonEmpty)
            refuse(s"it calls ${by.getOrElse(s"the runtime's `$f`")}")
          }
        case _: Rhs.Needs                                => Whole(0)
        case _: Rhs.Catch                                => refuse("it handles an effect")
        case _: Rhs.Panic                                => refuse("it ends in a panic")
        case _: Rhs.Reuse | _: Rhs.Static | _: Rhs.Field => refuse("internal: it is evaluated after versions")

    private def marked(w: Atom, env: Env): Option[Int] =
      value(w, env) match
        case Mark(n) => Some(n)
        case _       => None

    private def byte(n: Int): Atom = Atom.IntC(n, CType.Int(8, signed = false))

    private def packed(tag: Int, fields: List[(Value, CType)], tagged: Boolean): Value =
      val at = Layout.offsets(fields.map(_._2), tagged)
      Packed(fields.zip(at).foldLeft(BigInt(if tagged then tag else 0)) { case (acc, ((v, t), at)) =>
        acc | (bits(v).mod(BigInt(1) << (8 * Layout.width(t).getOrElse(0))) << at)
      })

    /** Field `slot` of `o`, of type `of`, read as a value of type `t`. */
    private def field(o: Value, slot: Int, of: CType, t: CType): Value =
      (o, of) match
        case (Cell(_, fields, _), _)       => fields(slot)
        case (Table(entries, captures), _) => captures(slot - Layout.captured(entries.size, 0))
        case (Packed(bits), _: CType.Imm)  => unpacked(low(bits >> slot, Layout.width(t).getOrElse(8)), t)
        case _                             => refuse("it reads a field of what has none")

    /** The low `bytes` bytes of `bits`. */
    private def low(bits: BigInt, bytes: Int): BigInt = bits.mod(BigInt(1) << (8 * bytes))

    /** The value of type `t` whose bits are `raw`. */
    private def unpacked(raw: BigInt, t: CType): Value =
      t match
        case CType.Float(32) => Real(java.lang.Float.intBitsToFloat(raw.toInt).toDouble, single = true)
        case CType.Float(_)  => Real(java.lang.Double.longBitsToDouble(raw.toLong), single = false)
        case _: CType.Imm    => Packed(raw)
        case t: CType.Int    => Whole(wrapped(raw, t))
        case CType.Bool      => Whole(raw)
        case CType.Unit      => Whole(0)
        case _               => refuse("it reads a field whose type is not known")

    /** The place `i` in `a`; the code tests it, or the typer still has to refuse the program. */
    private def place(a: Packing, i: BigInt): Int =
      if i < 0 || i >= a.elements.get.size then refuse("it reads or writes outside an array")
      i.toInt

    /** What the runtime's function or the access `f` on an array gives with `as`, a value of type `t`; none for another
      * function. A write goes to an array of its own ([[Arrays.Own]]), which has the elements of the one it came from.
      */
    private def onArray(f: String, as: List[Value], t: CType): Option[Value] =
      (f.stripPrefix("fx_array_"), as) match
        case _ if Arrays.inSlot(f)                 => None
        case ("new", List(Whole(n), Whole(width))) =>
          if n > limit then refuse(s"it takes more than $limit steps")
          val words = (width.toInt / 8).max(1)
          Some(Packing(words, width.toInt.min(8), AtomicReference(Vector.fill(n.toInt * words)(BigInt(0)))))
        case ("len", List(a: Packing))         => Some(Whole(a.elements.get.size / a.words))
        case ("own", (a: Packing) :: _)        => Some(a.copy(elements = AtomicReference(a.elements.get)))
        case (get, List(a: Packing, Whole(i))) =>
          val all = a.elements.get
          if get.endsWith("le") then
            val bytes = (0 until Layout.width(t).getOrElse(0)).map(b =>
              low(all(place(a, (i + b) / a.width)) >> (8 * ((i + b) % a.width).toInt), 1)
            )
            Some(unpacked(bytes.foldRight(BigInt(0))((b, acc) => (acc << 8) | b), t))
          else Some(unpacked(all(place(a, i)), t))
        case (_, List(a: Packing, Whole(i), v)) =>
          a.elements.set(a.elements.get.updated(place(a, i), low(bits(v), a.width)))
          Some(Whole(0))
        case _ => None

    private def wrapped(v: BigInt, t: CType.Int): BigInt =
      val m = v.mod(BigInt(1) << t.bits)
      if t.signed && m.testBit(t.bits - 1) then m - (BigInt(1) << t.bits) else m

    /** `op` on `as` (first operand of type `in`), producing type `t`: what the code generated for it gives.
      * A check that fails is refused: the constant would end the program at each use.
      */
    private def primitive(op: PrimOp, as: List[Value], in: CType, t: CType): Value =
      op match
        case PrimOp.Exact(inner)            => primitive(inner, as, in, t)
        case PrimOp.Checked(inner, _, _, _) =>
          fitted(exact(inner, as, in, t), t)((_, _) => refuse("its arithmetic overflows"))
        case PrimOp.Saturating(inner, _) =>
          fitted(exact(inner, as, in, t), t) { (v, t) =>
            val least = if t.signed then -(BigInt(1) << (t.bits - 1)) else BigInt(0)
            v.max(least).min(least + (BigInt(1) << t.bits) - 1)
          }
        case _ => fitted(exact(op, as, in, t), t)(wrapped)

    /** `v`, or what `outside` makes of it if it is an integer that the type `t` does not have. */
    private def fitted(v: Value, t: CType)(outside: (BigInt, CType.Int) => BigInt): Value =
      (v, t) match
        case (Whole(n), t: CType.Int) if wrapped(n, t) != n => Whole(outside(n, t))
        case _                                              => v

    private def unsignedBits(a: BigInt, bits: Int): BigInt = a.mod(BigInt(1) << bits)

    private def evalBitUnary(op: PrimOp, a: BigInt, bits: Int): BigInt =
      val ua = unsignedBits(a, bits)
      op match
        case PrimOp.BitNot => ua ^ ((BigInt(1) << bits) - 1)
        case PrimOp.Ctpop  => BigInt(ua.bitCount)
        case PrimOp.Ctlz   => BigInt(if ua == 0 then bits else bits - ua.bitLength)
        case _             => BigInt(if ua == 0 then bits else ua.lowestSetBit)

    private def evalBitBinary(op: PrimOp, a: BigInt, b: BigInt, bits: Int): BigInt =
      val ua = unsignedBits(a, bits)
      val mask = (BigInt(1) << bits) - 1
      op match
        case PrimOp.BitAnd => ua & unsignedBits(b, bits)
        case PrimOp.BitOr  => ua | unsignedBits(b, bits)
        case PrimOp.BitXor => ua ^ unsignedBits(b, bits)
        case PrimOp.Shl    =>
          val d = unsignedBits(b, 64)
          if d >= bits then BigInt(0) else (ua << d.toInt) & mask
        case PrimOp.LShr =>
          val d = unsignedBits(b, 64)
          if d >= bits then BigInt(0) else ua >> d.toInt
        case PrimOp.AShr => a >> unsignedBits(b, 64).min(BigInt(bits - 1)).toInt
        case _           =>
          val r = (unsignedBits(b, 64) % bits).toInt
          if r == 0 then ua
          else
            val shiftL = if op == PrimOp.Rotl then r else bits - r
            ((ua << shiftL) | (ua >> (bits - shiftL))) & mask

    /** `op` on `as`, an integer result as if its type had no bounds (or exact-width for bit operations). */
    private def exact(op: PrimOp, as: List[Value], in: CType, t: CType): Value =
      (op, as, in) match
        case (PrimOp.BitNot | PrimOp.Ctpop | PrimOp.Ctlz | PrimOp.Cttz, List(Whole(a)), CType.Int(bits, _)) =>
          Whole(evalBitUnary(op, a, bits))
        case (
              PrimOp.BitAnd | PrimOp.BitOr | PrimOp.BitXor | PrimOp.Shl | PrimOp.LShr | PrimOp.AShr | PrimOp.Rotl |
              PrimOp.Rotr,
              List(Whole(a), Whole(b)),
              CType.Int(bits, _)
            ) =>
          Whole(evalBitBinary(op, a, b, bits))
        case (PrimOp.Neg, List(Whole(a), _*), _)                    => Whole(-a)
        case (PrimOp.Not, List(Whole(a)), _)                        => truth(a == 0)
        case (PrimOp.Abs, List(Whole(a), _*), _)                    => Whole(a.abs)
        case (PrimOp.Widen | PrimOp.Convert, List(Whole(a), _*), _) => Whole(a)
        case (PrimOp.Bits, List(Whole(a)), _)   => Real(java.lang.Double.longBitsToDouble(a.toLong), single = false)
        case (PrimOp.Bits, List(Real(a, _)), _) => Whole(BigInt(java.lang.Double.doubleToRawLongBits(a)))
        case (PrimOp.ToFloat, List(Whole(a), _*), _) =>
          if t == CType.Float(32) then Real(a.toFloat.toDouble, single = true) else Real(a.toDouble, single = false)
        case (PrimOp.Div | PrimOp.Rem, List(_: Whole, Whole(b), _*), _) if b == 0 => refuse("it divides by zero")
        case (_, List(Whole(a), Whole(b), _*), _)                                 =>
          op match
            case PrimOp.Add => Whole(a + b)
            case PrimOp.Sub => Whole(a - b)
            case PrimOp.Mul => Whole(a * b)
            case PrimOp.Div => Whole(a / b)
            case PrimOp.Rem => Whole(a % b)
            case _          => compared(op, a.compare(b), ordered = true)
        case (PrimOp.Truncate, List(Real(a, _), _*), _) if !a.isNaN && !a.isInfinite => Whole(BigDecimal(a).toBigInt)
        case (_, List(Real(a, _), Real(b, _), _*), _)                                =>
          op match
            case PrimOp.Add => real(a + b, t)
            case PrimOp.Sub => real(a - b, t)
            case PrimOp.Mul => real(a * b, t)
            case PrimOp.Div => real(a / b, t)
            case PrimOp.Rem => real(a % b, t)
            case _ => compared(op, if a < b then -1 else if a > b then 1 else 0, ordered = !a.isNaN && !b.isNaN)
        case (_, List(Real(a, _), _*), _) =>
          op match
            case PrimOp.Neg                    => real(-a, t)
            case PrimOp.Abs                    => real(a.abs, t)
            case PrimOp.Sqrt                   => real(StrictMath.sqrt(a), t)
            case PrimOp.Floor                  => real(StrictMath.floor(a), t)
            case PrimOp.Sin                    => real(StrictMath.sin(a), t)
            case PrimOp.Cos                    => real(StrictMath.cos(a), t)
            case PrimOp.Exp                    => real(StrictMath.exp(a), t)
            case PrimOp.Log                    => real(StrictMath.log(a), t)
            case PrimOp.Widen | PrimOp.ToFloat => real(a, t)
            case _                             => refuse(s"it uses `$op` on a float")
        case _ => refuse(s"it uses `$op` on what is no number")

    /** `d` rounded to the float type `t`. A `f64` result rounded again is the `f32` result for the operations of
      * arithmetic and `sqrt`.
      */
    private def real(d: Double, t: CType): Value =
      if t == CType.Float(32) then Real(d.toFloat.toDouble, single = true) else Real(d, single = false)

    /** Comparison `op`, given how its operands compare; of a NaN, only `!=` holds. */
    private def compared(op: PrimOp, by: Int, ordered: Boolean): Value =
      truth(op match
        case PrimOp.Eq => ordered && by == 0
        case PrimOp.Ne => !ordered || by != 0
        case PrimOp.Lt => ordered && by < 0
        case PrimOp.Le => ordered && by <= 0
        case PrimOp.Gt => ordered && by > 0
        case PrimOp.Ge => ordered && by >= 0
        case _         => refuse(s"it uses `$op`"))
