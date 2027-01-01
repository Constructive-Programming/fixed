package fixed.packages

import fixed.backend.*
import fixed.core.Type
import fixed.json.ArtifactJson
import fixed.json.ArtifactJson.{Value, asObj, bool, int, listField, obj, str, tagged}

/** Deterministic lossless JSON codec for polymorphic baseline Core (`fixed.backend.Fn`),
  * used by the optional body tier (`body.json`, Rule CM7.3).
  */
private[packages] object CoreCodec extends CoreCodec

private[packages] trait CoreCodec:

  def encodeFn(f: Fn): Value =
    obj(
      "name" -> Value.Str(f.name),
      "params" -> Value.Arr(f.params.map(encodeVar)),
      "ret" -> encodeCType(f.ret),
      "version" -> f.version.fold[Value](Value.Null)(v =>
        obj("of" -> Value.Str(v.of), "conditional" -> Value.Bool(v.conditional))
      ),
      "body" -> encodeExpr(f.body)
    )

  def decodeFn(v: Value): Option[Fn] =
    for
      fs <- asObj(v)
      name <- str(fs, "name")
      ps <- listField(fs, "params")(decodeVar)
      ret <- fs.get("ret").flatMap(decodeCType)
      ver <- fs.get("version") match
        case Some(Value.Null) | None => Some(None)
        case Some(vo)                =>
          for vfs <- asObj(vo); of <- str(vfs, "of"); cond <- bool(vfs, "conditional") yield Some(Version(of, cond))
      body <- fs.get("body").flatMap(decodeExpr)
    yield Fn(name, ps, ret, body, ver)

  protected def encodeCType(t: CType): Value = t match
    case CType.Int(bits, signed) => tagged("int", "bits" -> Value.Num(bits), "signed" -> Value.Bool(signed))
    case CType.Float(bits)       => tagged("float", "bits" -> Value.Num(bits))
    case CType.Bool              => tagged("bool")
    case CType.Unit              => tagged("unit")
    case CType.Boxed             => tagged("boxed")
    case CType.Slot(w)           => tagged("slot", "witness" -> Value.Str(w))
    case CType.Witness           => tagged("witness")
    case CType.Table             => tagged("table")
    case CType.Position          => tagged("position")
    case CType.Imm(w, tag)       => tagged("imm", "width" -> Value.Num(w), "tagged" -> Value.Bool(tag))
    case CType.Hole              => tagged("hole")
    case CType.Words(ts)         => tagged("words", "types" -> Value.Arr(ts.map(encodeCType)))
    case _: CType.Flat           => sys.error("internal: a flat value is its words here")

  protected def decodeCType(v: Value): Option[CType] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "int"      => for b <- int(fs, "bits"); s <- bool(fs, "signed") yield CType.Int(b, s)
        case "float"    => int(fs, "bits").map(CType.Float(_))
        case "bool"     => Some(CType.Bool)
        case "unit"     => Some(CType.Unit)
        case "boxed"    => Some(CType.Boxed)
        case "slot"     => str(fs, "witness").map(CType.Slot(_))
        case "witness"  => Some(CType.Witness)
        case "table"    => Some(CType.Table)
        case "position" => Some(CType.Position)
        case "imm"      => for w <- int(fs, "width"); t <- bool(fs, "tagged") yield CType.Imm(w, t)
        case "hole"     => Some(CType.Hole)
        case "words"    => listField(fs, "types")(decodeCType).map(CType.Words(_))
        case _          => None
      }
    }

  private def encodeVar(v: Atom.Var): Value = obj("name" -> Value.Str(v.name), "ctype" -> encodeCType(v.ctype))

  private def decodeVarFields(fs: Map[String, Value]): Option[Atom.Var] =
    for n <- str(fs, "name"); t <- fs.get("ctype").flatMap(decodeCType) yield Atom.Var(n, t)

  private def decodeVar(v: Value): Option[Atom.Var] = asObj(v).flatMap(decodeVarFields)

  private def encodeStaticTable(st: Atom.StaticTable): Value =
    obj(
      "key" -> Value.Str(st.key),
      "entries" -> Value.Arr(st.entries.map((s, x) => Value.Arr(List(Value.Str(s), Value.Str(x)))))
    )

  private def decodeStaticTable(v: Value): Option[Atom.StaticTable] =
    for
      fs <- asObj(v)
      k <- str(fs, "key")
      es <- listField(fs, "entries") {
        case Value.Arr(List(Value.Str(s), Value.Str(x))) => Some(s -> x)
        case _                                           => None
      }
    yield Atom.StaticTable(k, es)

  private def encodeAtom(a: Atom): Value = a match
    case Atom.Var(n, t)        => tagged("var", "name" -> Value.Str(n), "ctype" -> encodeCType(t))
    case Atom.IntC(v, t)       => tagged("int", "value" -> Value.Str(v.toString), "ctype" -> encodeCType(t))
    case Atom.FloatC(v, t)     => tagged("float", "value" -> Value.Str(v.toString), "ctype" -> encodeCType(t))
    case Atom.BoolC(b)         => tagged("bool", "value" -> Value.Bool(b))
    case Atom.UnitC            => tagged("unit")
    case Atom.StrC(s)          => tagged("str", "value" -> Value.Str(s))
    case w: Atom.StaticWitness => tagged("witness", ("name" -> Value.Str(w.name)) :: madeFor(w)*)
    case st: Atom.StaticTable  => tagged("table", "table" -> encodeStaticTable(st))
    case Atom.DynTable(l, cs)  => tagged("dynTable", "layout" -> encodeStaticTable(l), "captures" -> atoms(cs))

  /** What lowering made static witness `w` for, which only Core that a link compiles says. */
  protected def madeFor(w: Atom.StaticWitness): List[(String, Value)] = Nil

  /** The most words that a field takes in the cell of a field past others, which is [[Size.most]] but in such Core. */
  protected def encodeMost(p: Past): List[(String, Value)] = Nil

  private def optional[A](fs: Map[String, Value], k: String)(f: Value => Option[A]): Option[Option[A]] =
    fs.get(k).fold(Some(None))(f(_).map(Some(_)))

  protected def atoms(as: List[Atom]): Value = Value.Arr(as.map(encodeAtom))

  private def decodeAtoms(fs: Map[String, Value], k: String): Option[List[Atom]] = listField(fs, k)(decodeAtom)

  private def decodeAtom(v: Value): Option[Atom] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "var" => decodeVarFields(fs)
        case "int" =>
          for s <- str(fs, "value"); bi <- scala.util.Try(BigInt(s)).toOption; t <- fs.get("ctype").flatMap(decodeCType)
          yield Atom.IntC(bi, t)
        case "float" =>
          for
            s <- str(fs, "value"); bd <- scala.util.Try(BigDecimal(s)).toOption;
            t <- fs.get("ctype").flatMap(decodeCType)
          yield Atom.FloatC(bd, t)
        case "bool"    => bool(fs, "value").map(Atom.BoolC(_))
        case "unit"    => Some(Atom.UnitC)
        case "str"     => str(fs, "value").map(Atom.StrC(_))
        case "witness" =>
          for
            n <- str(fs, "name"); of <- optional(fs, "of")(decodeCType);
            source <- optional(fs, "source") { case Value.Str(k) => Some(Type.PrimType(k)); case _ => None }
          yield Atom.StaticWitness(n)(of, source)
        case "table"    => fs.get("table").flatMap(decodeStaticTable)
        case "dynTable" =>
          for l <- fs.get("layout").flatMap(decodeStaticTable); cs <- decodeAtoms(fs, "captures")
          yield Atom.DynTable(l, cs)
        case _ => None
      }
    }

  private def encodePrimOp(op: PrimOp): Value = op match
    case PrimOp.Checked(inner, at, ov, z) =>
      tagged(
        "checked",
        "op" -> encodePrimOp(inner),
        "at" -> Value.Str(at),
        "overflow" -> Value.Bool(ov),
        "zero" -> Value.Bool(z)
      )
    case PrimOp.Exact(inner) =>
      tagged("exact", "op" -> encodePrimOp(inner))
    case PrimOp.Saturating(inner, at) =>
      tagged("saturating", "op" -> encodePrimOp(inner), "at" -> Value.Str(at))
    case plain => tagged(plain.toString)

  /** The operations without parts, by name. */
  private val simpleOps: Map[String, PrimOp] =
    import PrimOp.*
    List(
      Abs,
      Add,
      Bits,
      BitAnd,
      BitOr,
      BitXor,
      BitNot,
      Shl,
      LShr,
      AShr,
      Ctpop,
      Ctlz,
      Cttz,
      Rotl,
      Rotr,
      Convert,
      Cos,
      Div,
      Eq,
      Exp,
      Floor,
      Ge,
      Gt,
      Le,
      Log,
      Lt,
      Mul,
      Ne,
      Neg,
      Not,
      Rem,
      Sin,
      Sqrt,
      Sub,
      ToFloat,
      Truncate,
      Widen
    ).map(op => op.toString -> op).toMap

  private def decodePrimOp(v: Value): Option[PrimOp] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "checked" =>
          for
            op <- fs.get("op").flatMap(decodePrimOp); at <- str(fs, "at"); ov <- bool(fs, "overflow");
            z <- bool(fs, "zero")
          yield PrimOp.Checked(op, at, ov, z)
        case "exact"      => fs.get("op").flatMap(decodePrimOp).map(PrimOp.Exact(_))
        case "saturating" =>
          for op <- fs.get("op").flatMap(decodePrimOp); at <- str(fs, "at") yield PrimOp.Saturating(op, at)
        case name => simpleOps.get(name)
      }
    }

  private def encodeStatic(s: Static): Value = s match
    case Static.Cell(tag, fs) =>
      tagged("cell", "tag" -> Value.Num(tag), "fields" -> Value.Arr(fs.map(encodeStatic)))
    case Static.Bits(slot)              => tagged("bits", "slot" -> Value.Str(slot.toString))
    case Static.Text(s)                 => tagged("str", "value" -> Value.Str(s))
    case Static.Mark(n)                 => tagged("mark", "number" -> Value.Num(n))
    case Static.Packed(width, es, size) =>
      val words = Value.Arr(es.toList.map(e => Value.Str(e.toString)))
      tagged("array", "width" -> Value.Num(width), "elements" -> words, "size" -> Value.Num(size))

  private def decodeStatic(v: Value): Option[Static] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "cell" =>
          for tag <- int(fs, "tag"); fields <- listField(fs, "fields")(decodeStatic)
          yield Static.Cell(tag, fields)
        case "bits"  => str(fs, "slot").flatMap(_.toLongOption).map(Static.Bits(_))
        case "str"   => str(fs, "value").map(Static.Text(_))
        case "mark"  => int(fs, "number").map(Static.Mark(_))
        case "array" =>
          for
            width <- int(fs, "width")
            es <- listField(fs, "elements") { case Value.Str(s) => s.toLongOption; case _ => None }
            size <- int(fs, "size")
          yield Static.Packed(width, es.toVector, size)
        case _ => None
      }
    }

  private def encodeRhs(rhs: Rhs): Value = rhs match
    case Rhs.Move(a)          => tagged("move", "atom" -> encodeAtom(a))
    case Rhs.Prim(op, as)     => tagged("prim", "op" -> encodePrimOp(op), "args" -> atoms(as))
    case Rhs.Call(fn, as, rt) => tagged("call", "fn" -> Value.Str(fn), "args" -> atoms(as), "runtime" -> Value.Bool(rt))
    case Rhs.If(c, t, e)      => tagged("if", "cond" -> encodeAtom(c), "then" -> encodeExpr(t), "else" -> encodeExpr(e))
    case Rhs.Con(tag, fs)     => tagged("con", "tag" -> Value.Num(tag), "fields" -> atoms(fs))
    case Rhs.Field(o, slot, past) =>
      encodePlace("field", "obj" -> encodeAtom(o), slot, past)
    case Rhs.Switch(s, cases) => tagged(
        "switch",
        "scrutinee" -> encodeAtom(s),
        "cases" -> Value.Arr(cases.map((t, e) => obj("tag" -> Value.Num(t), "expr" -> encodeExpr(e))))
      )
    case Rhs.Closure(c, cs, x) =>
      tagged("closure", "code" -> Value.Str(c), "captures" -> atoms(cs), "exclusive" -> Value.Str(x))
    case Rhs.CallClosure(c, as, x)  => encodeIndirect("callClosure", "closure" -> encodeAtom(c), as, x)
    case Rhs.CallTable(t, e, as, x) =>
      encodeIndirect("callTable", "table" -> encodeAtom(t), as, x, Some("entry" -> Value.Num(e)))
    case Rhs.Catch(fn, as)      => tagged("catch", "fn" -> Value.Str(fn), "args" -> atoms(as))
    case Rhs.Reuse(c, t, fs, u) => tagged(
        "reuse",
        "cell" -> encodeAtom(c),
        "tag" -> Value.Num(t),
        "fields" -> atoms(fs),
        "unconditional" -> Value.Bool(u)
      )
    case Rhs.Hole(c, slot, past) =>
      encodePlace("hole", "cell" -> encodeAtom(c), slot, past)
    case Rhs.Fill(h, v)   => tagged("fill", "hole" -> encodeAtom(h), "value" -> encodeAtom(v))
    case Rhs.Static(cell) => tagged("static", "cell" -> encodeStatic(cell))
    case Rhs.Panic(m, d)  => tagged("panic", "message" -> Value.Str(m), "discharged" -> Value.Bool(d))
    case Rhs.Needs(n)     =>
      tagged(
        "needs",
        "site" -> encodeLets(n.site),
        "on" -> Value.Arr(n.on.filter(_.needed).map(c => encodeLets(c.lets))),
        "callee" -> Value.Bool(n.callee)
      )

  private def encodeLets(lets: Map[String, Boolean]): Value =
    Value.Arr(lets.toList.sorted.map((x, b) => obj("name" -> Value.Str(x), "stops" -> Value.Bool(b))))

  private def decodeLets(v: Value): Option[Map[String, Boolean]] =
    listField(Map("lets" -> v), "lets")(l =>
      for fs <- asObj(l); x <- str(fs, "name"); b <- bool(fs, "stops") yield x -> b
    ).map(_.toMap)

  private def encodeIndirect(
      kind: String,
      target: (String, Value),
      as: List[Atom],
      exclusive: Boolean,
      extra: Option[(String, Value)] = None
  ): Value =
    Value.Obj(("kind" -> Value.Str(kind)) :: target :: extra.toList :::
      List("args" -> atoms(as), "exclusive" -> Value.Bool(exclusive)))

  private def decodeIndirect(fs: Map[String, Value], targetKey: String): Option[(Atom, List[Atom], Boolean)] =
    for t <- fs.get(targetKey).flatMap(decodeAtom); as <- decodeAtoms(fs, "args"); x <- bool(fs, "exclusive")
    yield (t, as, x)

  private def encodePlace(kind: String, target: (String, Value), slot: Int, past: Past): Value =
    val place = List(target, "slot" -> Value.Num(slot), "past" -> atoms(past.witnesses)) ++ encodeMost(past)
    tagged(kind, place*)

  private def decodePlace(fs: Map[String, Value], targetKey: String): Option[(Atom, Int, Past)] =
    for
      t <- fs.get(targetKey).flatMap(decodeAtom); slot <- int(fs, "slot"); ws <- decodeAtoms(fs, "past");
      most <- if fs.contains("most") then int(fs, "most").filter(m => m >= 1 && m <= Size.most) else Some(Size.most)
    yield (t, slot, Past(ws, most))

  private def decodeRhs(v: Value): Option[Rhs] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "move" => fs.get("atom").flatMap(decodeAtom).map(Rhs.Move(_))
        case "prim" =>
          for op <- fs.get("op").flatMap(decodePrimOp); as <- decodeAtoms(fs, "args") yield Rhs.Prim(op, as)
        case "call" =>
          for f <- str(fs, "fn"); as <- decodeAtoms(fs, "args"); rt <- bool(fs, "runtime") yield Rhs.Call(f, as, rt)
        case "if" =>
          for
            c <- fs.get("cond").flatMap(decodeAtom); t <- fs.get("then").flatMap(decodeExpr);
            e <- fs.get("else").flatMap(decodeExpr)
          yield Rhs.If(c, t, e)
        case "con"    => for tag <- int(fs, "tag"); fds <- decodeAtoms(fs, "fields") yield Rhs.Con(tag, fds)
        case "field"  => decodePlace(fs, "obj").map(Rhs.Field(_, _, _))
        case "switch" =>
          for
            s <- fs.get("scrutinee").flatMap(decodeAtom)
            cs <- listField(fs, "cases")(cv =>
              for cfs <- asObj(cv); t <- int(cfs, "tag"); e <- cfs.get("expr").flatMap(decodeExpr) yield (t, e)
            )
          yield Rhs.Switch(s, cs)
        case "closure" =>
          for c <- str(fs, "code"); cs <- decodeAtoms(fs, "captures"); x <- str(fs, "exclusive")
          yield Rhs.Closure(c, cs, x)
        case "callClosure" => decodeIndirect(fs, "closure").map((c, as, x) => Rhs.CallClosure(c, as, x))
        case "callTable"   =>
          for (t, as, x) <- decodeIndirect(fs, "table"); e <- int(fs, "entry") yield Rhs.CallTable(t, e, as, x)
        case "catch" => for f <- str(fs, "fn"); as <- decodeAtoms(fs, "args") yield Rhs.Catch(f, as)
        case "reuse" =>
          for
            c <- fs.get("cell").flatMap(decodeAtom); t <- int(fs, "tag"); fds <- decodeAtoms(fs, "fields");
            u <- bool(fs, "unconditional")
          yield Rhs.Reuse(c, t, fds, u)
        case "hole" => decodePlace(fs, "cell").map(Rhs.Hole(_, _, _))
        case "fill" =>
          for h <- fs.get("hole").flatMap(decodeAtom); vl <- fs.get("value").flatMap(decodeAtom) yield Rhs.Fill(h, vl)
        case "static" => fs.get("cell").flatMap(decodeStatic).collect { case c: (Static.Cell | Static.Packed) =>
            Rhs.Static(c)
          }
        case "panic" => for m <- str(fs, "message"); d <- bool(fs, "discharged") yield Rhs.Panic(m, d)
        case "needs" =>
          for
            site <- fs.get("site").flatMap(decodeLets); on <- listField(fs, "on")(decodeLets);
            callee <- bool(fs, "callee")
          yield Rhs.Needs(Needs(site, on.map(Needs.Code(_)(true)), callee))
        case _ => None
      }
    }

  private def encodeExpr(e: Expr): Value = e match
    case Expr.Let(x, rhs, b) => tagged("let", "var" -> encodeVar(x), "rhs" -> encodeRhs(rhs), "body" -> encodeExpr(b))
    case Expr.Ret(a)         => tagged("ret", "atom" -> encodeAtom(a))
    case Expr.Dup(x, b)      => tagged("dup", "var" -> encodeVar(x), "body" -> encodeExpr(b))
    case Expr.Drop(x, b)     => tagged("drop", "var" -> encodeVar(x), "body" -> encodeExpr(b))

  private def decodeVarBody(fs: Map[String, Value]): Option[(Atom.Var, Expr)] =
    for x <- fs.get("var").flatMap(decodeVar); b <- fs.get("body").flatMap(decodeExpr) yield (x, b)

  private def decodeExpr(v: Value): Option[Expr] =
    asObj(v).flatMap { fs =>
      str(fs, "kind").flatMap {
        case "let"  => for (x, b) <- decodeVarBody(fs); r <- fs.get("rhs").flatMap(decodeRhs) yield Expr.Let(x, r, b)
        case "ret"  => fs.get("atom").flatMap(decodeAtom).map(Expr.Ret(_))
        case "dup"  => decodeVarBody(fs).map(Expr.Dup(_, _))
        case "drop" => decodeVarBody(fs).map(Expr.Drop(_, _))
        case _      => None
      }
    }

  private val _ = ArtifactJson
