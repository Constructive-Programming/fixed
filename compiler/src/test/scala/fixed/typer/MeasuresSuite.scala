package fixed.typer

import fixed.ast.Trees
import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** Rule 7.4.h, point 1: the measures that are sizes of results, fields of records and weights of values, at the types of
  * an instantiation; Rule 7.4.i: those of an `unfold`.
  */
class MeasuresSuite extends munit.FunSuite:
  private val sizes = List(
    "a `let` of the array" ->
      """
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 =
      |    if i < a.size():
      |        let b = a.set(i, i)
      |        fill(b, i + 1)
      |    else: a
      |""".stripMargin,
    "two writes" ->
      """
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 with Overflow =
      |    if i + 1 < a.size():
      |        let b = a.set(i, 1)
      |        fill(b.set(i + 1, 2), i + 2)
      |    else: a
      |""".stripMargin,
    "a choice of arrays" ->
      """
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 =
      |    if i < a.size(): fill(if i > 2: a.set(i, i) else: a, i + 1) else: a
      |""".stripMargin,
    "a function that keeps the size" ->
      """
      |fn put(a: Array of u64, i: u64) -> Array of u64 = if i < a.size(): a.set(i, 7) else: a
      |
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 =
      |    if i < a.size(): fill(put(a, i), i + 1) else: a
      |""".stripMargin,
    "down a heap" ->
      """
      |rec fn sink(a: Array of u64, i: u64) -> Array of u64 with Overflow + OutOfBounds =
      |    let c = 2 * i + 1
      |    if c < a.size(): sink(a.set(c, i), c) else: a
      |""".stripMargin,
    "a capability's `set`" ->
      """
      |rec fn fill(a: C is Updating of (u64, u64), i: u64) -> C = if i < a.size(): fill(a.set(i, i), i + 1) else: a
      |""".stripMargin,
    "a grid, by rows" ->
      """
      |rec fn fill(g: Grid of u64, x: u64, y: u64) -> Grid of u64 =
      |    if y < g.height():
      |        if x < g.width(): fill(g.set(x, y, x), x + 1, y) else: fill(g, 0, y + 1)
      |    else: g
      |""".stripMargin,
    "a field that a pattern binds" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 =
      |    match s:
      |        St.St(k, v) => if k == 0: v else: go(St.St(k - 1, v))
      |""".stripMargin,
    "the size of an array in a record" ->
      """
      |data St:
      |    St(a: Array of u64, i: u64)
      |
      |rec fn go(s: St) -> Array of u64 =
      |    if s.i < s.a.size(): go(St.St(s.a.set(s.i, 1), s.i + 1)) else: s.a
      |""".stripMargin,
    "an element of a tuple" ->
      """
      |rec fn go(s: (u64, u64)) -> u64 =
      |    let (k, v) = s
      |    if k == 0: v else: go((k - 1, v))
      |""".stripMargin,
    "a part of a tuple, other names after it" ->
      """
      |rec fn go(p: (List of u64, u64)) -> u64 =
      |    let (xs, n) = p
      |    let k = 1
      |    fn more(x: u64) -> u64 = x.wrappingAdd(k)
      |    match xs:
      |        List.Nil => n
      |        List.Cons(_, t) => go((t, more(n)))
      |""".stripMargin,
    "a field as the bound" ->
      """
      |data Im:
      |    Im(w: u64, h: u64)
      |
      |rec fn go(m: Im, x: u64) -> u64 = if x < m.w: go(m, x + 1) else: x
      |""".stripMargin,
    "a field of a field" ->
      """
      |data In:
      |    In(k: u64)
      |
      |data Out:
      |    Out(i: In, v: u64)
      |
      |rec fn go(s: Out) -> u64 = if s.i.k == 0: s.v else: go(Out.Out(In.In(s.i.k - 1), s.v))
      |""".stripMargin,
    "two functions of a record" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn even(s: St) -> bool = if s.k == 0: true else: odd(St.St(s.k - 1, 0))
      |
      |rec fn odd(s: St) -> bool = if s.k == 0: false else: even(St.St(s.k - 1, 0))
      |""".stripMargin,
    "a `let` of the record" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 =
      |    let k = s.k
      |    if k == 0: s.v
      |    else:
      |        let n = St.St(k - 1, s.v)
      |        go(n)
      |""".stripMargin,
    "a field of one of two variants" ->
      """
      |data V:
      |    A(k: u64)
      |    B
      |
      |rec fn go(s: V) -> u64 =
      |    match s:
      |        V.A(k) => if k == 0: 0 else: go(V.A(k - 1))
      |        V.B => 0
      |""".stripMargin,
    "two fields" ->
      """
      |data At:
      |    At(x: u64, y: u64)
      |
      |rec fn scan(p: At, w: u64, h: u64) -> u64 =
      |    if p.y >= h: 0
      |    else if p.x >= w: scan(At.At(0, p.y + 1), w, h)
      |    else: scan(At.At(p.x + 1, p.y), w, h)
      |""".stripMargin,
    "a prop of the record" ->
      """
      |data St:
      |    St(i: u64, n: u64)
      |    prop le: self.i <= self.n
      |
      |rec fn go(s: St) -> u64 = if s.i == s.n: s.i else: go(St.St(s.i + 1, s.n))
      |""".stripMargin,
    "the result of a function of what stays" ->
      """
      |fn count(xs: List of u64) -> u64 = xs.size()
      |
      |rec fn go(xs: List of u64, i: u64) -> u64 = if i < count(xs): go(xs, i + 1) else: i
      |""".stripMargin,
    "a bound that a capability's member gives" ->
      """
      |cap Lim:
      |    fn lim(k: u64) -> u64
      |
      |rec fn go(l: T is Lim, i: u64) -> u64 = if i < l.lim(2): go(l, i + 1) else: i
      |""".stripMargin,
    "elements that a `match` binds" ->
      """
      |rec fn go(s: (u64, u64)) -> u64 =
      |    match s:
      |        (k, v) => if k == 0: v else: go((k - 1, v))
      |""".stripMargin,
    "fields that a `let` binds" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 =
      |    let St.St(k, v) = s
      |    if k == 0: v else: go(St.St(k - 1, v))
      |""".stripMargin,
    "a field in a tuple" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: (St, u64)) -> u64 =
      |    match s:
      |        (St.St(k, v), w) => if k == 0: v else: go((St.St(k - 1, v), w))
      |""".stripMargin,
    "fields that a struct pattern binds" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 =
      |    let St{v: a, k: b} = s
      |    if b == 0: a else: go(St.St(b - 1, a))
      |""".stripMargin
  )

  private val sizesOpen = List(
    "the counter stays" ->
      """
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 = if i < a.size(): fill(a.set(i, i), i) else: a
      |""".stripMargin,
    "the array grows" ->
      """
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 with Overflow = if i < a.size(): fill(Updating.tabulate(a.size() + 1, (_i) -> 0), i + 1) else: a
      |""".stripMargin,
    "away from 0" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 with Overflow = if s.k == 0: s.v else: go(St.St(s.k + 1, s.v))
      |""".stripMargin,
    "the record as it was" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 = if s.k == 0: s.v else: go(s)
      |""".stripMargin,
    "two variants, one goes up" ->
      """
      |data V:
      |    A(k: u64)
      |    B(k: u64)
      |
      |rec fn go(s: V) -> u64 with Overflow =
      |    match s:
      |        V.A(k) => if k == 0: 0 else: go(V.B(k - 1))
      |        V.B(k) => if k == 0: 0 else: go(V.A(k + 5))
      |""".stripMargin,
    "a function that sets the size" ->
      """
      |fn cut(a: Array of u64) -> Array of u64 = Updating.tabulate(9, (_i) -> a.size())
      |
      |rec fn fill(a: Array of u64, i: u64) -> Array of u64 = if i < a.size(): fill(cut(a), 0) else: a
      |""".stripMargin,
    "below 0" ->
      """
      |data S:
      |    S(k: i64)
      |
      |rec fn go(s: S) -> i64 with Overflow = if s.k == 0: 0 else: go(S.S(s.k - 1))
      |""".stripMargin,
    "a field that only the other variant has" ->
      """
      |rec fn f(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => f(List.Cons(0, List.Nil))
      |        List.Cons(a, _) => if 0 <= a: f(List.Nil) else: 0
      |""".stripMargin,
    "a field that stays" ->
      """
      |data Z:
      |    Z(v: u64)
      |
      |rec fn up(i: Z, n: u64) -> u64 = if i.v < n: up(Z.Z(i.v), n) else: 0
      |""".stripMargin,
    "the result of a function of what grows" ->
      """
      |fn count(xs: List of u64) -> u64 = xs.size()
      |
      |rec fn go(xs: List of u64, i: u64) -> u64 with Overflow = if i < count(xs): go(List.Cons(1, xs), i + 1) else: i
      |""".stripMargin,
    "a bound that an effect gives" ->
      """
      |effect Src:
      |    fn next() -> u64
      |
      |fn lim() -> u64 with Src = Src.next()
      |
      |rec fn go(i: u64) -> u64 with Src + Overflow = if i < lim(): go(i + 1) else: i
      |""".stripMargin,
    "a bound of a function with any effect" ->
      """
      |rec fn go(f: u64 -> u64 with E, i: u64) -> u64 with E + Overflow = if i < f(3): go(f, i + 1) else: i
      |""".stripMargin,
    "a bound that a callback with an effect gives" ->
      """
      |effect Src:
      |    fn next() -> u64
      |
      |fn src(a: u64, b: u64) -> u64 with Src = Src.next()
      |
      |rec fn go(xs: List of u64, i: u64) -> u64 with Overflow + Src = if i < xs.fold(0, src): go(xs, i + 1) else: i
      |""".stripMargin,
    "a bound that a member with an effect gives" ->
      """
      |effect Src:
      |    fn next() -> u64
      |
      |cap Lim:
      |    fn lim(k: u64) -> u64 with Src
      |
      |rec fn go(l: T is Lim, i: u64) -> u64 with Overflow + Src = if i < l.lim(2): go(l, i + 1) else: i
      |""".stripMargin,
    "a member of the counter as its bound" ->
      """
      |cap Lim:
      |    fn lim(k: u64) -> u64
      |
      |rec fn go(l: T is Lim, i: u64) -> u64 with Overflow = if i < l.lim(i): go(l, i + 1) else: i
      |""".stripMargin,
    "the other element goes down" ->
      """
      |rec fn go(s: (u64, u64)) -> u64 =
      |    match s:
      |        (k, v) => if k == 0 || v == 0: v else: go((v - 1, k))
      |""".stripMargin,
    "a field that a struct pattern binds stays" ->
      """
      |data St:
      |    St(k: u64, v: u64)
      |
      |rec fn go(s: St) -> u64 with Overflow =
      |    let St{v: a, k: b} = s
      |    if b == 0: a else: go(St.St(b, a + 1))
      |""".stripMargin
  )

  private val lists = List(
    "the smaller elements" ->
      """
      |fn keep(xs: List of u64, f: u64 -> bool) -> List of u64 =
      |    xs.fold((x, r) -> if f(x): List.Cons(x, r) else: r, () -> List.Nil)
      |
      |fn join(xs: List of u64, ys: List of u64) -> List of u64 = xs.fold((x, r) -> List.Cons(x, r), () -> ys)
      |
      |rec fn qs(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Nil
      |        List.Cons(h, t) =>
      |            let lo = qs(keep(t, (x) -> x < h))
      |            join(lo, List.Cons(h, qs(keep(t, (x) -> x >= h))))
      |""".stripMargin,
    "the rest of the rest" ->
      """
      |fn rest(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Nil
      |        List.Cons(_, t) => t
      |
      |rec fn go(xs: List of u64, n: u64) -> u64 =
      |    match xs:
      |        List.Nil => n
      |        List.Cons(_, t) => go(rest(t), n.wrappingAdd(1))
      |""".stripMargin,
    "each element changed" ->
      """
      |rec fn go(xs: List of u64, n: u64) -> u64 =
      |    match xs:
      |        List.Nil => n
      |        List.Cons(_, t) => go(t.map((x) -> x / 2), n.wrappingAdd(1))
      |""".stripMargin,
    "two elements made one" ->
      """
      |rec fn go(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Cons(a, List.Cons(b, t)) => go(List.Cons(a.wrappingAdd(b), t))
      |        _ => xs
      |""".stripMargin,
    "trees still to visit" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |rec fn go(ts: List of T, n: u64) -> u64 =
      |    match ts:
      |        List.Nil => n
      |        List.Cons(T.L, r) => go(r, n)
      |        List.Cons(T.N(a, v, b), r) => go(List.Cons(a, List.Cons(b, r)), n.wrappingAdd(v))
      |""".stripMargin,
    "the prelude's `filter`" ->
      """
      |rec fn qs(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => qs(t.filter((x) -> x < h))
      |""".stripMargin,
    "the prelude's `tail`" ->
      """
      |rec fn qs(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => qs(t.tail())
      |""".stripMargin,
    "parts in a tuple" ->
      """
      |fn part(xs: List of u64, p: u64) -> (List of u64, List of u64) =
      |    xs.fold((x, r) ->
      |        match r:
      |            (a, b) => if x < p: (List.Cons(x, a), b) else: (a, List.Cons(x, b)), () -> (List.Nil, List.Nil))
      |
      |rec fn go(xs: List of u64) -> u64 with Overflow =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) =>
      |            let (a, b) = part(t, h)
      |            go(a) + go(b)
      |""".stripMargin,
    "a recursive function that keeps some" ->
      """
      |rec fn keep(xs: List of u64, p: u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Nil
      |        List.Cons(h, t) => if h < p: List.Cons(h, keep(t, p)) else: keep(t, p)
      |
      |rec fn qs(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => qs(keep(t, h))
      |""".stripMargin,
    "a `match` on a call" ->
      """
      |fn rest(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Nil
      |        List.Cons(h, t) => t
      |
      |rec fn go(xs: List of u64) -> u64 =
      |    match rest(xs):
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t)
      |""".stripMargin,
    "two functions" ->
      """
      |rec fn f(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => g(t.filter((x) -> x > h))
      |
      |rec fn g(xs: List of u64) -> u64 = f(xs)
      |""".stripMargin,
    "halves" ->
      """
      |fn half(xs: List of u64) -> (List of u64, List of u64) =
      |    xs.fold((x, r) ->
      |        match r:
      |            (a, b) => (List.Cons(x, b), a), () -> (List.Nil, List.Nil))
      |
      |rec fn go(xs: List of u64) -> u64 with Overflow =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(a, List.Nil) => a
      |        List.Cons(a, List.Cons(b, t)) =>
      |            let (l, r) = half(t)
      |            go(List.Cons(a, l)) + go(List.Cons(b, r))
      |""".stripMargin,
    "a list of any type" ->
      """
      |rec fn go(xs: List of T) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t.filter((x) -> true))
      |""".stripMargin,
    "a part of a part of a tree" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |fn left(t: T) -> T =
      |    match t:
      |        T.L => T.L
      |        T.N(a, _, _) => a
      |
      |rec fn go(t: T) -> u64 =
      |    match t:
      |        T.L => 0
      |        T.N(a, v, b) => go(left(b))
      |""".stripMargin,
    "the `map` that the compiler derives" ->
      """
      |data Bx of A:
      |    E
      |    C(h: A, t: Bx of A)
      |
      |rec fn go(xs: Bx of u64) -> u64 =
      |    match xs:
      |        Bx.E => 0
      |        Bx.C(_, t) => go(t.map((x) -> x))
      |""".stripMargin,
    "the result of its own call" ->
      """
      |rec fn f(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Nil
      |        List.Cons(h, t) => f(f(t))
      |""".stripMargin,
    "a function in the function" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    fn less(ys: List of u64) -> List of u64 =
      |        match ys:
      |            List.Nil => List.Nil
      |            List.Cons(_, r) => r
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(less(t))
      |""".stripMargin,
    "heavier elements" ->
      """
      |rec fn go(xs: List of (List of u64)) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t.map((x) -> List.Cons(1, x)))
      |""".stripMargin,
    "a list of lists" ->
      """
      |rec fn go(xs: List of (List of u64)) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(List.Nil, t) => go(t)
      |        List.Cons(List.Cons(h, r), t) => go(List.Cons(r.map((x) -> x), t))
      |""".stripMargin,
    "the prelude's `fold`" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t.fold(List.Nil, (acc, x) -> List.Cons(x, acc)))
      |""".stripMargin,
    "the prelude's `foldRight`" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t.foldRight(List.Nil, (x, r) -> if x > h: List.Cons(x, r) else: r))
      |""".stripMargin,
    "a list written out" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Cons(a, List.Cons(b, List.Cons(c, List.Nil))) => go([a, b])
      |        _ => 0
      |""".stripMargin,
    "all parameters together" ->
      """
      |rec fn rev(xs: List of u64, ys: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => ys
      |        List.Cons(h, t) => rev(t, List.Cons(h, ys))
      |
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(rev(t, List.Nil))
      |""".stripMargin,
    "the branches of a tree exchanged" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |fn mirror(t: T) -> T = t.fold(() -> T.L, (l, v, r) -> T.N(r, v, l))
      |
      |rec fn go(t: T) -> u64 =
      |    match t:
      |        T.L => 0
      |        T.N(l, v, r) => go(mirror(l))
      |""".stripMargin,
    "a tree put at the end of one branch" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |fn spine(t: T, u: T) -> T = t.fold(() -> u, (l, v, r) -> T.N(l, v, T.L))
      |
      |rec fn go(t: T) -> u64 =
      |    match t:
      |        T.L => 0
      |        T.N(l, v, r) => go(spine(l, r))
      |""".stripMargin
  )

  private val listsOpen = List(
    "a function that adds as many" ->
      """
      |fn keep(xs: List of u64, f: u64 -> bool) -> List of u64 =
      |    xs.fold((x, r) -> if f(x): List.Cons(x, r) else: List.Cons(0, List.Cons(1, r)), () -> List.Nil)
      |
      |rec fn qs(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => qs(keep(t, (x) -> x < h))
      |""".stripMargin,
    "the list built again" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Cons(a, t) => go(List.Cons(a, t))
      |        _ => 0
      |""".stripMargin,
    "the trees grow" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |fn grow(t: T) -> T = T.N(t, 0, t)
      |
      |rec fn go(ts: List of T) -> u64 =
      |    match ts:
      |        List.Nil => 0
      |        List.Cons(T.L, r) => go(r)
      |        List.Cons(T.N(a, v, b), r) => go(List.Cons(a, List.Cons(b, r.map((t) -> grow(t)))))
      |""".stripMargin,
    "the elements in another order" ->
      """
      |rec fn rev(xs: List of u64, ys: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => ys
      |        List.Cons(h, t) => rev(t, List.Cons(h, ys))
      |
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(rev(t, List.Cons(h, List.Nil)))
      |""".stripMargin,
    "twice the rest" ->
      """
      |fn join(xs: List of u64, ys: List of u64) -> List of u64 = xs.fold((x, r) -> List.Cons(x, r), () -> ys)
      |
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(join(t, t))
      |""".stripMargin,
    "the tree goes back" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |rec fn go(ts: List of T) -> u64 =
      |    match ts:
      |        List.Nil => 0
      |        List.Cons(T.L, r) => go(r)
      |        List.Cons(T.N(a, v, b), r) => go(List.Cons(T.N(a, v, b), r))
      |""".stripMargin,
    "a name bound again" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) =>
      |            let t = xs
      |            go(t)
      |""".stripMargin,
    "the rest of the other list" ->
      """
      |rec fn go(xs: List of u64, ys: List of u64) -> u64 =
      |    match ys:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t, ys)
      |""".stripMargin,
    "elements of the other list" ->
      """
      |rec fn go(xs: List of u64, ys: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(ys.filter((y) -> y > h), ys)
      |""".stripMargin,
    "an element grows" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |rec fn go(ts: List of T) -> u64 =
      |    match ts:
      |        List.Nil => 0
      |        List.Cons(t, r) => go(List.Cons(T.N(t, 0, T.L), r))
      |""".stripMargin,
    "a list that a fold makes longer" ->
      """
      |rec fn go(xs: List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(t.fold(t, (acc, x) -> List.Cons(x, acc)))
      |""".stripMargin,
    "an element that may stay" ->
      """
      |rec fn go(xs: List of List of u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => go(List.Cons(h.tail(), t))
      |""".stripMargin,
    "a `map` that the program writes" ->
      """
      |data Bx of A:
      |    E
      |    C(h: A, t: Bx of A)
      |
      |Bx satisfies Functor:
      |    rec fn map(f: A -> B) -> Bx of B =
      |        match self:
      |            Bx.E => Bx.E
      |            Bx.C(h, t) => Bx.C(f(h), Bx.C(f(h), t.map(f)))
      |
      |rec fn go(xs: Bx of u64) -> u64 =
      |    match xs:
      |        Bx.E => 0
      |        Bx.C(_, t) => go(t.map((x) -> x))
      |""".stripMargin,
    "the result of its own call, longer" ->
      """
      |rec fn f(xs: List of u64) -> List of u64 =
      |    match xs:
      |        List.Nil => List.Cons(1, List.Nil)
      |        List.Cons(h, t) => f(f(t))
      |""".stripMargin,
    "the list in a list" ->
      """
      |rec fn f(xs: List of T, n: u64) -> u64 =
      |    match xs:
      |        List.Nil => 0
      |        List.Cons(h, t) => f([xs], n)
      |""".stripMargin,
    "a tree put at the end of every branch" ->
      """
      |data T:
      |    L
      |    N(l: T, v: u64, r: T)
      |
      |fn graft(t: T, u: T) -> T = t.fold(() -> u, (l, v, r) -> T.N(l, v, r))
      |
      |rec fn go(t: T) -> u64 =
      |    match t:
      |        T.L => 0
      |        T.N(l, v, r) => go(graft(l, r))
      |""".stripMargin
  )

  private val generic = List(
    "down to 0" ->
      """
      |rec fn down(n: N is Integral + Ord) -> N with Overflow + Rounding = if n > 0: down(n - 1) else: n
      |""".stripMargin,
    "called by a generic function" ->
      """
      |rec fn up(i: N is Integral + Ord, n: N) -> N with Overflow + Rounding = if i < n: up(i + 1, n) else: i
      |
      |fn twice(a: M is Integral + Ord) -> M with Overflow + Rounding = up(a, a + 2)
      |
      |fn f(n: u8) -> u8 with Overflow + Rounding = twice(n)
      |""".stripMargin,
    "a bound outside the function" ->
      """
      |fn f(n: N is Integral + Ord) -> N with Overflow + Rounding =
      |    rec fn up(i: N) -> N with Overflow + Rounding = if i < n: up(i + 1) else: i
      |    up(0)
      |
      |fn g(n: u8) -> u8 with Overflow + Rounding = f(n)
      |""".stripMargin
  )

  private val genericOpen = List(
    "a function that other packages call" ->
      """
      |pub rec fn up(i: N is Integral + Ord, n: N) -> N with Overflow + Rounding = if i < n: up(i + 1, n) else: i
      |""".stripMargin,
    "it wraps at `u8`" ->
      """
      |rec fn up(i: N is Integral + Ord, n: N) -> N with Overflow + Rounding = if i < n: up(i.wrappingAdd(2), n) else: i
      |
      |fn f(n: u8) -> u8 with Overflow + Rounding = up(0, n)
      |""".stripMargin,
    "below 0 at `i64`" ->
      """
      |rec fn down(n: N is Integral + Ord) -> N with Overflow + Rounding = if n == 0: n else: down(n - 1)
      |
      |fn f(n: i64) -> i64 with Overflow + Rounding = down(n)
      |""".stripMargin
  )

  private val tested = List(
    "a smaller value, whatever it is" ->
      """
      |rec fn walk(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p < i: walk(p, next) else: i
      |""".stripMargin,
    "a greater value" ->
      """
      |rec fn walk(i: u64, next: u64 -> u64) -> u64 =
      |    let p = next(i)
      |    if i >= p: i else: walk(p, next)
      |""".stripMargin,
    "under another name" ->
      """
      |rec fn walk(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    let q = p
      |    if p < i: walk(q, next) else: i
      |""".stripMargin,
    "a field, and a counter beside it" ->
      """
      |data At:
      |    At(i: i64, k: u64)
      |
      |rec fn walk(s: At, next: i64 -> i64) -> i64 =
      |    let p = next(s.i)
      |    if p > s.i: walk(At.At(p, s.k), next)
      |    else if s.k > 0: walk(At.At(s.i, s.k - 1), next)
      |    else: s.i
      |""".stripMargin,
    "two functions" ->
      """
      |rec fn one(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p > i: two(p, next) else: i
      |
      |rec fn two(i: i64, next: i64 -> i64) -> i64 = one(i, next)
      |""".stripMargin
  )

  private val testedOpen = List(
    "it may stay" ->
      """
      |rec fn walk(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p <= i: walk(p, next) else: i
      |""".stripMargin,
    "both ways" ->
      """
      |rec fn walk(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p < i: walk(p, next) else if p > i: walk(p, next) else: i
      |""".stripMargin,
    "both ways, in two functions" ->
      """
      |rec fn one(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p > i: two(p, next) else: i
      |
      |rec fn two(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p < i: one(p, next) else: i
      |""".stripMargin,
    "another value of the same name" ->
      """
      |rec fn walk(i: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p < i:
      |        let p = next(p)
      |        walk(p, next)
      |    else: i
      |""".stripMargin,
    "less than another value" ->
      """
      |rec fn walk(i: i64, n: i64, next: i64 -> i64) -> i64 =
      |    let p = next(i)
      |    if p < n: walk(p, n, next) else: i
      |""".stripMargin,
    "no test, up to the end of the type" ->
      """
      |rec fn walk(i: i64) -> i64 with Overflow = walk(i + 1)
      |""".stripMargin
  )

  private val unfolds = List(
    "an array filled" ->
      """
      |data At:
      |    At(a: Array of u64, i: u64)
      |
      |fn f(a: Array of u64) -> List of u64 =
      |    List.unfold(At.At(a, 0), (s, build) ->
      |        if s.i < s.a.size(): List.Cons(s.i, build(At.At(s.a.set(s.i, 1), s.i + 1))) else: List.Nil)
      |""".stripMargin,
    "up to a bound" ->
      """
      |fn f(n: u64) -> List of u64 = List.unfold(0, (k, build) -> if k < n: List.Cons(k, build(k + 1)) else: List.Nil)
      |""".stripMargin,
    "two fields" ->
      """
      |data At:
      |    At(x: u64, y: u64)
      |
      |fn f(w: u64, h: u64) -> List of u64 =
      |    List.unfold(At.At(0, 0), (p, build) ->
      |        if p.y >= h: List.Nil
      |        else if p.x >= w: List.Cons(0, build(At.At(0, p.y + 1)))
      |        else: List.Cons(p.x, build(At.At(p.x + 1, p.y))))
      |""".stripMargin,
    "a list with elements left out" ->
      """
      |fn f(xs: List of u64) -> List of u64 = List.unfold(xs, (s, build) ->
      |    match s:
      |        List.Nil => List.Nil
      |        List.Cons(h, t) => List.Cons(h, build(t.filter((x) -> x != h))))
      |""".stripMargin,
    "up to the result of a function" ->
      """
      |fn count(xs: List of u64) -> u64 = xs.size()
      |
      |fn f(xs: List of u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= count(xs): List.Nil else: List.Cons(i, build(i + 1)))
      |""".stripMargin,
    "elements that a `match` binds" ->
      """
      |fn f(n: u64) -> List of u64 =
      |    List.unfold((0, n), (p, build) ->
      |        match p:
      |            (i, m) => if i < m: List.Cons(i, build((i + 1, m))) else: List.Nil)
      |""".stripMargin
  )

  private val unfoldsOpen = List(
    "the bound moves away" ->
      """
      |fn f(n: u64) -> List of u64 with Overflow =
      |    List.unfold((0, n), (p, build) ->
      |        match p:
      |            (i, m) => if i < m: List.Cons(i, build((i + 1, m + 2))) else: List.Nil)
      |""".stripMargin,
    "`build` under another name" ->
      """
      |fn f(n: u64) -> List of u64 = List.unfold(n, (k, build) ->
      |    let g = build
      |    if k == 0: List.Nil else: List.Cons(k, g(k)))
      |""".stripMargin,
    "a layer in a constructor's argument" ->
      """
      |fn f(n: u64) -> u64 = Nat.unfold(n, (k, build) -> if k == 0: Nat.Zero else: Nat.Succ(build(k))).fold(() -> 0, (r) -> r)
      |""".stripMargin,
    "a bound that an effect gives" ->
      """
      |effect Src:
      |    fn next() -> u64
      |
      |fn f() -> List of u64 with Src + Overflow = List.unfold(0, (i, build) -> if i < Src.next(): List.Cons(i, build(i + 1)) else: List.Nil)
      |""".stripMargin
  )

  private def all(sources: List[(String, String)], codes: DiagCode*): Unit =
    sources.foreach((why, src) =>
      assertEquals(compileCode(src).diagnostics.filter(_.isError).map(_.code).distinct, codes.toList, why)
    )

  test("sizes of results and fields of records are measures"):
    all(sizes)
    all(sizesOpen, DiagCode.T027)

  test("the weight of a value is a measure"):
    all(lists)
    all(listsOpen, DiagCode.T027)

  test("a generic function is judged at the types it is called with"):
    all(generic)
    all(genericOpen, DiagCode.T027)

  test("a next value that a test compares falls, or rises, in its type"):
    all(tested)
    all(testedOpen, DiagCode.T027)

  test("Rule 7.4.i: an `unfold` ends by the measures of a recursive function"):
    all(unfolds)
    all(unfoldsOpen, DiagCode.E080)

  test("Rule 7.4.i: the `unfold`s of the prelude end"):
    val items = Stdlib.prelude.filter { case f: Trees.FnDecl => !Unfolding.plainCall(f.name); case _ => true }
    val prelude = Trees.CompilationUnit(items, Span.NoSpan)
    assertEquals(Unfolding.revised(Unfolding.Choices(), prelude, TyperPhase.prelude).endless, Set.empty)
