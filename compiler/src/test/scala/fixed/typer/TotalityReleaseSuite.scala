package fixed.typer

/** Rule 7.4.h.1: the cleanup a release's failures and the owners it builds run is part of the call graph, so a release
  * that can reach itself through them needs `Diverge` or is T027; a cleanup reaches only the releases its stored
  * components run, at their instantiations.
  */
class TotalityReleaseSuite extends munit.FunSuite:
  import TotalitySuite.{accepted, rejected}

  test("Rule 7.4.h.1: a release reaches the cleanup of the payloads its failures carry, and of the owners it builds"):
    val h = "use std.io.Console\n\ndata H:\n    H(n: u64)\n\n"

    /** A failure with a fresh `H`, on a branch that never runs, still starts a chain: `Diverge` or `T027`. */
    val fresh = h + "H satisfies Resource of (Console + Fail of H):\n    fn release =\n" +
      "        Console.printLine(self.n.show())\n        if self.n == 99:\n            Fail.fail(H.H(98))\n" +
      "        else:\n            ()\n"
    assertEquals(rejected(fresh).map(_.message), List("`H.release` calls itself"))
    accepted(fresh.replace("Fail of H)", "Fail of H + Diverge)"))

    /** Mutual: each release fails with the other's payload. */
    val k = "data K:\n    K(n: u64)\n\n"
    val mutual = h + k +
      "H satisfies Resource of (Fail of K):\n    fn release = Fail.fail(K.K(self.n))\n\n" +
      "K satisfies Resource of (Fail of H):\n    fn release = Fail.fail(H.H(self.n))\n"
    assertEquals(rejected(mutual).map(_.message), List("`H.release` and `K.release` call each other"))
    accepted(mutual.replace("(Fail of K)", "(Fail of K + Diverge)").replace("(Fail of H)", "(Fail of H + Diverge)"))

    /** Generic: the payload is the same data type at its own argument. */
    val generic = "data G of T:\n    G(n: u64, x: T)\n\n" +
      "G satisfies Resource of (Fail of G of T):\n    fn release = Fail.fail(G.G(self.n, self.x))\n"
    assertEquals(rejected(generic).map(_.message), List("`G.release` calls itself"))
    accepted(generic.replace("(Fail of G of T)", "(Fail of G of T + Diverge)"))

    /** Through a function that builds, and so cleans, a fresh `H`. */
    val spawning = h + "H satisfies Resource of Console:\n    fn release =\n        if self.n == 99:\n" +
      "            spawn()\n        else:\n            Console.printLine(self.n.show())\n\n" +
      "fn spawn() -> () with Console =\n    let x = H.H(1)\n    ()\n"
    assertEquals(rejected(spawning).map(_.message), List("`H.release` and `spawn` call each other"))
    accepted(spawning.replace("Resource of Console", "Resource of (Console + Diverge)")
      .replace("fn spawn() -> () with Console", "fn spawn() -> () with Console + Diverge"))

    /** A finite chain needs no `Diverge`; neither does a failure the release handles itself. */
    accepted(h + k + "H satisfies Resource of (Fail of K):\n    fn release = Fail.fail(K.K(self.n))\n\n" +
      "K satisfies Resource of Console:\n    fn release = Console.printLine(self.n.show())\n")
    accepted(h + k + "K satisfies Resource of Console:\n    fn release = Console.printLine(self.n.show())\n\n" +
      "H satisfies Resource of Console:\n    fn release =\n        handle Fail.fail(K.K(self.n)):\n" +
      "            Fail.fail(_) => Console.printLine(\"dropped\")\n")

  test("Rule 7.4.h.1: a cleanup reaches only the releases its stored components run, at their instantiations"):
    val h = "data H:\n    H(n: u64)\n\n"
    def failsWith(payload: String, decls: String) =
      decls + h + s"H satisfies Resource of (Fail of $payload):\n    fn release =\n        Fail.fail(make(self.n))\n" +
        s"fn make(n: u64) -> $payload = ${payload.takeWhile(_ != ' ')}.${payload.takeWhile(_ != ' ')}(n)\n"

    /** A type argument no field stores runs no cleanup. */
    accepted(failsWith("Phantom of H", "data Phantom of A:\n    Phantom(n: u64)\n\n"))

    /** A stored one runs its release: directly, nested, through a recursive type, and through a swap of parameters. */
    val box = "data Box of A:\n    Box(a: A)\n\n"
    val stored = h + box + "H satisfies Resource of (Fail of Box of H):\n    fn release = Fail.fail(Box.Box(H.H(1)))\n"
    assertEquals(rejected(stored).map(_.message), List("`H.release` calls itself"))
    val nested = h + box + "H satisfies Resource of (Fail of Box of Box of H):\n" +
      "    fn release = Fail.fail(Box.Box(Box.Box(H.H(1))))\n"
    assertEquals(rejected(nested).map(_.message), List("`H.release` calls itself"))
    val chain = "data Chain of A:\n    End\n    Link(a: A, rest: Chain of A)\n\n"
    val recursive = h + chain + "H satisfies Resource of (Fail of Chain of H):\n" +
      "    fn release = Fail.fail(Chain.Link(H.H(1), Chain.End))\n"
    assertEquals(rejected(recursive).map(_.message), List("`H.release` calls itself"))
    val swap = "data Swap of (A, B):\n    Swap(b: B, rest: Swap of (B, A))\n    Stop\n\n"
    val k = "data K:\n    K(n: u64)\n\nK satisfies Resource of ():\n    fn release = ()\n\n"

    /** `Swap of (K, H)` stores `H` directly and `K` one level down: `H` is reached through the swap. */
    val swapped = h + k + swap + "H satisfies Resource of (Fail of Swap of (K, H)):\n" +
      "    fn release = Fail.fail(Swap.Stop)\n"
    assertEquals(rejected(swapped).map(_.message), List("`H.release` calls itself"))

    /** Swapped the other way, only `K` is stored: no chain. */
    val flip = "data Flip of (A, B):\n    Flip(b: B)\n\n"
    accepted(h + k + flip + "H satisfies Resource of (Fail of Flip of (H, K)):\n" +
      "    fn release = Fail.fail(Flip.Flip(K.K(1)))\n")

    /** A recursive type whose stored components never hold the argument stays acyclic. */
    val skip = "data Skip of A:\n    Skip(n: u64, next: Skip of A)\n    Done\n\n"
    accepted(h + skip + "H satisfies Resource of (Fail of Skip of H):\n    fn release = Fail.fail(Skip.Done)\n")

    /** A growing (non-uniform) type terminates, and still sees the stored release. */
    val grow = "data Grow of A:\n    Grow(a: A, next: Grow of Box of A)\n    Bottom\n\n"
    val growing = h + box + grow + "H satisfies Resource of (Fail of Grow of H):\n" +
      "    fn release = Fail.fail(Grow.Bottom)\n"
    assertEquals(rejected(growing).map(_.message), List("`H.release` calls itself"))

    /** A generic release's open payload follows the type its instantiation gives: `G of K` ends at `K`, `G of H`
      * fails back into `H`.
      */
    val g = "data G of T:\n    G(x: T)\n\nG satisfies Resource of (Fail of T):\n    fn release = Fail.fail(self.x)\n\n"
    accepted(k + g + "fn useK() -> () with Fail of K =\n    let _g = G.G(K.K(1))\n    ()\n")
    val viaG = g + h + "H satisfies Resource of (Fail of G of H):\n    fn release = Fail.fail(G.G(H.H(1)))\n"
    assertEquals(rejected(viaG).map(_.message), List("`G.release` and `H.release` call each other"))
