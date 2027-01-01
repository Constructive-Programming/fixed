{%
laika.excludeFromNavigation = false
%}

# Getting started

Go from zero to a native Fixed binary in under a minute — or skip installing
anything and run your first program in the [browser playground](playground.md).

## 1. Install the compiler

Download the latest prebuilt compiler binary from
[GitHub Releases](https://github.com/Constructive-Programming/fixed/releases):

```sh
curl -fsSL https://fixed.constructive.dev/install.sh | sh
```

The installer verifies the release checksum and installs `fixed` into
`~/.local/bin` (override with `FIXED_INSTALL_DIR=/your/prefix`). It is a
self-contained ahead-of-time native binary — **no JVM or sbt required**.

Verify the installation:

```sh
fixed --help
```

> **Note:** Checking, type-checking, effect inference and property proving
> (`fixed file.fixed`) work with no extra tools. Building a native executable
> (`fixed ship`) requires `clang` on `PATH` (for example `apt install clang` on
> Debian/Ubuntu, or `xcode-select --install` on macOS).

<details>
<summary>Manual download, pinning a version, or building from source</summary>
<p>Pin a specific release tag:</p>
<pre class="keep-together"><code class="nohighlight">FIXED_VERSION=v0.0.1 curl -fsSL https://fixed.constructive.dev/install.sh | sh</code></pre>
<p>Or download a tarball directly from the <a href="https://github.com/Constructive-Programming/fixed/releases">GitHub Releases page</a>, verify its <code>.sha256</code> file, and place <code>fixed</code> on your <code>PATH</code>.</p>
<p>Want to hack on the compiler itself or build on an unlisted platform? See <a href="contributing.html">Contributing</a>.</p>
</details>

## 2. Write Hello World

Create a file named `hello.fixed`:

```fixed
use std.io.Console

fn main() -> () with Console =
    Console.printLine("Hello, Fixed!")
```

## 3. Check, build and run

Type-check and verify effects (takes ~50 ms):

```sh
fixed hello.fixed
```

Compile to a native executable and run it:

```sh
fixed ship hello.fixed -o hello
./hello
```

```text
Hello, Fixed!
```

## See what Fixed catches at compile time

`with Console` is not decoration: `Console.printLine` performs the `Console`
effect, and `main` must declare it. Remove `with Console` from `hello.fixed`
and run `fixed hello.fixed` again:

```text
hello.fixed:4:5: error[E080]: effect Console is not declared by main
```

The exit code is `8` (the error class for effect errors; `0` means no errors,
`4` parse, `6` type — see [Reports](reports.md)).

Want to see what the compiler decided about allocations, in-place reuse and
parallelism?

```sh
fixed compile hello.fixed --explain-memory
```

## Next steps

- **[Try the Playground](playground.md)** — edit and run Fixed programs compiled to WebAssembly in your browser.
- **[Take the Tour](tour.md)** — 10-minute walkthrough of capabilities, proved laws, algebraic effects, and zero-GC memory.
- **[Set up your editor](editors.md)** — syntax highlighting for VS Code, Zed, Tree-sitter, and more.
- **[Cookbook](cookbook/README.md)** — practical recipes for JSON, error handling, state machines, and properties.
- **[Runtime and parallelism](compiler/runtime.md)** & **[Compilation targets](compiler/compilation-targets.md)** — `--dev`, `--stats`, WebAssembly (WASI), and AMD GPU builds.
- **[Contributing](contributing.md)** — build the compiler from source and run the test suite.
