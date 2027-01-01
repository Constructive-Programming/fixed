/* Interactive browser Playground for Fixed (Option A: thin compile API + local WASI Web Worker). */

const EXAMPLES = {
  hello: `use std.io.Console

fn main() -> () with Console =
    Console.printLine("Hello, Fixed!")
`,

  capabilities: `use std.io.Console

fn total(numbers: is Folding of (Number is Numeric)) -> Number with Arithmetic =
    numbers.fold(0, (sum, number) -> sum + number)

fn main() -> () with Console + Arithmetic =
    Console.printLine(total([3, 4, 5]).show())
    Console.printLine(total([0.5, 0.25]).show())
`,

  proofs: `data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fn couple(front: Train, back: Train) -> Train =
    front.fold(() -> back, (class, coupled) -> Train.Wagon(class, coupled))

// Try fixing this law (or checking what counterexample the prover finds):
prop swap: forall (front: Train, back: Train) -> couple(front, back) == couple(back, front)
`,

  effects: `use std.io.Console

fn board(passengers: Number is Ord, seats: Number) -> Number with Fail of String =
    if passengers <= seats: passengers else: Fail.fail("a train is full")

fn main() -> () with Console =
    handle Console.printLine([80, 110].map((p) -> board(p, 120)).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
    handle Console.printLine([80, 200].map((p) -> board(p, 120)).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
`,

  checks: `use std.io.Console

fn main() -> () with Console =
    let trains = [4, 0, 3]
    // The prover sees wagons != 0 in the else branch, so DivideByZero disappears:
    let each = trains.map((wagons) -> if wagons == 0: 0 else: 120 / wagons)
    Console.printLine(each.show())
`,

  trees: `use std.io.Console

data Tree of Value:
    Leaf
    Node(left: Tree of Value, value: Value, right: Tree of Value)

fn main() -> () with Console + Overflow =
    let tree = Tree.unfold(2, (level, build) ->
        if level <= 0: Tree.Leaf
        else: Tree.Node(build(level - 1), level, build(level - 1))
    )
    let sum = tree.fold(() -> 0, (left, value, right) -> left + value + right)
    Console.printLine(tree.show())
    Console.printLine(sum.show())
    Console.printLine((tree == tree.map((value) -> value)).show())
`,

  "effect-error": `use std.io.Console

// Remove "with Console" below or add it back to see effect checking in action:
fn main() -> () =
    Console.printLine("Try adding 'with Console' to main!")
`,
};

const KEYWORDS = new Set([
  "if", "else", "match", "handle", "let", "resume", "return",
  "forall", "suchThat", "implies", "is", "of", "with", "as", "extends",
  "in", "mod", "par", "impossible", "unreachable",
  "fn", "cap", "data", "codata", "effect", "type", "prop", "satisfies",
  "use", "using", "pub", "linear", "affine", "multishot", "fip",
  "rec", "assume", "strict", "singular", "consume", "true", "false",
]);

const PRIM_TYPES = new Set([
  "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64",
  "bool", "char", "Self", "self", "Part",
]);

const TOKEN_RE =
  /(\/\/[^\n]*)|(\b[a-z_][A-Za-z0-9_]*"(?:\\.|[^"\\\n])*"|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])')|(\b\d[\d_]*(?:\.\d[\d_]*(?:[eE][+-]?\d+)?)?\b)|(\b[A-Za-z_][A-Za-z0-9_]*\b)/g;

const WASM_TIMEOUT_MS = 5000;

function escapeHtml(str) {
  return str
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;");
}

function highlightFixed(source) {
  let out = "";
  let last = 0;
  TOKEN_RE.lastIndex = 0;
  let match;
  while ((match = TOKEN_RE.exec(source)) !== null) {
    if (match.index > last) out += escapeHtml(source.slice(last, match.index));
    const [text, comment, strLit, numLit, ident] = match;
    if (comment) {
      out += `<span class="fx-tok-com">${escapeHtml(comment)}</span>`;
    } else if (strLit) {
      out += `<span class="fx-tok-str">${escapeHtml(strLit)}</span>`;
    } else if (numLit) {
      out += `<span class="fx-tok-num">${escapeHtml(numLit)}</span>`;
    } else if (ident) {
      if (KEYWORDS.has(ident)) {
        out += `<span class="fx-tok-kw">${escapeHtml(ident)}</span>`;
      } else if (PRIM_TYPES.has(ident) || /^[A-Z]/.test(ident)) {
        out += `<span class="fx-tok-type">${escapeHtml(ident)}</span>`;
      } else {
        out += escapeHtml(ident);
      }
    }
    last = match.index + text.length;
  }
  if (last < source.length) out += escapeHtml(source.slice(last));
  // Ensure trailing newline stays visible in the <pre> layer so scrolling stays aligned.
  if (source.endsWith("\n")) out += " ";
  return out;
}

function resolveApiBase(shell) {
  const params = new URLSearchParams(window.location.search);
  const queryApi = params.get("api");
  if (queryApi) {
    try {
      const parsed = new URL(queryApi);
      const isLocal = parsed.hostname === "localhost" || parsed.hostname === "127.0.0.1";
      if (parsed.protocol === "https:" || (parsed.protocol === "http:" && isLocal)) {
        return parsed.origin + parsed.pathname.replace(/\/+$/, "");
      }
    } catch {
      // Ignore malformed query overrides.
    }
  }
  if (typeof window.FIXED_PLAYGROUND_API === "string" && window.FIXED_PLAYGROUND_API) {
    return window.FIXED_PLAYGROUND_API.replace(/\/+$/, "");
  }
  return (shell.dataset.api || "").replace(/\/+$/, "");
}

function decodeBase64Bytes(b64) {
  const binary = atob(b64);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) bytes[i] = binary.charCodeAt(i);
  return bytes;
}

function encodeShareCode(source) {
  const bytes = new TextEncoder().encode(source);
  let binary = "";
  for (let i = 0; i < bytes.length; i++) binary += String.fromCharCode(bytes[i]);
  return btoa(binary).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
}

function decodeShareCode(encoded) {
  const padded = encoded.replaceAll("-", "+").replaceAll("_", "/");
  const binary = atob(padded);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) bytes[i] = binary.charCodeAt(i);
  return new TextDecoder().decode(bytes);
}

function initPlayground() {
  const shell = document.getElementById("fx-playground");
  if (!shell) return;

  const editor = document.getElementById("fx-play-editor");
  const highlightCode = document.getElementById("fx-play-highlight-code");
  const highlightPre = highlightCode.parentElement;
  const stdinEl = document.getElementById("fx-play-stdin");
  const examplesEl = document.getElementById("fx-play-examples");
  const runBtn = document.getElementById("fx-play-run");
  const checkBtn = document.getElementById("fx-play-check");
  const memoryBtn = document.getElementById("fx-play-memory");
  const stopBtn = document.getElementById("fx-play-stop");
  const shareBtn = document.getElementById("fx-play-share");
  const outputEl = document.getElementById("fx-play-output");
  const diagEl = document.getElementById("fx-play-diagnostics");
  const memEl = document.getElementById("fx-play-memory-out");
  const badgeEl = document.getElementById("fx-play-badge");
  const metaEl = document.getElementById("fx-play-meta");
  const outTabs = shell.querySelectorAll("[data-out-tab]");

  const apiBase = resolveApiBase(shell);
  let activeWorker = null;
  let activeTimeout = null;

  function setStatus(text, kind = "") {
    badgeEl.textContent = text;
    badgeEl.classList.remove("is-ok", "is-err");
    if (kind === "ok") badgeEl.classList.add("is-ok");
    if (kind === "err") badgeEl.classList.add("is-err");
  }

  function setBusy(busy, canStop = false) {
    runBtn.disabled = busy;
    checkBtn.disabled = busy;
    memoryBtn.disabled = busy;
    stopBtn.hidden = !canStop;
  }

  function showOutTab(name) {
    outTabs.forEach((btn) => {
      const active = btn.dataset.outTab === name;
      btn.classList.toggle("is-active", active);
      btn.setAttribute("aria-selected", active ? "true" : "false");
    });
    outputEl.hidden = name !== "output";
    diagEl.hidden = name !== "diagnostics";
    memEl.hidden = name !== "memory";
  }

  outTabs.forEach((btn) => {
    btn.addEventListener("click", () => showOutTab(btn.dataset.outTab));
  });

  function syncHighlight() {
    highlightCode.innerHTML = highlightFixed(editor.value);
    highlightPre.scrollTop = editor.scrollTop;
    highlightPre.scrollLeft = editor.scrollLeft;
  }

  function loadCode(code) {
    editor.value = code;
    syncHighlight();
  }

  // Load initial code from URL hash (#code=... or #example=...), else Hello World.
  const hash = window.location.hash.replace(/^#/, "");
  const hashParams = new URLSearchParams(hash);
  if (hashParams.has("code")) {
    try {
      loadCode(decodeShareCode(hashParams.get("code")));
    } catch {
      loadCode(EXAMPLES.hello);
    }
  } else if (hashParams.has("example") && Object.hasOwn(EXAMPLES, hashParams.get("example"))) {
    const key = hashParams.get("example");
    examplesEl.value = key;
    loadCode(EXAMPLES[key]);
  } else {
    loadCode(EXAMPLES.hello);
  }

  editor.addEventListener("input", syncHighlight);
  editor.addEventListener("scroll", () => {
    highlightPre.scrollTop = editor.scrollTop;
    highlightPre.scrollLeft = editor.scrollLeft;
  });

  editor.addEventListener("keydown", (event) => {
    if ((event.ctrlKey || event.metaKey) && event.key === "Enter") {
      event.preventDefault();
      handleRun();
      return;
    }
    if (event.key === "Tab") {
      event.preventDefault();
      const start = editor.selectionStart;
      const end = editor.selectionEnd;
      editor.value = editor.value.slice(0, start) + "    " + editor.value.slice(end);
      editor.selectionStart = editor.selectionEnd = start + 4;
      syncHighlight();
    }
  });

  examplesEl.addEventListener("change", () => {
    const key = examplesEl.value;
    if (Object.hasOwn(EXAMPLES, key)) {
      loadCode(EXAMPLES[key]);
      window.history.replaceState(null, "", `#example=${encodeURIComponent(key)}`);
    }
  });

  shareBtn.addEventListener("click", async () => {
    const encoded = encodeShareCode(editor.value);
    const url = `${window.location.origin}${window.location.pathname}#code=${encoded}`;
    window.history.replaceState(null, "", `#code=${encoded}`);
    if (navigator.clipboard) {
      await navigator.clipboard.writeText(url);
      const prev = shareBtn.textContent;
      shareBtn.textContent = "Link copied!";
      setTimeout(() => {
        shareBtn.textContent = prev;
      }, 1500);
    }
  });

  function stopWorker(reason) {
    if (activeTimeout !== null) {
      clearTimeout(activeTimeout);
      activeTimeout = null;
    }
    if (activeWorker) {
      activeWorker.terminate();
      activeWorker = null;
      if (reason) {
        outputEl.textContent += (outputEl.textContent ? "\n" : "") + reason;
      }
      setBusy(false, false);
    }
  }

  stopBtn.addEventListener("click", () => {
    stopWorker("[execution stopped by user]");
    setStatus("Stopped", "err");
  });

  async function callApi(path, payload) {
    let response;
    try {
      response = await fetch(`${apiBase}${path}`, {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });
    } catch {
      throw new Error(
        `Could not reach the Fixed compile API at ${apiBase}.\n\n` +
          `To run it locally from a Fixed checkout:\n` +
          `  node playground/server.mjs\n` +
          `Then open this page with ?api=http://localhost:8080`
      );
    }
    const data = await response.json().catch(() => ({}));
    if (!response.ok && typeof data.exitCode !== "number") {
      throw new Error(data.error || `Compile service returned HTTP ${response.status}`);
    }
    return data;
  }

  function runWasmInWorker(wasmBytes, compileMs) {
    stopWorker();
    const workerUrl = new URL("./wasi-worker.js", import.meta.url);
    const worker = new Worker(workerUrl, { type: "module" });
    activeWorker = worker;
    setBusy(true, true);
    setStatus("Running WebAssembly locally...", "");
    outputEl.textContent = "";

    activeTimeout = setTimeout(() => {
      stopWorker(`[timed out after ${WASM_TIMEOUT_MS / 1000}s]`);
      setStatus("Timed out", "err");
    }, WASM_TIMEOUT_MS);

    worker.addEventListener("message", (event) => {
      const msg = event.data;
      if (msg.type === "stdout" || msg.type === "stderr") {
        outputEl.textContent += msg.chunk;
      } else if (msg.type === "done") {
        stopWorker();
        if (!outputEl.textContent) {
          outputEl.textContent = `(program exited with status ${msg.exitCode}, no output)`;
        }
        setStatus(
          msg.exitCode === 0 ? "Ran cleanly" : `Exited with code ${msg.exitCode}`,
          msg.exitCode === 0 ? "ok" : "err"
        );
        metaEl.textContent = `Compiled in ${compileMs} ms · Executed locally in ${msg.durationMs} ms (wasm32-wasip1)`;
      } else if (msg.type === "error") {
        stopWorker();
        outputEl.textContent += `\n[runtime error] ${msg.message}`;
        setStatus("Runtime error", "err");
      }
    });

    worker.addEventListener("error", (event) => {
      stopWorker();
      outputEl.textContent += `\n[worker error] ${event.message}`;
      setStatus("Worker error", "err");
    });

    // Transfer the ArrayBuffer zero-copy to the Web Worker.
    worker.postMessage({ wasmBytes, stdin: stdinEl.value }, [wasmBytes.buffer]);
  }

  async function handleRun() {
    stopWorker();
    setBusy(true, false);
    setStatus("Compiling to wasm32-wasip1...", "");
    showOutTab("output");
    outputEl.textContent = "Compiling...";
    diagEl.textContent = "";

    try {
      const result = await callApi("/api/compile", { source: editor.value });
      diagEl.textContent =
        [result.diagnostics, result.summary].filter(Boolean).join("\n") || "No diagnostics.";

      if (!result.ok || !result.wasm) {
        outputEl.textContent = result.diagnostics || result.error || "Compilation failed.";
        showOutTab("diagnostics");
        setStatus(`Compile error (exit ${result.exitCode ?? 1})`, "err");
        metaEl.textContent = `Checked in ${result.compileMs ?? "?"} ms`;
        setBusy(false, false);
        return;
      }

      const wasmBytes = decodeBase64Bytes(result.wasm);
      runWasmInWorker(wasmBytes, result.compileMs ?? "?");
    } catch (err) {
      outputEl.textContent = err instanceof Error ? err.message : String(err);
      setStatus("API unavailable", "err");
      setBusy(false, false);
    }
  }

  async function handleCheck() {
    stopWorker();
    setBusy(true, false);
    setStatus("Checking types, effects, and proofs...", "");
    showOutTab("diagnostics");
    diagEl.textContent = "Checking...";

    try {
      const result = await callApi("/api/check", { source: editor.value });
      const parts = [];
      if (result.diagnostics) parts.push(result.diagnostics);
      if (result.verdicts) {
        parts.push(
          typeof result.verdicts === "string"
            ? result.verdicts
            : JSON.stringify(result.verdicts, null, 2)
        );
      }
      diagEl.textContent = parts.join("\n\n") || "No diagnostics.";
      setStatus(
        result.ok ? "Check passed" : `Check failed (exit ${result.exitCode ?? 1})`,
        result.ok ? "ok" : "err"
      );
      metaEl.textContent = `Checked in ${result.compileMs ?? "?"} ms`;
    } catch (err) {
      diagEl.textContent = err instanceof Error ? err.message : String(err);
      setStatus("API unavailable", "err");
    } finally {
      setBusy(false, false);
    }
  }

  async function handleMemory() {
    stopWorker();
    setBusy(true, false);
    setStatus("Generating --explain-memory report...", "");
    showOutTab("memory");
    memEl.textContent = "Analyzing memory & parallelism...";

    try {
      const result = await callApi("/api/memory", { source: editor.value });
      memEl.textContent = result.report || result.diagnostics || "No report returned.";
      if (result.diagnostics) diagEl.textContent = result.diagnostics;
      setStatus(
        result.ok ? "Memory report ready" : `Analysis failed (exit ${result.exitCode ?? 1})`,
        result.ok ? "ok" : "err"
      );
      metaEl.textContent = `Analyzed in ${result.compileMs ?? "?"} ms`;
    } catch (err) {
      memEl.textContent = err instanceof Error ? err.message : String(err);
      setStatus("API unavailable", "err");
    } finally {
      setBusy(false, false);
    }
  }

  runBtn.addEventListener("click", handleRun);
  checkBtn.addEventListener("click", handleCheck);
  memoryBtn.addEventListener("click", handleMemory);
}

initPlayground();
