{%
laika.excludeFromNavigation = false
%}

# Playground

Write Fixed code, compile it to WebAssembly (`wasm32-wasip1`), and execute it
directly inside your browser's WebAssembly sandbox.

<div class="fx-play-shell" id="fx-playground" data-api="https://play.fixed.constructive.dev">
  <div class="fx-play-toolbar">
    <div class="fx-play-group">
      <label for="fx-play-examples" class="sr-only">Example</label>
      <select id="fx-play-examples" class="fx-play-select" aria-label="Load an example program">
        <option value="hello">Hello, Fixed!</option>
        <option value="capabilities">Capabilities (Folding + Numeric)</option>
        <option value="proofs">Proved Law &amp; Counterexample</option>
        <option value="effects">Algebraic Effects (Fail)</option>
        <option value="checks">Zero-Cost DivideByZero Proof</option>
        <option value="trees">Derived Tree Unfold &amp; Fold</option>
        <option value="effect-error">Effect Safety (Try Breaking It)</option>
      </select>
      <button type="button" id="fx-play-share" class="fx-play-btn">Share</button>
    </div>
    <div class="fx-play-group">
      <button type="button" id="fx-play-check" class="fx-play-btn" title="Type-check and prove laws without compiling">Check</button>
      <button type="button" id="fx-play-memory" class="fx-play-btn" title="Inspect allocations, reuse, and parallelism">Memory</button>
      <button type="button" id="fx-play-run" class="fx-play-btn fx-play-btn-run" title="Compile to WebAssembly and run locally (Ctrl+Enter)">Run (WASM)</button>
      <button type="button" id="fx-play-stop" class="fx-play-btn" hidden>Stop</button>
    </div>
  </div>

  <div class="fx-play-panes">
    <div class="fx-play-editor-wrap">
      <div class="fx-play-editor-stage">
        <pre class="fx-play-highlight" aria-hidden="true"><code id="fx-play-highlight-code"></code></pre>
        <textarea
          id="fx-play-editor"
          class="fx-play-textarea"
          spellcheck="false"
          autocapitalize="off"
          autocomplete="off"
          autocorrect="off"
          aria-label="Fixed source code editor"
        ></textarea>
      </div>
      <details class="fx-play-stdin">
        <summary>Standard input (stdin)</summary>
        <textarea id="fx-play-stdin" rows="3" placeholder="Optional input lines for Console.readLine()"></textarea>
      </details>
    </div>

    <div class="fx-play-output-wrap">
      <div class="fx-play-out-tabs" role="tablist" aria-label="Playground output views">
        <button type="button" class="fx-play-out-tab is-active" role="tab" aria-selected="true" data-out-tab="output">Output</button>
        <button type="button" class="fx-play-out-tab" role="tab" aria-selected="false" data-out-tab="diagnostics">Diagnostics &amp; Proofs</button>
        <button type="button" class="fx-play-out-tab" role="tab" aria-selected="false" data-out-tab="memory">Memory Report</button>
      </div>
      <pre id="fx-play-output" class="fx-play-console" aria-live="polite">Click "Run (WASM)" or press Ctrl+Enter to compile and run.</pre>
      <pre id="fx-play-diagnostics" class="fx-play-console" hidden></pre>
      <pre id="fx-play-memory-out" class="fx-play-console" hidden></pre>
    </div>
  </div>

  <div class="fx-play-status">
    <span id="fx-play-badge" class="fx-play-badge">Ready</span>
    <span id="fx-play-meta">Target: wasm32-wasip1 &middot; Executes locally in a Web Worker</span>
  </div>
</div>

## How it works

1. Your source code is sent to the stateless Fixed compile service, which runs
   the native-image compiler with `--no-prop-cache --target=wasm32-wasip1` and
   returns compiler diagnostics plus the compiled `.wasm` module.
2. **Nothing executes on the server.** Your browser instantiates the returned
   WebAssembly module inside an isolated Web Worker with a minimal WASI
   (`wasi_snapshot_preview1`) shim and a 5-second execution limit.
3. Want to point this page at a local compile server while developing? Run
   `node playground/server.mjs` from a checkout and open
   `playground.html?api=http://localhost:8080`. See
   [`playground/README.md`](https://github.com/Constructive-Programming/fixed/blob/main/playground/README.md)
   for setup and deployment details.

Want native speed, multi-core parallelism, or GPU compilation? Install the
compiler locally in [Getting started](getting-started.md).

<script type="module" src="js/playground.js"></script>
