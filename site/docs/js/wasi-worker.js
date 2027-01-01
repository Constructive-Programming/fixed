/* Dedicated Web Worker that executes a Fixed `wasm32-wasip1` binary locally. */
import { runWasiModule } from "./wasi-runtime.js";

self.addEventListener("message", async (event) => {
  const { wasmBytes, stdin = "" } = event.data || {};
  try {
    const result = await runWasiModule(wasmBytes, {
      stdin,
      onStdout(chunk) {
        self.postMessage({ type: "stdout", chunk });
      },
      onStderr(chunk) {
        self.postMessage({ type: "stderr", chunk });
      },
    });
    self.postMessage({ type: "done", ...result });
  } catch (err) {
    self.postMessage({
      type: "error",
      message: err instanceof Error ? err.message : String(err),
    });
  }
});
