import assert from "node:assert/strict";
import { chmod, mkdtemp, rm, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import { runWasiModule } from "../site/docs/js/wasi-runtime.js";
import { createPlaygroundServer } from "./server.mjs";

function encodeUleb128(n) {
  const out = [];
  do {
    let byte = n & 0x7f;
    n >>>= 7;
    if (n !== 0) byte |= 0x80;
    out.push(byte);
  } while (n !== 0);
  return out;
}

function section(id, payload) {
  return [id, ...encodeUleb128(payload.length), ...payload];
}

function str(s) {
  const bytes = [...Buffer.from(s, "utf8")];
  return [...encodeUleb128(bytes.length), ...bytes];
}

function vec(items) {
  return [...encodeUleb128(items.length), ...items.flat()];
}

function funcBody(bodyBytes) {
  const full = [0x00, ...bodyBytes, 0x0b];
  return [...encodeUleb128(full.length), ...full];
}

/**
 * Minimal valid wasm32-wasip1 module that:
 * - Imports `wasi_snapshot_preview1.fd_write` and `wasi_snapshot_preview1.proc_exit`
 * - Exports 1 page of linear memory (`memory`) with "Hi!\n" at offset 16 and an iovec {ptr=16, len=4} at offset 0
 * - Exports `_start`, which calls `fd_write(1, 0, 1, 8)` then `proc_exit(0)`
 */
function buildHelloWasm() {
  const types = section(1, vec([
    [0x60, 0x04, 0x7f, 0x7f, 0x7f, 0x7f, 0x01, 0x7f], // (i32,i32,i32,i32)->i32
    [0x60, 0x01, 0x7f, 0x00],                         // (i32)->()
    [0x60, 0x00, 0x00],                               // ()->()
  ]));
  const imports = section(2, vec([
    [...str("wasi_snapshot_preview1"), ...str("fd_write"), 0x00, 0x00],
    [...str("wasi_snapshot_preview1"), ...str("proc_exit"), 0x00, 0x01],
  ]));
  const funcs = section(3, vec([[0x02]]));
  const mems = section(5, vec([[0x00, 0x01]]));
  const exports = section(7, vec([
    [...str("memory"), 0x02, 0x00],
    [...str("_start"), 0x00, 0x02],
  ]));
  const code = section(10, vec([
    funcBody([
      0x41, 0x01, // fd = 1 (stdout)
      0x41, 0x00, // iovsPtr = 0
      0x41, 0x01, // iovsLen = 1
      0x41, 0x08, // nwrittenPtr = 8
      0x10, 0x00, // call fd_write
      0x1a,       // drop
      0x41, 0x00, // exit code = 0
      0x10, 0x01, // call proc_exit
    ]),
  ]));
  const data = section(11, vec([
    [0x00, 0x41, 0x00, 0x0b, 0x08, 0x10, 0x00, 0x00, 0x00, 0x04, 0x00, 0x00, 0x00],
    [0x00, 0x41, 0x10, 0x0b, ...str("Hi!\n")],
  ]));
  return Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...types, ...imports, ...funcs, ...mems, ...exports, ...code, ...data,
  ]);
}

/**
 * Minimal wasm module that recurses infinitely in `_start` and exports
 * `fixed_stack_overflow() -> i32` returning 102 (matching `fixed_rt.c`).
 */
function buildStackOverflowWasm() {
  const types = section(1, vec([
    [0x60, 0x00, 0x00],       // ()->()
    [0x60, 0x00, 0x01, 0x7f], // ()->i32
  ]));
  const funcs = section(3, vec([[0x00], [0x01]]));
  const mems = section(5, vec([[0x00, 0x01]]));
  const exports = section(7, vec([
    [...str("memory"), 0x02, 0x00],
    [...str("_start"), 0x00, 0x00],
    [...str("fixed_stack_overflow"), 0x00, 0x01],
  ]));
  const code = section(10, vec([
    funcBody([0x10, 0x00]),       // call _start recursively -> RangeError
    funcBody([0x41, 0xe6, 0x00]), // i32.const 102 (signed LEB128)
  ]));
  return Uint8Array.from([
    0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
    ...types, ...funcs, ...mems, ...exports, ...code,
  ]);
}

test("wasi-runtime executes a wasm32-wasip1 module and captures stdout & exit code", async () => {
  const result = await runWasiModule(buildHelloWasm());
  assert.equal(result.exitCode, 0);
  assert.equal(result.stdout, "Hi!\n");
  assert.equal(result.stderr, "");
});

test("wasi-runtime invokes fixed_stack_overflow on RangeError and returns status 102", async () => {
  const result = await runWasiModule(buildStackOverflowWasm());
  assert.equal(result.exitCode, 102);
});

async function createFakeCompilerDir() {
  const dir = await mkdtemp(path.join(os.tmpdir(), "fixed-fake-bin-"));
  const binPath = path.join(dir, "fixed");
  const helloB64 = Buffer.from(buildHelloWasm()).toString("base64");

  const script = `#!/usr/bin/env node
const fs = require("node:fs");
const args = process.argv.slice(2);
const srcPath = args.find((a) => a.endsWith(".fixed"));
const source = srcPath ? fs.readFileSync(srcPath, "utf8") : "";

if (source.includes("FAIL_EFFECT")) {
  process.stderr.write("main.fixed:2:5: error[E080]: effect Console is not declared by main\\n");
  process.exit(8);
}

if (args[0] === "ship") {
  const outIdx = args.indexOf("-o");
  const outPath = args[outIdx + 1];
  fs.writeFileSync(outPath, Buffer.from("${helloB64}", "base64"));
  process.stdout.write("proved 0, open 0\\n");
  process.exit(0);
}

if (args[0] === "compile" && args.includes("--explain-memory")) {
  process.stdout.write("main: 0 allocations, 0 copies\\n");
  process.exit(0);
}

process.stdout.write(JSON.stringify({ ok: true, proved: 1, open: 0 }) + "\\n");
process.exit(0);
`;
  await writeFile(binPath, script, "utf8");
  await chmod(binPath, 0o755);
  return { dir, binPath };
}

test("playground API compiles to WASM, checks, explains memory, and enforces security limits", async (t) => {
  const { dir, binPath } = await createFakeCompilerDir();
  t.after(() => rm(dir, { recursive: true, force: true }));

  const server = createPlaygroundServer({
    fixedBin: binPath,
    wasiSdkPath: "/opt/wasi-sdk",
    maxSourceBytes: 128,
    maxBodyBytes: 256,
    rateLimitMax: 10,
    allowedOrigins: ["https://fixed.constructive.dev"],
  });

  await new Promise((resolve) => server.listen(0, "127.0.0.1", resolve));
  t.after(() => new Promise((resolve) => server.close(resolve)));

  const { port } = server.address();
  const base = `http://127.0.0.1:${port}`;

  // 1. Health endpoint
  const health = await fetch(`${base}/health`).then((r) => r.json());
  assert.equal(health.ok, true);
  assert.equal(health.wasm, true);

  // 2. Compile -> returns valid WASM that runs in our WASI runtime!
  const compileResp = await fetch(`${base}/api/compile`, {
    method: "POST",
    headers: {
      "Content-Type": "application/json",
      Origin: "https://fixed.constructive.dev",
    },
    body: JSON.stringify({ source: 'fn main() -> () = ()' }),
  });
  assert.equal(compileResp.status, 200);
  assert.equal(compileResp.headers.get("access-control-allow-origin"), "https://fixed.constructive.dev");
  assert.equal(compileResp.headers.get("x-content-type-options"), "nosniff");
  const compiled = await compileResp.json();
  assert.equal(compiled.ok, true);
  const wasmBytes = Uint8Array.from(Buffer.from(compiled.wasm, "base64"));
  const ran = await runWasiModule(wasmBytes);
  assert.equal(ran.exitCode, 0);
  assert.equal(ran.stdout, "Hi!\n");

  // 3. Diagnostic error propagates cleanly
  const errData = await fetch(`${base}/api/compile`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ source: "FAIL_EFFECT" }),
  }).then((r) => r.json());
  assert.equal(errData.ok, false);
  assert.equal(errData.exitCode, 8);
  assert.match(errData.diagnostics, /error\[E080\]/);

  // 4. Check endpoint parses JSON verdicts
  const checkData = await fetch(`${base}/api/check`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ source: "fn main() -> () = ()" }),
  }).then((r) => r.json());
  assert.equal(checkData.ok, true);
  assert.equal(checkData.verdicts.proved, 1);

  // 5. Memory report endpoint
  const memData = await fetch(`${base}/api/memory`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ source: "fn main() -> () = ()" }),
  }).then((r) => r.json());
  assert.equal(memData.ok, true);
  assert.match(memData.report, /0 allocations/);

  // 6. Disallowed CORS origin gets no Access-Control-Allow-Origin
  const corsResp = await fetch(`${base}/health`, {
    headers: { Origin: "https://evil.example" },
  });
  assert.equal(corsResp.headers.get("access-control-allow-origin"), null);

  // 7. Oversized source rejected with 413
  const bigResp = await fetch(`${base}/api/check`, {
    method: "POST",
    headers: { "Content-Type": "application/json" },
    body: JSON.stringify({ source: "a".repeat(200) }),
  });
  assert.equal(bigResp.status, 413);
});
