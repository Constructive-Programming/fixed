#!/usr/bin/env node
/**
 * Stateless compile-to-WASM API for the Fixed browser Playground (Option A).
 *
 * Accepts untrusted Fixed source over HTTP, invokes the ahead-of-time `fixed`
 * compiler in an isolated temporary directory, and returns diagnostics + the
 * compiled `wasm32-wasip1` binary (base64). User code NEVER executes on the
 * server — the browser runs the returned `.wasm` locally inside a Web Worker.
 *
 * Zero external dependencies (Node 20+ built-ins only).
 */

import { execFile } from "node:child_process";
import { constants as fsConstants } from "node:fs";
import { access, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";

const DEFAULT_MAX_SOURCE_BYTES = 64 * 1024;
const DEFAULT_MAX_BODY_BYTES = 96 * 1024;
const DEFAULT_TIMEOUT_MS = 10_000;
const DEFAULT_MAX_CONCURRENT = 4;
const DEFAULT_RATE_LIMIT_MAX = 30;
const DEFAULT_RATE_LIMIT_WINDOW_MS = 60_000;
const DEFAULT_PROVER_STEPS = 100_000;

function isOriginAllowed(origin, allowedOrigins) {
  if (!origin) return false;
  if (allowedOrigins.includes(origin)) return true;
  try {
    const u = new URL(origin);
    if (u.protocol === "http:" && (u.hostname === "localhost" || u.hostname === "127.0.0.1")) {
      return true;
    }
  } catch {
    return false;
  }
  return false;
}

function getClientIp(req, trustProxy) {
  if (trustProxy) {
    const fwd = req.headers["x-forwarded-for"];
    if (typeof fwd === "string" && fwd.trim()) {
      return fwd.split(",")[0].trim();
    }
  }
  return req.socket?.remoteAddress || "unknown";
}

function createRateLimiter(maxRequests, windowMs) {
  const buckets = new Map();
  return function allow(key, now = Date.now()) {
    const cutoff = now - windowMs;
    const prev = buckets.get(key) || [];
    const fresh = prev.filter((ts) => ts > cutoff);
    if (fresh.length >= maxRequests) {
      buckets.set(key, fresh);
      return false;
    }
    fresh.push(now);
    buckets.set(key, fresh);
    // Keep memory bounded if many distinct IPs connect.
    if (buckets.size > 10_000) {
      for (const [k, list] of buckets) {
        if (list.length === 0 || list[list.length - 1] <= cutoff) buckets.delete(k);
      }
    }
    return true;
  };
}

function readJsonBody(req, maxBytes) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on("data", (chunk) => {
      size += chunk.length;
      if (size > maxBytes) {
        reject(Object.assign(new Error("Request body too large"), { statusCode: 413 }));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on("end", () => {
      try {
        const raw = Buffer.concat(chunks).toString("utf8");
        const parsed = JSON.parse(raw);
        if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
          reject(Object.assign(new Error("Expected a JSON object"), { statusCode: 400 }));
          return;
        }
        resolve(parsed);
      } catch {
        reject(Object.assign(new Error("Invalid JSON body"), { statusCode: 400 }));
      }
    });
    req.on("error", (err) => reject(err));
  });
}

function runCompiler(bin, args, { cwd, timeoutMs, env }) {
  return new Promise((resolve) => {
    const started = performance.now();
    execFile(
      bin,
      args,
      {
        cwd,
        env,
        timeout: timeoutMs,
        killSignal: "SIGKILL",
        maxBuffer: 2 * 1024 * 1024,
        windowsHide: true,
      },
      (err, stdout, stderr) => {
        const elapsedMs = Math.max(0, Math.round(performance.now() - started));
        if (!err) {
          resolve({ exitCode: 0, timedOut: false, stdout, stderr, elapsedMs });
          return;
        }
        const timedOut = Boolean(err.killed && err.signal === "SIGKILL");
        const exitCode = typeof err.code === "number" ? err.code : timedOut ? 124 : 1;
        resolve({ exitCode, timedOut, stdout: stdout || "", stderr: stderr || err.message, elapsedMs });
      }
    );
  });
}

function buildChildEnv({ wasiSdkPath, cacheHome }) {
  const env = {
    PATH: process.env.PATH || "/usr/local/bin:/usr/bin:/bin",
    HOME: os.tmpdir(),
    LANG: "C.UTF-8",
  };
  if (wasiSdkPath) env.WASI_SDK_PATH = wasiSdkPath;
  if (cacheHome) env.XDG_CACHE_HOME = cacheHome;
  return env;
}

export function createPlaygroundServer(options = {}) {
  const fixedBin = options.fixedBin || process.env.FIXED_BIN || path.resolve("target/native/fixed");
  const wasiSdkPath = options.wasiSdkPath ?? process.env.WASI_SDK_PATH ?? "";
  const cacheHome =
    options.cacheHome ?? process.env.XDG_CACHE_HOME ?? path.join(os.homedir(), ".cache");
  const maxSourceBytes = options.maxSourceBytes ?? DEFAULT_MAX_SOURCE_BYTES;
  const maxBodyBytes = options.maxBodyBytes ?? DEFAULT_MAX_BODY_BYTES;
  const timeoutMs = options.timeoutMs ?? DEFAULT_TIMEOUT_MS;
  const maxConcurrent = options.maxConcurrent ?? DEFAULT_MAX_CONCURRENT;
  const proverSteps = options.proverSteps ?? DEFAULT_PROVER_STEPS;
  const trustProxy = Boolean(options.trustProxy ?? process.env.TRUST_PROXY === "1");
  const allowedOrigins = (
    options.allowedOrigins ||
    (process.env.ALLOWED_ORIGINS
      ? process.env.ALLOWED_ORIGINS.split(",").map((s) => s.trim()).filter(Boolean)
      : ["https://fixed.constructive.dev"])
  );

  const allowRate = createRateLimiter(
    options.rateLimitMax ?? DEFAULT_RATE_LIMIT_MAX,
    options.rateLimitWindowMs ?? DEFAULT_RATE_LIMIT_WINDOW_MS
  );
  const childEnv = buildChildEnv({ wasiSdkPath, cacheHome });

  let inFlight = 0;

  function sendJson(res, status, payload, origin) {
    const body = JSON.stringify(payload);
    const headers = {
      "Content-Type": "application/json; charset=utf-8",
      "Content-Length": Buffer.byteLength(body),
      "Cache-Control": "no-store",
      "X-Content-Type-Options": "nosniff",
      "X-Frame-Options": "DENY",
    };
    if (origin && isOriginAllowed(origin, allowedOrigins)) {
      headers["Access-Control-Allow-Origin"] = origin;
      headers["Vary"] = "Origin";
    }
    res.writeHead(status, headers);
    res.end(body);
  }

  async function withIsolatedSource(source, fn) {
    const tmpDir = await mkdtemp(path.join(os.tmpdir(), "fixed-play-"));
    try {
      const srcPath = path.join(tmpDir, "main.fixed");
      await writeFile(srcPath, source, { encoding: "utf8", mode: 0o600 });
      return await fn(tmpDir, srcPath);
    } finally {
      await rm(tmpDir, { recursive: true, force: true }).catch(() => {});
    }
  }

  async function handleAction(action, source) {
    if (typeof source !== "string") {
      return { status: 400, payload: { ok: false, error: "'source' must be a string" } };
    }
    if (Buffer.byteLength(source, "utf8") > maxSourceBytes) {
      return {
        status: 413,
        payload: { ok: false, error: `Source exceeds ${maxSourceBytes} byte limit` },
      };
    }

    const commonFlags = ["--no-prop-cache", `--prover-steps=${proverSteps}`];

    return withIsolatedSource(source, async (tmpDir, srcPath) => {
      if (action === "check") {
        const res = await runCompiler(
          fixedBin,
          [...commonFlags, "--format", "json", srcPath],
          { cwd: tmpDir, timeoutMs, env: childEnv }
        );
        if (res.timedOut) {
          return { status: 504, payload: { ok: false, exitCode: 124, error: "Check timed out", compileMs: res.elapsedMs } };
        }
        let verdicts = res.stdout.trim();
        try {
          verdicts = verdicts ? JSON.parse(verdicts) : null;
        } catch {
          // Keep plain text fallback if stdout isn't JSON.
        }
        return {
          status: 200,
          payload: {
            ok: res.exitCode === 0,
            exitCode: res.exitCode,
            diagnostics: res.stderr.trim(),
            verdicts,
            compileMs: res.elapsedMs,
          },
        };
      }

      if (action === "memory") {
        const res = await runCompiler(
          fixedBin,
          ["compile", ...commonFlags, srcPath, "--explain-memory"],
          { cwd: tmpDir, timeoutMs, env: childEnv }
        );
        if (res.timedOut) {
          return { status: 504, payload: { ok: false, exitCode: 124, error: "Analysis timed out", compileMs: res.elapsedMs } };
        }
        return {
          status: 200,
          payload: {
            ok: res.exitCode === 0,
            exitCode: res.exitCode,
            report: res.stdout.trim(),
            diagnostics: res.stderr.trim(),
            compileMs: res.elapsedMs,
          },
        };
      }

      // action === "compile" -> wasm32-wasip1
      const wasmPath = path.join(tmpDir, "main.wasm");
      const res = await runCompiler(
        fixedBin,
        ["ship", ...commonFlags, "--target=wasm32-wasip1", srcPath, "-o", wasmPath],
        { cwd: tmpDir, timeoutMs, env: childEnv }
      );
      if (res.timedOut) {
        return { status: 504, payload: { ok: false, exitCode: 124, error: "Compilation timed out", compileMs: res.elapsedMs } };
      }
      if (res.exitCode !== 0) {
        return {
          status: 200,
          payload: {
            ok: false,
            exitCode: res.exitCode,
            diagnostics: res.stderr.trim(),
            summary: res.stdout.trim(),
            compileMs: res.elapsedMs,
          },
        };
      }

      const wasmBytes = await readFile(wasmPath);
      return {
        status: 200,
        payload: {
          ok: true,
          exitCode: 0,
          diagnostics: res.stderr.trim(),
          summary: res.stdout.trim(),
          compileMs: res.elapsedMs,
          wasm: wasmBytes.toString("base64"),
        },
      };
    });
  }

  return http.createServer(async (req, res) => {
    const origin = req.headers.origin || "";
    const url = new URL(req.url || "/", "http://localhost");

    if (req.method === "OPTIONS") {
      if (origin && isOriginAllowed(origin, allowedOrigins)) {
        res.writeHead(204, {
          "Access-Control-Allow-Origin": origin,
          "Access-Control-Allow-Methods": "GET, POST, OPTIONS",
          "Access-Control-Allow-Headers": "Content-Type",
          "Access-Control-Max-Age": "600",
          Vary: "Origin",
        });
      } else {
        res.writeHead(403);
      }
      res.end();
      return;
    }

    if (req.method === "GET" && url.pathname === "/health") {
      let compilerReady = false;
      try {
        await access(fixedBin, fsConstants.X_OK);
        compilerReady = true;
      } catch {
        compilerReady = false;
      }
      sendJson(
        res,
        200,
        {
          ok: compilerReady,
          wasm: Boolean(wasiSdkPath),
          inFlight,
          maxConcurrent,
        },
        origin
      );
      return;
    }

    const routes = {
      "/api/compile": "compile",
      "/api/check": "check",
      "/api/memory": "memory",
    };
    const action = req.method === "POST" ? routes[url.pathname] : null;
    if (!action) {
      sendJson(res, 404, { ok: false, error: "Not found" }, origin);
      return;
    }

    const clientIp = getClientIp(req, trustProxy);
    if (!allowRate(clientIp)) {
      sendJson(res, 429, { ok: false, error: "Rate limit exceeded; please slow down" }, origin);
      return;
    }

    if (inFlight >= maxConcurrent) {
      sendJson(res, 503, { ok: false, error: "Compile server busy; retry in a moment" }, origin);
      return;
    }

    inFlight += 1;
    try {
      const body = await readJsonBody(req, maxBodyBytes);
      const { status, payload } = await handleAction(action, body.source);
      sendJson(res, status, payload, origin);
    } catch (err) {
      const status = typeof err?.statusCode === "number" ? err.statusCode : 500;
      sendJson(res, status, { ok: false, error: err?.message || "Internal error" }, origin);
    } finally {
      inFlight -= 1;
    }
  });
}

// Start standalone when invoked directly (`node playground/server.mjs`).
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const port = Number(process.env.PORT || 8080);
  const host = process.env.HOST || "0.0.0.0";
  const server = createPlaygroundServer();
  server.listen(port, host, () => {
    console.log(`Fixed playground compile API listening on http://${host}:${port}`);
  });
}
