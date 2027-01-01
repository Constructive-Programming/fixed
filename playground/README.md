# Fixed Playground Backend (Option A)

Stateless compile-to-WebAssembly HTTP service powering
[`site/docs/playground.md`](../site/docs/playground.md).

## Architecture

1. The browser sends Fixed source code to `POST /api/compile`.
2. This service runs the prebuilt GraalVM `fixed` compiler (`~50 ms` startup)
   with `--no-prop-cache --target=wasm32-wasip1` in an isolated temporary
   directory and returns diagnostics plus the compiled `.wasm` binary (base64).
3. **Nothing compiled from user input ever executes on the server.** The
   browser instantiates and runs the `.wasm` module locally inside a dedicated
   Web Worker (`site/docs/js/wasi-worker.js` + `wasi-runtime.js`) with a
   5-second timeout and 1 MiB output cap.

## Local development

Prerequisites:

- Node.js 20+
- A compiled `fixed` binary (`sbt nativeImage` writes `target/native/fixed`, or
  `sbt launcher` writes `target/fixed`)
- `wasi-sdk` installed (for `/api/compile`; `/api/check` and `/api/memory` work
  without it)

Start the compile API:

```sh
FIXED_BIN=./target/native/fixed \
WASI_SDK_PATH=/opt/wasi-sdk \
node playground/server.mjs
```

Preview the docs site (`sbt docs/tlSitePreview`) and open:

```text
http://localhost:4242/playground.html?api=http://localhost:8080
```

## Endpoints

| Method & Path | Purpose |
|---|---|
| `GET /health` | Liveness check (`{ ok, wasm, inFlight, maxConcurrent }`) |
| `POST /api/compile` | `fixed ship --no-prop-cache --target=wasm32-wasip1` → diagnostics + base64 `.wasm` |
| `POST /api/check` | `fixed --no-prop-cache --format json` → diagnostics + proof verdicts |
| `POST /api/memory` | `fixed compile --no-prop-cache --explain-memory` → memory & parallelism report |

## Environment variables

| Variable | Default | Description |
|---|---|---|
| `PORT` | `8080` | HTTP listen port |
| `HOST` | `0.0.0.0` | HTTP bind address |
| `FIXED_BIN` | `target/native/fixed` | Path to `fixed` executable |
| `WASI_SDK_PATH` | *(unset)* | Path to `wasi-sdk` root |
| `XDG_CACHE_HOME` | `~/.cache` | Directory caching precompiled WASI runtime bitcode |
| `ALLOWED_ORIGINS` | `https://fixed.constructive.dev` | Comma-separated CORS allowlist (`localhost`/`127.0.0.1` always allowed) |
| `TRUST_PROXY` | `0` | Set to `1` behind a reverse proxy to rate-limit by `X-Forwarded-For` |

## Container deployment

```sh
sbt nativeImage
docker build -f playground/Dockerfile -t fixed-playground .
docker run --rm -p 8080:8080 fixed-playground
```

The container runs as a non-root `playground` user and pre-warms the WASI
runtime bitcode cache at build time.

## Tests

```sh
node --test playground/test.mjs
```
