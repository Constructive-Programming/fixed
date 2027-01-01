/**
 * Minimal browser- and Node-compatible WASI Preview 1 runner for Fixed
 * `wasm32-wasip1` modules (`fixed ship --target=wasm32-wasip1`).
 *
 * Mirrors `examples/wasi.mjs`, including invoking the exported
 * `fixed_stack_overflow` hook when the JS/Wasm engine stack exhausts.
 */

const ESUCCESS = 0;
const EBADF = 8;
const EINVAL = 28;
const ENOSYS = 52;
const ESPIPE = 70;

const FILETYPE_CHARACTER_DEVICE = 2;

const DEFAULT_MAX_OUTPUT_BYTES = 1024 * 1024; // 1 MiB guard against runaway loops

export class WasiExit extends Error {
  constructor(code) {
    super(`WASI process exited with code ${code}`);
    this.name = "WasiExit";
    this.code = code;
  }
}

export function createWasiImports({
  stdin = "",
  args = ["program"],
  env = {},
  maxOutputBytes = DEFAULT_MAX_OUTPUT_BYTES,
  onStdout = () => {},
  onStderr = () => {},
} = {}) {
  const encoder = new TextEncoder();
  const decoder = new TextDecoder("utf-8", { fatal: false });

  const stdinBytes = typeof stdin === "string" ? encoder.encode(stdin) : new Uint8Array(stdin);
  let stdinOffset = 0;
  let totalWritten = 0;
  let outputTruncated = false;

  const encodedArgs = args.map((a) => encoder.encode(`${a}\0`));
  const encodedEnv = Object.entries(env).map(([k, v]) => encoder.encode(`${k}=${v}\0`));

  let memory = null;
  function getView() {
    if (!memory) throw new Error("WASI memory not bound");
    return new DataView(memory.buffer);
  }
  function getBytes() {
    if (!memory) throw new Error("WASI memory not bound");
    return new Uint8Array(memory.buffer);
  }

  function writeChunk(fd, bytes) {
    if (totalWritten >= maxOutputBytes) {
      if (!outputTruncated) {
        outputTruncated = true;
        onStderr("\n[output truncated at 1 MiB]\n");
      }
      return;
    }
    const remaining = maxOutputBytes - totalWritten;
    const slice = bytes.length > remaining ? bytes.subarray(0, remaining) : bytes;
    totalWritten += slice.length;
    const text = decoder.decode(slice, { stream: true });
    if (fd === 1) onStdout(text);
    else if (fd === 2) onStderr(text);
  }

  const wasi_snapshot_preview1 = {
    args_sizes_get(argcPtr, argvBufSizePtr) {
      const view = getView();
      const total = encodedArgs.reduce((acc, b) => acc + b.length, 0);
      view.setUint32(argcPtr, encodedArgs.length, true);
      view.setUint32(argvBufSizePtr, total, true);
      return ESUCCESS;
    },

    args_get(argvPtr, argvBufPtr) {
      const view = getView();
      const mem = getBytes();
      let bufOffset = argvBufPtr;
      for (let i = 0; i < encodedArgs.length; i++) {
        view.setUint32(argvPtr + i * 4, bufOffset, true);
        mem.set(encodedArgs[i], bufOffset);
        bufOffset += encodedArgs[i].length;
      }
      return ESUCCESS;
    },

    environ_sizes_get(countPtr, bufSizePtr) {
      const view = getView();
      const total = encodedEnv.reduce((acc, b) => acc + b.length, 0);
      view.setUint32(countPtr, encodedEnv.length, true);
      view.setUint32(bufSizePtr, total, true);
      return ESUCCESS;
    },

    environ_get(environPtr, environBufPtr) {
      const view = getView();
      const mem = getBytes();
      let bufOffset = environBufPtr;
      for (let i = 0; i < encodedEnv.length; i++) {
        view.setUint32(environPtr + i * 4, bufOffset, true);
        mem.set(encodedEnv[i], bufOffset);
        bufOffset += encodedEnv[i].length;
      }
      return ESUCCESS;
    },

    fd_write(fd, iovsPtr, iovsLen, nwrittenPtr) {
      if (fd !== 1 && fd !== 2) return EBADF;
      const view = getView();
      const mem = getBytes();
      let written = 0;
      for (let i = 0; i < iovsLen; i++) {
        const ptr = view.getUint32(iovsPtr + i * 8, true);
        const len = view.getUint32(iovsPtr + i * 8 + 4, true);
        if (len > 0) {
          writeChunk(fd, mem.subarray(ptr, ptr + len));
          written += len;
        }
      }
      view.setUint32(nwrittenPtr, written, true);
      return ESUCCESS;
    },

    fd_read(fd, iovsPtr, iovsLen, nreadPtr) {
      if (fd !== 0) return EBADF;
      const view = getView();
      const mem = getBytes();
      let totalRead = 0;
      for (let i = 0; i < iovsLen; i++) {
        if (stdinOffset >= stdinBytes.length) break;
        const ptr = view.getUint32(iovsPtr + i * 8, true);
        const len = view.getUint32(iovsPtr + i * 8 + 4, true);
        const avail = Math.min(len, stdinBytes.length - stdinOffset);
        if (avail > 0) {
          mem.set(stdinBytes.subarray(stdinOffset, stdinOffset + avail), ptr);
          stdinOffset += avail;
          totalRead += avail;
        }
      }
      view.setUint32(nreadPtr, totalRead, true);
      return ESUCCESS;
    },

    fd_close(fd) {
      return fd >= 0 && fd <= 2 ? ESUCCESS : EBADF;
    },

    fd_seek(fd, _offset, _whence, _newOffsetPtr) {
      return fd >= 0 && fd <= 2 ? ESPIPE : EBADF;
    },

    fd_fdstat_get(fd, statPtr) {
      if (fd < 0 || fd > 2) return EBADF;
      const view = getView();
      // struct fdstat { u8 fs_filetype; u16 fs_flags; u64 fs_rights_base; u64 fs_rights_inheriting; }
      view.setUint8(statPtr, FILETYPE_CHARACTER_DEVICE);
      view.setUint16(statPtr + 2, 0, true);
      view.setBigUint64(statPtr + 8, 0n, true);
      view.setBigUint64(statPtr + 16, 0n, true);
      return ESUCCESS;
    },

    fd_fdstat_set_flags() {
      return ENOSYS;
    },

    fd_prestat_get() {
      return EBADF;
    },

    fd_prestat_dir_name() {
      return EBADF;
    },

    clock_res_get(_clockId, resPtr) {
      const view = getView();
      view.setBigUint64(resPtr, 1_000_000n, true);
      return ESUCCESS;
    },

    clock_time_get(clockId, _precision, timePtr) {
      const view = getView();
      if (clockId === 0) {
        // CLOCK_REALTIME
        view.setBigUint64(timePtr, BigInt(Date.now()) * 1_000_000n, true);
        return ESUCCESS;
      }
      if (clockId === 1) {
        // CLOCK_MONOTONIC
        const ms = typeof performance !== "undefined" ? performance.now() : Date.now();
        view.setBigUint64(timePtr, BigInt(Math.round(ms * 1_000_000)), true);
        return ESUCCESS;
      }
      return EINVAL;
    },

    random_get(bufPtr, bufLen) {
      const mem = getBytes();
      const target = mem.subarray(bufPtr, bufPtr + bufLen);
      if (typeof crypto !== "undefined" && typeof crypto.getRandomValues === "function") {
        // getRandomValues caps at 65536 bytes per call.
        for (let offset = 0; offset < target.length; offset += 65536) {
          crypto.getRandomValues(target.subarray(offset, Math.min(offset + 65536, target.length)));
        }
      } else {
        for (let i = 0; i < target.length; i++) target[i] = (Math.random() * 256) | 0;
      }
      return ESUCCESS;
    },

    sched_yield() {
      return ESUCCESS;
    },

    poll_oneoff() {
      return ENOSYS;
    },

    proc_exit(code) {
      throw new WasiExit(code >>> 0);
    },
  };

  return {
    imports: { wasi_snapshot_preview1 },
    bindMemory(mem) {
      memory = mem;
    },
    flush() {
      const tail = decoder.decode();
      if (tail) onStdout(tail);
    },
  };
}

export async function runWasiModule(wasmBytes, options = {}) {
  let stdout = "";
  let stderr = "";

  const runtime = createWasiImports({
    ...options,
    onStdout(chunk) {
      stdout += chunk;
      if (options.onStdout) options.onStdout(chunk);
    },
    onStderr(chunk) {
      stderr += chunk;
      if (options.onStderr) options.onStderr(chunk);
    },
  });

  const startedAt = typeof performance !== "undefined" ? performance.now() : Date.now();
  const { instance } = await WebAssembly.instantiate(wasmBytes, runtime.imports);
  runtime.bindMemory(instance.exports.memory);

  let exitCode = 0;
  try {
    if (typeof instance.exports._start === "function") {
      instance.exports._start();
    } else if (typeof instance.exports.main === "function") {
      exitCode = instance.exports.main() | 0;
    } else {
      throw new Error("WebAssembly module exports neither _start nor main");
    }
  } catch (err) {
    if (err instanceof WasiExit) {
      exitCode = err.code;
    } else if (err instanceof RangeError && typeof instance.exports.fixed_stack_overflow === "function") {
      exitCode = instance.exports.fixed_stack_overflow() | 0;
    } else {
      throw err;
    }
  } finally {
    runtime.flush();
  }

  const finishedAt = typeof performance !== "undefined" ? performance.now() : Date.now();
  return {
    exitCode,
    stdout,
    stderr,
    durationMs: Math.max(0, Math.round((finishedAt - startedAt) * 10) / 10),
  };
}
