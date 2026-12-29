// Runs a program built with `fixed ship --target=wasm32-wasip1`: node examples/wasi.mjs <program.wasm>
import { readFileSync } from 'node:fs';
import { WASI } from 'node:wasi';

const wasi = new WASI({ version: 'preview1', returnOnExit: true });
const module = await WebAssembly.compile(readFileSync(process.argv[2]));
const instance = await WebAssembly.instantiate(module, wasi.getImportObject());

let status;
try {
  status = wasi.start(instance);
} catch (e) {
  // The engine's stack ran out. The program cannot see that, so it is told: it writes its last output and a message.
  if (!(e instanceof RangeError)) throw e;
  status = instance.exports.fixed_stack_overflow();
}
process.exit(status);
