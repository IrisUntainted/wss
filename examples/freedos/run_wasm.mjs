import fs from 'node:fs';

const wasmBytes = fs.readFileSync('8086tiny_wss.wasm');
const romBytes = fs.readFileSync('rom.bin');
const romWords = new Uint32Array(romBytes.buffer, romBytes.byteOffset, romBytes.byteLength / 4);

let out = '';
let promptCount = 0;
let romCalls = 0;
const cmd1 = [...'ver\r'].map(c => c.charCodeAt(0));
const cmd2 = [...'dir\r'].map(c => c.charCodeAt(0));
let queue = [];
let kbPollCount = 0;

const env = {
  putchar(c) {
    const ch = String.fromCharCode(c & 0xFF);
    process.stdout.write(ch);
    out += ch;
    if (out.endsWith('A:\\>')) {
      promptCount++;
      if (promptCount === 1) queue.push(...cmd1);
      else if (promptCount === 2) queue.push(...cmd2);
      else if (promptCount === 3) {
        console.error(`\n[NODE-WASM] SUCCESS! Boot + ver + dir verified! rom_read calls=${romCalls}`);
        process.exit(0);
      }
    }
    return c;
  },
  try_getchar() {
    kbPollCount++;
    if (queue.length > 0) return queue.shift();
    if (kbPollCount > 5000) {
      console.error(`\n[NODE-WASM] Timeout (promptCount=${promptCount}, romCalls=${romCalls})`);
      process.exit(1);
    }
    return -1;
  },
  rom_read(wordIdx) {
    romCalls++;
    return wordIdx < romWords.length ? (romWords[wordIdx] | 0) : 0;
  },
};

const { instance } = await WebAssembly.instantiate(wasmBytes, { env });
const mem = instance.exports.memory;
console.error(`[NODE-WASM] Wasm linear memory: ${mem.buffer.byteLength} bytes`);
instance.exports._start();
