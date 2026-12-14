// Fastest Top-10 Word Frequency Sprint in Node.
//
// One pass over the input Buffer, byte by byte. Words of up to three
// letters are counted in a direct-indexed array (26 + 26^2 + 26^3
// slots). Longer words go into an open-addressing hash table over a
// single Int32Array with stride 4: [key, count, firstOffset, length].
// For words of 4-6 letters the key is the word itself packed five bits
// per letter behind a sentinel 1 bit, which is injective, so key
// equality is word equality. For longer words the key is a polynomial
// rolling hash over every letter, and a hash match is always confirmed
// by comparing the actual bytes (from the end, so families of long
// words sharing a long prefix differ early), never trusted on its own.
// The table doubles whenever it passes 3/4 full, rehashing only the
// occupied slots, which are also the only slots scanned afterwards to
// pick the best ten: count descending, then byte-lexicographic
// ascending, compared directly on the input bytes so no word strings
// are built until the final ten lines are written.
const { readFileSync, readdirSync, writeFileSync } = require('node:fs');

const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let name = '';
for (const entry of readdirSync(inDir)) {
  if (entry.endsWith('.in')) { name = entry; break; }
}
const b = readFileSync(inDir + '/' + name);
const n = b.length;

// Direct counters for 1-3 letter words.
const direct = new Uint32Array(18278); // 26 + 676 + 17576
const directStart = new Int32Array(18278);
const directSeen = new Int32Array(18278);
let directSeenCount = 0;

// Hash table for words of 4+ letters.
let cap = n > 2500000 ? 65536 : 32768;
let mask = cap - 1;
let limit = (cap * 3) >> 2;
let tab = new Int32Array(cap * 4);
let occupied = new Int32Array(cap);
let distinct = 0;

let i = 0;
while (i < n) {
  let c = b[i];
  if (c < 97 || c > 122) { i++; continue; }
  const start = i;
  let packed = 1;
  let hash = 0;
  while (i < n) {
    c = b[i];
    if (c < 97 || c > 122) break;
    packed = (packed << 5) | (c - 96);
    hash = (Math.imul(hash, 37) + c) | 0;
    i++;
  }
  const len = i - start;

  if (len <= 3) {
    let idx;
    if (len === 1) idx = (packed & 31) - 1;
    else if (len === 2) idx = 26 + (((packed >> 5) & 31) - 1) * 26 + ((packed & 31) - 1);
    else idx = 702 + ((((packed >> 10) & 31) - 1) * 26 + (((packed >> 5) & 31) - 1)) * 26 + ((packed & 31) - 1);
    if (direct[idx] === 0) {
      directStart[idx] = start;
      directSeen[directSeenCount++] = idx;
    }
    direct[idx]++;
    continue;
  }

  const key = len <= 6 ? packed : hash;
  let idx = (Math.imul(key ^ (key >>> 16), 2654435761) >>> 0) & mask;
  for (;;) {
    const o = idx << 2;
    const count = tab[o + 1];
    if (count === 0) {
      tab[o] = key;
      tab[o + 1] = 1;
      tab[o + 2] = start;
      tab[o + 3] = len;
      occupied[distinct++] = idx;
      if (distinct > limit) {
        const old = tab;
        const oldOccupied = occupied;
        cap <<= 1;
        mask = cap - 1;
        limit = (cap * 3) >> 2;
        tab = new Int32Array(cap * 4);
        occupied = new Int32Array(cap);
        for (let j = 0; j < distinct; j++) {
          const oo = oldOccupied[j] << 2;
          const k = old[oo];
          let ni = (Math.imul(k ^ (k >>> 16), 2654435761) >>> 0) & mask;
          while (tab[(ni << 2) + 1] !== 0) ni = (ni + 1) & mask;
          const no = ni << 2;
          tab[no] = k;
          tab[no + 1] = old[oo + 1];
          tab[no + 2] = old[oo + 2];
          tab[no + 3] = old[oo + 3];
          occupied[j] = ni;
        }
      }
      break;
    }
    if (tab[o + 3] === len && tab[o] === key) {
      if (len <= 6) { tab[o + 1] = count + 1; break; }
      const other = tab[o + 2];
      let equal = true;
      for (let k = len - 1; k >= 0; k--) {
        if (b[other + k] !== b[start + k]) { equal = false; break; }
      }
      if (equal) { tab[o + 1] = count + 1; break; }
    }
    idx = (idx + 1) & mask;
  }
}

// Keep the best ten, sorted by count descending then word ascending.
const topStart = new Int32Array(10);
const topLen = new Int32Array(10);
const topCount = new Int32Array(10);
let topSize = 0;

function lexCompare(s1, l1, s2, l2) {
  const m = l1 < l2 ? l1 : l2;
  for (let k = 0; k < m; k++) {
    const d = b[s1 + k] - b[s2 + k];
    if (d !== 0) return d;
  }
  return l1 - l2;
}

function consider(start, len, count) {
  if (topSize === 10) {
    if (count < topCount[9]) return;
    if (count === topCount[9] && lexCompare(start, len, topStart[9], topLen[9]) >= 0) return;
  }
  let p = topSize < 10 ? topSize : 9;
  while (p > 0 && (topCount[p - 1] < count ||
      (topCount[p - 1] === count && lexCompare(topStart[p - 1], topLen[p - 1], start, len) > 0))) {
    if (p < 10) {
      topStart[p] = topStart[p - 1];
      topLen[p] = topLen[p - 1];
      topCount[p] = topCount[p - 1];
    }
    p--;
  }
  topStart[p] = start;
  topLen[p] = len;
  topCount[p] = count;
  if (topSize < 10) topSize++;
}

for (let j = 0; j < directSeenCount; j++) {
  const idx = directSeen[j];
  const count = direct[idx];
  if (topSize === 10 && count < topCount[9]) continue;
  consider(directStart[idx], idx < 26 ? 1 : idx < 702 ? 2 : 3, count);
}
for (let j = 0; j < distinct; j++) {
  const o = occupied[j] << 2;
  const count = tab[o + 1];
  if (topSize === 10 && count < topCount[9]) continue;
  consider(tab[o + 2], tab[o + 3], count);
}

let out = '';
for (let j = 0; j < topSize; j++) {
  out += b.toString('latin1', topStart[j], topStart[j] + topLen[j]) + ' ' + topCount[j] + '\n';
}
writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', out);
