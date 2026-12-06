import { expect, test, spyOn } from 'bun:test';
import sampled from '../../../tests/sampled.json' with { type: 'json' };
import * as crypto from 'node:crypto';
import reference from '../../../tests/hash-sig.json' with { type: 'json' };
import vectors from '../../../tests/vectors.json' with { type: 'json' };
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { runInNewContext } from 'node:vm';
import { type ErrorCode, CryptoError, MESSAGE_LEN, PUBLIC_KEY_LEN, LEAVES, SIGNATURE_LEN, VerifyingKey } from '../src/index.js';
import { type SigningErrorCode, SigningError, SigningKey } from '../src/signer.js';
import { SecretKey } from '../src/hazmat.js';
import * as winternitz from '@blueshift-gg/solana-winternitz';
import { SigningKey as OneTimeSigningKey } from '@blueshift-gg/solana-winternitz/signer';
import { leaf as committedLeaf } from '@blueshift-gg/solana-winternitz/primitives';

function expectCode(action: () => unknown, code: ErrorCode | SigningErrorCode): void {
  let caught: unknown;
  try { action(); } catch (error) { caught = error; }
  const error = caught;
  expect(error instanceof CryptoError || error instanceof SigningError).toBe(true);
  expect((error as { code: ErrorCode | SigningErrorCode }).code).toBe(code);
}

const hex = (data: Uint8Array) => Array.from(data, (b) => b.toString(16).padStart(2, '0')).join('');
const fromHex = (text: string) => Uint8Array.from(text.match(/../g) ?? [], (b) => parseInt(b, 16));
const seed = (n: number) => new Uint8Array(32).fill(n);

test('the public root bundles and verifies without Node or Bun globals', async () => {
  const result = await Bun.build({
    entrypoints: [new URL('./browser-entry.ts', import.meta.url).pathname],
    target: 'browser',
  });
  expect(result.success).toBe(true);
  runInNewContext(await result.outputs[0]!.text(), { TextEncoder }, { timeout: 1000 });
});

// Independent reference verification checks the hash layouts and authentication path.
test.each(reference.signatures)('the hash-sig signature at leaf $leaf verifies', ({ leaf, message, salt, elements, path }) => {
  const bytes = new Uint8Array(4 + (salt.length + elements.length + path.length) / 2);
  new DataView(bytes.buffer).setUint32(0, leaf, false);
  bytes.set(fromHex(salt + elements + path), 4);
  const key = VerifyingKey.fromBytes(fromHex(reference.public_key));
  expect(key.verify(fromHex(message), bytes)).toBe(leaf);
  const other = fromHex(message);
  other[0]! ^= 1;
  expectCode(() => (key).verify(other, bytes), 'InvalidSignature');
});

// The same verify-only known answers the Rust `verify_vectors` test checks.
test('the shared vector file has every case', () => {
  expect(vectors.cases.length).toBe(11);
});
test.each(vectors.cases)('vector: $name', ({ message, signature, valid }) => {
  const key = VerifyingKey.fromBytes(fromHex(vectors.public_key));
  const sig = fromHex(signature);
  if (valid) expect(() => key.verify(fromHex(message), sig)).not.toThrow();
  else expectCode(() => key.verify(fromHex(message), sig), 'InvalidSignature');
});

// Deliberately non-random public inputs, matching the Rust fixture generator.
/** Whether the salted digest meets the target sum (the leaf exists). */
function accepts(salt: Uint8Array, parameter: Uint8Array, leaf: number, message: Uint8Array): boolean {
  return committedLeaf(parameter, leaf, salt, new Uint8Array(1152), message) !== undefined;
}

function acceptedSalt(parameter: Uint8Array, leaf: number, message: Uint8Array): Uint8Array {
  const salt = new Uint8Array(25);
  for (let counter = 0; ; counter++) {
    new DataView(salt.buffer).setUint32(0, counter, true);
    if (accepts(salt, parameter, leaf, message)) return salt;
  }
}

const sampledTree = SecretKey.fromSeed(seed(7));
test('the vectors\' key is derived from their seed as in Rust', () => {
  expect(hex(sampledTree.verifyingKey().toBytes())).toBe(vectors.public_key);
});
test.each(sampled.signatures)('a seed reproduces Rust signing at leaf $leaf', ({ leaf, signature }) => {
  const message = new Uint8Array(32);
  new DataView(message.buffer).setUint32(0, leaf, true);
  const sig = sampledTree.signWithSalt(leaf, message, acceptedSalt(sampledTree.parameter, leaf, message));
  expect(hex(sampledTree.verifyingKey().toBytes())).toBe(sampled.public_key);
  expect(hex(sig)).toBe(signature);
  expect(sampledTree.verifyingKey().verify(message, sig)).toBe(leaf);
});

test('one-bit mutations at each fixture byte are rejected', () => {
  const vector = sampled.signatures[1]!;
  const message = new Uint8Array(32);
  new DataView(message.buffer).setUint32(0, vector.leaf, true);
  const x = { signature: vector.signature, message: hex(message) };
  const xpk = VerifyingKey.fromBytes(fromHex(sampled.public_key));
  for (let i = 0; i < SIGNATURE_LEN; i++) {
    const bad = fromHex(x.signature);
    bad[i]! ^= 1;
    expectCode(() => (xpk).verify(fromHex(x.message), bad), 'InvalidSignature');
  }
});

test('the signer owns leaf allocation', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  const path = join(dir, 'tree.key');
  const m = (n: number) => new Uint8Array(MESSAGE_LEN).fill(n);

  expectCode(() => SigningKey.create(path, seed(1), LEAVES + 1), 'InvalidLeaf');
  const signer = SigningKey.create(path, seed(1), 0);
  expect(signer.remaining()).toBe(LEAVES);
  expectCode(() => SigningKey.create(path, seed(1), 0), 'Locked');
  expectCode(() => SigningKey.open(path), 'Locked');

  const pk = signer.verifyingKey();
  const a = signer.sign(m(1));
  expect(pk.verify(m(1), a)).toBe(0);
  expect(signer.sign(m(1))).toEqual(a);
  expect(signer.remaining()).toBe(LEAVES - 1);
  const b = signer.sign(m(2));
  expect(pk.verify(m(2), b)).toBe(1);
  signer.close();
  expectCode(() => signer.sign(m(3)), 'Unusable');

  expectCode(() => SigningKey.create(path, seed(1), 0), 'Exists');
  expectCode(() => OneTimeSigningKey.open(path), 'Corrupt');
  expectCode(() => SigningKey.open(join(dir, 'none.key')), 'Missing');

  // Restart: continue at the record; an older message is a new leaf.
  const again = SigningKey.open(path);
  expect(again.nextLeaf()).toBe(2);
  expect(again.sign(m(2))).toEqual(b);
  expect(pk.verify(m(1), again.sign(m(1)))).toBe(2);
  again.close();

  // A stale temp file is ignored, and the sidecar's content is not the lock.
  writeFileSync(`${path}.tmp`, 'garbage');
  writeFileSync(`${path}.lock`, 'anything');
  const after = SigningKey.open(path);
  expect(after.nextLeaf()).toBe(3);
  after.close();
  expect(existsSync(`${path}.lock`)).toBe(true);
  // A truncated record and a self-contradicting one are refused.
  const record = readFileSync(path);
  writeFileSync(path, record.subarray(0, record.length - 1));
  expectCode(() => SigningKey.open(path), 'Corrupt');
  const contradiction = Buffer.from(record);
  contradiction.writeUInt32BE(0, 33);
  writeFileSync(path, contradiction);
  expectCode(() => SigningKey.open(path), 'Corrupt');

  // Last leaf: one more message, then only that one.
  const last = Buffer.from(record);
  last.writeUInt32BE(LEAVES - 1, 33);
  last.set(acceptedSalt(pk.toBytes().subarray(32), LEAVES - 2, last.subarray(38, 70)), 70);
  writeFileSync(path, last);
  const s = SigningKey.open(path);
  expect(s.remaining()).toBe(1);
  const z = s.sign(m(9));
  expect(pk.verify(m(9), z)).toBe(LEAVES - 1);
  expect(s.remaining()).toBe(0);
  expectCode(() => s.sign(m(8)), 'Exhausted');
  expect(s.sign(m(9))).toEqual(z);
  s.close();

  rmSync(dir, { recursive: true });
}, 60_000); // builds the 256-leaf key on every open

test('inputs are range-checked', () => {
  const m = new Uint8Array(MESSAGE_LEN);
  expectCode(() => sampledTree.signWithSalt(LEAVES, m, new Uint8Array(25)), 'InvalidEncoding');
  expectCode(() => SecretKey.fromSeed(new Uint8Array(31)), 'InvalidLength');
  expectCode(() => sampledTree.verifyingKey().verify(m, new Uint8Array(1040)), 'InvalidLength');
  expectCode(() => VerifyingKey.fromBytes(new Uint8Array(49)), 'InvalidLength');
  expect(PUBLIC_KEY_LEN).toBe(50);
  expect(SIGNATURE_LEN).toBe(1437);
});

test('one-time and tree signatures are not interchangeable', () => {
  const m = new Uint8Array(MESSAGE_LEN).fill(3);
  const once = sampledTree.signWithSalt(0, m, acceptedSalt(sampledTree.parameter, 0, m)).subarray(4, 4 + winternitz.SIGNATURE_LEN);
  expectCode(() => winternitz.VerifyingKey.fromBytes(sampledTree.verifyingKey().toBytes()).verify(m, once), 'InvalidSignature');
  expectCode(() => sampledTree.verifyingKey().verify(m, once), 'InvalidLength');
});

test('entropy failure, salt exhaustion, and write failure release no signature', () => {
  const dir = mkdtempSync(join(tmpdir(), 'solana-winternitz-'));
  const path = join(dir, 'once.key');
  const signer = SigningKey.create(path, seed(2), 0);
  const m = new Uint8Array(32);
  const randomFill = crypto.randomFillSync;
  const fill = spyOn(crypto, 'randomFillSync');
  try {
    fill.mockImplementation(() => { throw new Error('entropy unavailable'); });
    expectCode(() => signer.sign(m), 'Random');
    expect(signer.nextLeaf()).toBe(1);
    // One known rejected candidate repeated K times deterministically forces exhaustion.
    const bad = new Uint8Array(25);
    const parameter = signer.verifyingKey().toBytes().subarray(32);
    for (let counter = 0; ; counter++) {
      new DataView(bad.buffer).setUint32(0, counter, true);
      if (!accepts(bad, parameter, 1, m)) break;
    }
    fill.mockImplementation(((buffer: Uint8Array) => { buffer.set(bad); return buffer; }) as typeof crypto.randomFillSync);
    expectCode(() => signer.sign(m), 'SaltsExhausted');
    expect(signer.nextLeaf()).toBe(2);
    const before = readFileSync(path);
    expect(before[37]).toBe(0);
    fill.mockImplementation(randomFill);
    mkdirSync(`${path}.tmp`);
    expectCode(() => signer.sign(m), 'Io');
    expectCode(() => signer.sign(m), 'Unusable');
    expect(readFileSync(path)).toEqual(before);
    rmSync(`${path}.tmp`, { recursive: true });
    const again = SigningKey.open(path);
    expect(again.nextLeaf()).toBe(2);
    const signature = again.sign(m);
    fill.mockImplementation(() => { throw new Error('retry drew entropy'); });
    expect(again.sign(m)).toEqual(signature);
    again.close();
    const reopened = SigningKey.open(path);
    expect(reopened.sign(m)).toEqual(signature);
    reopened.close();
  } finally { fill.mockRestore(); signer.close(); rmSync(dir, { recursive: true, force: true }); }
}, 300_000); // Exhaustion hashes all 2^25 salts: about 90 s.


test('verification checks lengths before signatures', () => {
  const signature = new Uint8Array(SIGNATURE_LEN).fill(9);
  const key = VerifyingKey.fromBytes(new Uint8Array(50).fill(7));
  expectCode(() => key.verify(new Uint8Array(31), signature), 'InvalidLength');
  expectCode(() => key.verify(new Uint8Array(32), signature), 'InvalidSignature');
});
