/** Persistent signers. `create` writes a new key file for a seed; `open`
 * restores its usage state. Requires Bun on macOS or Linux with glibc. Use
 * `using` to release locks. */
import { KeyFile } from '@blueshift-gg/solana-winternitz/signer';
import { SecretKey } from './hazmat.js';
import type { VerifyingKey } from './verifying-key.js';

export { SigningError, type SigningErrorCode, type FillRandom } from '@blueshift-gg/solana-winternitz/signer';

/** Definition 8 signing state made durable in an exclusively locked key file. */
export type SigningKey = KeyFile<VerifyingKey>;

/** Open or create a persistent tree signer. */
export const SigningKey = {
  /** Write a new key file for the tree of a 32-byte seed, starting at
   * `nextLeaf`: 0 for a fresh seed, or the leaf after the last one the chain
   * accepted for a restored one. Refuses an existing key file. */
  create(path: string, seed: Uint8Array, nextLeaf: number): SigningKey { return KeyFile.create(SecretKey, path, seed, nextLeaf); },
  /** Restore a key and its complete usage state under an exclusive file lock. */
  open(path: string): SigningKey { return KeyFile.open(SecretKey, path); },
};
