/** Raw signing with caller-managed leaf usage. A raw key signs any leaf as
 * often as asked: the caller must enforce one attempt per leaf and persist it
 * before releasing a signature. Prefer `./signer`. */
import { CryptoError, sampleSalt, bytes, concat, node, u32be, MESSAGE_LEN } from '@blueshift-gg/solana-winternitz/primitives';
import { Leaves, SigningError, type FillRandom } from '@blueshift-gg/solana-winternitz/hazmat';
import { VerifyingKey, HEIGHT, LEAVES } from './verifying-key.js';

export { SEED_LEN, SigningError, type SigningErrorCode, type FillRandom } from '@blueshift-gg/solana-winternitz/hazmat';

const levelOffset = (l: number) => 2 * LEAVES - (2 << (HEIGHT - l));

/** The tree's 256 one-time keys, derived from a seed at height 8, and its
 * cached Merkle tree. */
export class SecretKey {
  static readonly HEIGHT = HEIGHT;
  readonly #leaves: Leaves;
  /** Level-major: leaves first, root last. */
  readonly #nodes: Uint8Array[];

  private constructor(leaves: Leaves) {
    this.#leaves = leaves;
    const parameter = leaves.parameter;
    this.#nodes = new Array(2 * LEAVES - 1);
    for (let leaf = 0; leaf < LEAVES; leaf++) this.#nodes[leaf] = leaves.leaf(leaf);
    for (let l = 1; l <= HEIGHT; l++) {
      for (let i = 0; i < LEAVES >> l; i++) {
        const child = levelOffset(l - 1) + 2 * i;
        this.#nodes[levelOffset(l) + i] = node(parameter, l, i, this.#nodes[child]!, this.#nodes[child + 1]!);
      }
    }
  }

  /** Construction 3 Gen from a 32-byte seed, then the tree. Records no usage state. */
  static fromSeed(seed: Uint8Array): SecretKey {
    return new SecretKey(new Leaves(seed, HEIGHT));
  }

  /** Draw salts from `fill`, which must synchronously fill every byte with
   * fresh CSPRNG output or throw, and sign at the caller-reserved `leaf`.
   * Reserve and persist the leaf first: a failure still spends it. */
  sign(leaf: number, message: Uint8Array, fill: FillRandom): Uint8Array {
    if (!Number.isInteger(leaf) || leaf < 0 || leaf >= LEAVES) throw new SigningError('InvalidLeaf', 'leaf index is outside this instance');
    const digest = bytes(message, MESSAGE_LEN, 'message');
    return this.signWithSalt(leaf, digest, sampleSalt(this.#leaves.parameter, leaf, digest, fill));
  }

  /** A copy of the seed the key was derived from; wipe it after use. */
  get seed(): Uint8Array { return this.#leaves.seed; }

  /** The public parameter `P`. */
  get parameter(): Uint8Array { return this.#leaves.parameter; }

  /** `root ‖ P`. */
  verifyingKey(): VerifyingKey {
    return VerifyingKey.fromBytes(concat(this.#nodes[levelOffset(HEIGHT)]!, this.#leaves.parameter));
  }

  /** The signature at `leaf` with an accepted salt. Never sign a spent leaf
   * with another message or salt. */
  signWithSalt(leaf: number, message: Uint8Array, salt: Uint8Array): Uint8Array {
    if (!Number.isInteger(leaf) || leaf < 0 || leaf >= LEAVES) throw new CryptoError('InvalidEncoding', `leaf: expected 0..${LEAVES}`);
    const path = Array.from({ length: HEIGHT }, (_, l) => this.#nodes[levelOffset(l) + ((leaf >> l) ^ 1)]!);
    return concat(u32be(leaf), this.#leaves.sign(leaf, message, salt), ...path);
  }
}
