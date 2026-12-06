# `@blueshift-gg/solana-xmss`

TypeScript signing and verification for the
[Solana XMSS](https://github.com/blueshift-gg/solana-xmss)
crate: a 256-leaf DKKW25 generalized XMSS tree, each leaf an
[`@blueshift-gg/solana-winternitz`](https://www.npmjs.com/package/@blueshift-gg/solana-winternitz)
one-time key, over Keccak-256. Each leaf permits one signing attempt,
including failed salt sampling.

```sh
bun add @blueshift-gg/solana-xmss @noble/hashes
```

```ts
import { keccak_256 } from '@noble/hashes/sha3.js';
import { SigningKey } from '@blueshift-gg/solana-xmss/signer';

const seed = crypto.getRandomValues(new Uint8Array(32)); // Keep it secret.
using signer = SigningKey.create('tree.key', seed, 0);
const message = keccak_256(new TextEncoder().encode('example'));
const publicKey = signer.verifyingKey();
const signature = signer.sign(message);
const leaf = publicKey.verify(message, signature);
```

Every key is derived from a 32-byte seed, so the seed alone restores it.
`create` writes the seed and the next unused leaf to a new file and refuses an
existing one. Use `SigningKey.open('tree.key')` to resume. To restore a key
from its seed after the file is lost, pass the leaf after the last one the
chain accepted as `create`'s last argument. One seed's tree and its
`@blueshift-gg/solana-winternitz` one-time key share no chain: the derivation
names the scheme and the tree height. Messages must be 32-byte digests of the
application's authorized payload.

`sign` persists the attempt before returning. Retrying the recorded
message returns identical signature bytes, including after reopening.
A new attempt replaces that record; salt exhaustion or randomness failure
spends the leaf and clears it. A write failure closes the signer.
`nextLeaf()` and `remaining()` report allocation state.

Keep one authoritative key file on a trusted local filesystem, using
the same path. Never restore an older state or remove the permanent
`.lock` sidecar. Rust and TypeScript share the record and lock formats. Key
files from before 0.2 are refused.
`SigningKey` requires Bun on macOS or Linux with glibc; the pure package root also
runs in browsers, workers and Node.

Import `VerifyingKey` from the package root to verify without a file or
platform dependencies. A signature is plain bytes, `SIGNATURE_LEN` (1,437) of
them. `verify(message, signature)` returns the leaf it was signed at; it is
stateless, so refuse a leaf you have already accepted. Errors are the
`CryptoError` and `SigningError` classes of `@blueshift-gg/solana-winternitz`.

For caller-managed signing, `./hazmat`'s `SecretKey.fromSeed(seed)` derives a
key and `sign(leaf, digest, fill)` signs at a leaf you have reserved and
persisted, including attempts that fail.

This is the Rust crate's custom Keccak-256 instantiation of DKKW25, not RFC 8391 XMSS. Unaudited.
