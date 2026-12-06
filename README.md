# Solana XMSS

[![CI](https://github.com/blueshift-gg/solana-xmss/actions/workflows/ci.yml/badge.svg)](https://github.com/blueshift-gg/solana-xmss/actions/workflows/ci.yml)
[![Crates.io](https://img.shields.io/crates/v/solana-xmss.svg)](https://crates.io/crates/solana-xmss)
[![Docs.rs](https://docs.rs/solana-xmss/badge.svg)](https://docs.rs/solana-xmss)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

Many-time hash-based signatures for Solana programs: a DKKW25 generalized
XMSS tree of 256 leaves, each a [`solana-winternitz`](https://crates.io/crates/solana-winternitz)
one-time key, over a 256-bit hash of your choice, Keccak-256 by default. Each
leaf is a one-time key: the tree lets a signer sign again, for example after a
transaction fails to land, without reusing one. Verification is `no_std` and
hashes with Solana's syscalls.

| Max. signatures per key | Signature | Public key | Verify CU |
|---:|---:|---:|---:|
| 256 | 1,437 bytes | 50 bytes | ~25,700 |

## Usage

```toml
[dependencies]
solana-xmss = "0.2.0"
```

```rust
use solana_xmss::{Error, VerifyingKey};

/// The leaf the signature was made at.
fn verify(key: &[u8], digest: &[u8; 32], signature: &[u8]) -> Result<u32, Error> {
    VerifyingKey::try_from(key)?.verify(digest, signature)
}
```

Verification is stateless and returns the leaf the signature was made at.
Each leaf signs once, so your program must refuse a leaf it has already
accepted, for example by recording a used-leaf bitmap or by requiring each
leaf to exceed the last accepted one.

### Other hashes and encodings

`VerifyingKey` is `generic::VerifyingKey<Keccak256, TargetSum<388>>`. The tree
takes the two parameters of
[`solana-winternitz`](https://crates.io/crates/solana-winternitz), each a
trait: the `Hash` it is built on and the `Encoding` of its one-time signatures.

```rust
use solana_xmss::{Checksum, Sha256, TargetSum, generic};

type SumKey = generic::VerifyingKey<Sha256, TargetSum<300>>;
type ClassicalKey = generic::VerifyingKey<Sha256, Checksum<4>>;
```

A signature is four bytes of leaf index, the one-time signature, and eight
32-byte path nodes: 1,437 bytes by default, 2,404 over `Checksum<4>`, 1,348
over `Checksum<8>`. Each choice is its own scheme: keys and signatures of one
are worthless under another.

### Signing

Enable the `sign` feature for the host signer. Every key is derived from a
32-byte seed, so the seed alone restores it:

```rust,no_run
# #[cfg(feature = "sign")]
# fn main() -> Result<(), Box<dyn std::error::Error>> {
use solana_xmss::SigningKey;

let seed: [u8; 32] = todo!("32 bytes from a CSPRNG, kept secret: it is the key");
let mut signer = SigningKey::create("tree.key", &seed, 0)?;
let digest = [0u8; 32]; // Replace with your message digest.
let signature = signer.sign(&digest)?;
signer.verifying_key().verify(&digest, &signature)?;
# Ok(())
# }
# #[cfg(not(feature = "sign"))]
# fn main() {}
```

Resume with `SigningKey::open("tree.key")`. Use one key file on a trusted local
filesystem, always through the same path. Never restore an older copy or
replace its `.lock` file. Signing attempts spend a leaf even on failure;
a failed transaction does not restore it. Exact retries return the saved
signature. One seed makes one key file: two files of one seed
sign the same leaves. To restore a key from its seed after the file is lost,
pass a leaf past every one it may have signed as the last argument of
`create`, counting signatures in transactions that never landed: a leaf the
chain never accepted may still have been signed and seen.
Key files from before 0.2 are refused.

One seed's tree and its `solana-winternitz` one-time key share no chain: the
derivation names the scheme and the tree height.

Signing tries about 2^20 salts so that the verifier walks only 152 chain
steps: roughly 0.2 s natively and 2 s in TypeScript.

## Example program

The [program](program/src/lib.rs) registers a public key in an account and
verifies signatures against it, recording each used leaf. The
[test](program/tests/registration.rs) generates a key, signs on the host,
creates the account with the System Program and submits two signatures out
of order.

| Tag | Instruction data after tag | Operation |
|---|---|---|
| `0` | Public key, 50 bytes | Register the key |
| `1` | Digest, 32 bytes, then signature, 1,437 bytes | Verify and mark the leaf used |

The key account signs registration and is writable for both operations. It
holds a registered flag, the public key and a 32-byte used-leaf bitmap (83
bytes). Used leaves are refused; unused leaves may arrive in any order.

## TypeScript

The [TypeScript package](packages/xmss) includes browser-compatible
verification and a `./signer` export for file-backed signing under Bun.

## Tests

```sh
cargo test --lib --features sign
cargo test --doc --features sign
cargo build-sbf --arch v3 --manifest-path program/Cargo.toml
cargo test -p solana-xmss-example --test registration -- --nocapture
bun install --frozen-lockfile
bun run test
```

CU figures use SBPF v3. SBPF tests need `cargo-build-sbf 4.2.0`.

## License

[MIT](LICENSE).

Based on [DKKW25](https://eprint.iacr.org/2025/055) and
[hash-sig](https://github.com/b-wagn/hash-sig/tree/e66a48565d73c4d83d54e1b28fe249ab8c0d8542),
using Keccak-256, chain starts derived from a seed and 256 leaves. Not compatible with
RFC 8391 XMSS. Unaudited.
