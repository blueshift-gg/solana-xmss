# Formal verification claims

Status: **proven, red team pending.** Grade: **none** (see Current grade).

## solana-xmss

### Threat model

| Entry point | A wrong answer costs |
|---|---|
| `VerifyingKey::verify` | A forgery accepted moves funds: Vector and the example program authorise on it. A valid signature refused locks funds until another leaf is used. A panic aborts the transaction. |
| `Signature::leaf` | The caller's replay check keys on it: a wrong index lets one one-time key sign twice. |

Signing (`hazmat`, the `sign` feature) runs off chain and is out of scope.

### Findings

None against the paper. One for callers: `verify` is stateless, so a caller that does not
refuse a leaf it has already accepted gives up one-time security. Vector
(`programs/vector/src/schemes/xmss.rs`) and the example program (`program/src/lib.rs`)
both record accepted leaves.

### Claims

Stated in [`Claims/SolanaXmss.lean`](Claims/SolanaXmss.lean).

1. **`verify_correct`.** For every key, digest and signature, `VerifyingKey::verify` does
   not panic and returns `Ok(())` exactly when the spec's Ver (`Spec.Xmss.verify`) accepts,
   `Err(InvalidSignature)` otherwise. No hypotheses.
2. **`path_complete`.** In a tree of 256 leaves of 23 bytes, the spec's authentication
   path of any leaf climbs from that leaf to the spec's root: Ver is not stricter than Gen.

### Out of scope

- Unforgeability. It rests on Keccak-256 truncated to 184 bits (DKKW25, Theorems 1 and 2)
  and is a pen-and-paper argument; the solana-winternitz claims `encode_sound`,
  `incomparable` and `hash_inputs_distinct` are the mechanised parts of it.
- Signing, key files, the TypeScript package.
- Constant time: the verifier holds no secrets.
- Compute-unit cost.

### Trusted base

| Component | Lines | Why trusted |
|---|---|---|
| `Spec/Xmss.lean` | 59 | DKKW25 Construction 3 transcription; pinned by the crate's eleven vectors and an independent Python/OpenSSL verifier |
| `Spec/Keccak.lean`, `Spec/Winternitz.lean`, `Spec/Bridge.lean` | 114, 110, 36 | copies of solana-winternitz's specs; see its `formal/CLAIM.md` |
| `Claims/SolanaXmss.lean` | 31 | the claims |
| `Spec/Extracted/SolanaXmss/FunsExternal.lean` | 78 | copy of solana-winternitz's models of six `core` functions and of `hashv` |
| `formal/extract.sh` | 39 | makes the copies; four `sed` rewrites of imports and namespaces |
| solana-winternitz `src/hash.rs`, `src/syscalls.rs` | 33, 67 | `hashv` is modelled as Keccak-256 |
| `ref_from_bytes` (the `fixed_bytes!` macro) | 5 | `unsafe` cast, excluded from extraction; the example program reaches `verify` through it |
| Aeneas's Lean models of `core` (`from_be_bytes`, slice-to-array `try_from`, `Range::next`, indexing, shifts) | — | part of the Aeneas library at the pinned commit |
| Lean compiler and interpreter | — | run the `#guard` vector checks |
| Charon, Aeneas (pins in `README.md`) | — | translate Rust to Lean; the extracted code is run on the crate's vectors |
| rustc, LLVM sBPF backend, the SVM | — | compile and run what Aeneas read |
| Lean 4 kernel, `propext`, `Quot.sound`, `Classical.choice` | — | check the proofs |

### Source identity

solana-xmss `deb5d5ad5f7654d29e309cb33771eea04ae4f8b7` with solana-winternitz resolved by
the temporary `[patch.crates-io]` path override to the local checkout whose `formal/` is
copied here. Both become crates.io versions (0.2.0 and 0.4.0) at release.

### Artifact class

Native (Rust on sBPF).

### Current grade

None. Failing for Bronze: red-team approval of the claims, a CI run. Then Silver: `.so`
differential, mutation run in CI.

### What the claims do not say

Besides Out of scope:

- **Replay.** Nothing here says a leaf is used once; that is the caller's state.
- **End-to-end completeness** is not one theorem. It composes claim 2, solana-winternitz's
  `complete` (an honestly signed leaf verifies) and claim 1.
- **From transaction bytes to `verify`.** The byte wrappers have no claim.
- **The on-chain hash.** `hashv` on sBPF is trusted to be Keccak-256.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel.
- **The copies** match solana-winternitz only as far as CI's `extract` job diffs them, and
  that job follows a branch until 0.4.0 is tagged.

### Approval

Red team: pending. Leo: not yet.
