# Formal verification claims

Status: **proven; red team rounds 1 to 3 done, rounds 2 and 3 with no new finding.** Grade: **none** (see Current grade).

## solana-xmss

### Threat model

| Entry point | A wrong answer costs |
|---|---|
| `VerifyingKey::verify` | A forgery accepted moves funds: Vector and the example program authorise on it. A valid signature refused locks funds until another leaf is used. A panic aborts the transaction. |
| `Signature::leaf` | The caller's replay check keys on it: a wrong index lets one one-time key sign twice. |

Signing (`hazmat`, the `sign` feature) runs off chain and is out of scope.

### Findings

None against the paper's security argument. The crate's encoding choices differ from the
paper's notation and are harmless: 0-based leaf and chain indices, the leaf index carried
in the signature, Keccak-256 for the tweakable hash, and a little-endian leaf index in the
message tweak only. One for callers: `verify` is stateless, so a caller that does not
refuse a leaf it has already accepted gives up one-time security. Vector
(`programs/vector/src/schemes/xmss.rs`) and the example program (`program/src/lib.rs`)
both record accepted leaves.

### Claims

Stated in [`Claims/SolanaXmss.lean`](Claims/SolanaXmss.lean).

1. **`verify_correct`.** For every key, digest and signature, `VerifyingKey::verify` does
   not panic and returns `Ok(())` exactly when the spec's Ver (`Spec.Xmss.verify`) accepts,
   `Err(InvalidSignature)` otherwise. No hypotheses.
2. **`leaf_index`.** `Signature::leaf` does not panic and is the first four bytes read
   big-endian, and `verify` refuses every signature whose index is 256 or more: an accepted
   signature's index fits a caller's 256-entry replay record. No hypotheses.
3. **`path_complete`.** About the spec alone: in a tree of 256 leaves of 23 bytes, the
   spec's authentication path of any leaf climbs from that leaf to the spec's root.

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
| `Claims/SolanaXmss.lean` | 39 | the claims |
| `Spec/Extracted/SolanaXmss/FunsExternal.lean` | 78 | copy of solana-winternitz's models of `hashv` and of six `core` functions, five of which this extraction uses |
| `formal/extract.sh`, `formal/vectors.py` | 43, 38 | make the copies (six `sed` rewrites of imports, namespaces and source paths) and the vector data |
| solana-winternitz `src/hash.rs`, `src/syscalls.rs` | 33, 67 | `hashv` is modelled as Keccak-256 |
| `ref_from_bytes` (the `fixed_bytes!` macro) | 5 | `unsafe` cast, excluded from extraction; the example program reaches `verify` through it |
| Aeneas's Lean models of `core` (`from_be_bytes`, slice-to-array `try_from`, `Range::next`, indexing, shifts) | — | part of the Aeneas library at the pinned commit |
| Lean compiler and interpreter | — | run the `#guard` vector checks |
| Charon, Aeneas (pins in `README.md`) | — | translate Rust to Lean; the extracted code is run on the crate's vectors |
| rustc, LLVM sBPF backend, the SVM | — | compile and run what Aeneas read |
| Lean 4 kernel, `propext`, `Quot.sound`, `Classical.choice` | — | check the proofs |

### Source identity

solana-xmss `170025229e08aae5f6069e4901cae1fbf42699cd` with solana-winternitz `7d083b5c071a5c398123f3e01d1f6786e39a297b`, which Cargo resolves through the temporary,
uncommitted `[patch.crates-io]` path override (crates.io has no 0.4.0 yet, so neither
commit builds without it). `extract.sh` refuses a `WINTERNITZ` whose `src/` differs from
what Cargo resolved. Both become crates.io versions (0.2.0 and 0.4.0) at release.

### Artifact class

Native (Rust on sBPF).

### Current grade

None. Failing for Bronze: red-team approval of the claims, a CI run. Then Silver: `.so`
differential, mutation run in CI.

### What the claims do not say

Besides Out of scope:

- **Replay.** Nothing here says a leaf is used once; that is the caller's state.
- **End-to-end completeness** is not one theorem, and the shipped signer is not extracted:
  there is no spec Sign for the tree. It would compose claim 3, solana-winternitz's
  `complete` (an honestly signed leaf verifies) and claim 1.
- **From transaction bytes to `verify`.** The byte wrappers have no claim.
- **The on-chain hash.** `hashv` on sBPF is trusted to be Keccak-256.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel.
- **The copies** match solana-winternitz only as far as CI's `extract` job diffs them, and
  that job follows a branch until 0.4.0 is tagged.

- **The trusted-side CI guard** covers `Spec/`, `Claims/` and `comparator.json`, not
  `extract.sh`, `vectors.py`, `Cargo.*`, the lakefile, the toolchain pins, the workflow or the gate
  scripts (`fv_init.py`, `fv_witness.lean`, `fv_axioms.lean`, `install-aeneas.sh`). The
  generated `Funs.lean` and `Types.lean` are exempt from it and rest on the `extract` job,
  which has never run.
- **CI's `extract` job has never run** and cannot until solana-winternitz 0.4.0 is
  published: the path override is not on the runner. Once it follows a tag, a later fix to
  the sibling's Lean reaches this repo only when the copy is regenerated by hand.
- **A `cfg` fork.** Charon extracts the host build. A `#[cfg(target_os = "solana")]` branch
  in the verify path would not reach Lean; there is none today (only `hashv`, trusted
  above), and nothing in CI forbids one until the `.so` differential exists.
- **The range check and the root comparison** are pinned by the proofs and by no vector:
  the "leaf 256" vector is refused with or without the check. The TypeScript package is
  tested on vectors only.

### Approval

Red team round 1 (`REDTEAM.md`): claims 1 and 3 approved as stated. Claim 2 was added for
its finding R1-2. Round 2: all three approved, no new finding against a claim and no new
mutation survivor. Round 3: the same, on a fresh pass with 14 new mutants and 56 new
differential inputs. Leo: not yet.
