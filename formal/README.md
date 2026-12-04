# formal/

Lean 4 proofs for the `solana-xmss` verifier. The claims are the theorems in
[`Claims/SolanaXmss.lean`](Claims/SolanaXmss.lean); each has a proof under `Proofs/` that
`lake comparator` checks in CI.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `Spec/Xmss.lean` | DKKW25 (ePrint 2025/055) Construction 3, transcribed | by hand, reviewed |
| `Spec/Keccak.lean`, `Spec/Winternitz.lean`, `Spec/Bridge.lean` | The Winternitz specs | **copied from solana-winternitz by `extract.sh`, never edit** |
| `Spec/Vectors.lean`, `Spec/Vectors/Xmss.lean` | Test data from `tests/vectors.json`; the spec run on it | generated; by hand |
| `Spec/Vectors/Keccak.lean` | Keccak-256 on OpenSSL vectors, checked by the kernel | **copied from solana-winternitz, never edit** |
| `Spec/Extracted/SolanaXmss/{Types,Funs}.lean` | The shipped Rust, with the solana-winternitz code it calls, as Lean | **Aeneas, never edit** |
| `Spec/Extracted/SolanaXmss/FunsExternal.lean` | Models of what Aeneas leaves external | **copied from solana-winternitz, never edit** |
| `Spec/ExtractedVectors.lean` | The extracted Rust run on the crate's vectors | by hand |
| `Claims/` | Every claim, ending `:= sorry` | by hand, trusted |
| `Proofs/SolanaWinternitz/Lemmas.lean` | solana-winternitz's correspondence lemmas, re-checked against this extraction | **copied, never edit** |
| `Proofs/SolanaXmss/` | The claims with proofs | untrusted, checked by `lake comparator` |

The Winternitz files are copies because both harnesses own a Lake library called `Spec`, so
neither can `require` the other. `extract.sh` makes the copy and CI fails on any diff.

## Tools (pinned)

| Tool | Version |
|---|---|
| Aeneas | `d86aa34c75fd036ac139eb6e65da1cacc5492d0f` |
| Charon | `9e193f0317dacc822cc864c1798b117c70dcf7df` (Aeneas's `charon-pin`) |
| Lean | `v4.36.0-rc2` (Aeneas's Lean library pin) |

## Regenerate

```sh
bash formal/install-aeneas.sh d86aa34c75fd036ac139eb6e65da1cacc5492d0f ~/code/aeneas
AENEAS=~/code/aeneas WINTERNITZ=../solana-winternitz formal/extract.sh
```

`WINTERNITZ` is the solana-winternitz checkout Cargo resolves. Aeneas prints two warnings
about `core::iter::range::Step` fields missing from its Lean model; the extracted code does
not use them. The same script writes `Spec/Vectors.lean` from `tests/vectors.json`
(`formal/vectors.py`) and refuses a `WINTERNITZ` that is not the source Cargo resolved.

The layout (root modules, `comparator.json`, CI) is kept in sync by
`python3 formal/fv_init.py . --aeneas d86aa34c75fd036ac139eb6e65da1cacc5492d0f solana-xmss`.

## Build

```sh
cd formal && lake exe cache get && lake build
```

## Trusted

| Component | Lines | Why trusted |
|---|---|---|
| `Spec/Xmss.lean` | 59 | DKKW25 Construction 3 transcription; pinned by the crate's eleven vectors and an independent Python/OpenSSL verifier |
| `Spec/Keccak.lean`, `Spec/Winternitz.lean`, `Spec/Bridge.lean` | 114, 110, 36 | copies of solana-winternitz's specs; see its `formal/README.md` |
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

## Not covered

- Unforgeability. It rests on Keccak-256 truncated to 184 bits (DKKW25, Theorems 1 and 2)
  and is a pen-and-paper argument; the solana-winternitz claims `encode_sound`,
  `incomparable` and `hash_inputs_distinct` are the mechanised parts of it.
- Signing, key files, the TypeScript package.
- Constant time: the verifier holds no secrets.
- Compute-unit cost.
- **Replay.** Nothing here says a leaf is used once; that is the caller's state.
- **End-to-end completeness** is not one theorem, and the shipped signer is not extracted:
  there is no spec Sign for the tree. It would compose claim 3, solana-winternitz's
  `complete` (an honestly signed leaf verifies) and claim 1.
- **From transaction bytes to `verify`.** The byte wrappers have no claim.
- **The on-chain hash.** `hashv` on sBPF is trusted to be Keccak-256.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel.
- **The copies** match solana-winternitz only as far as CI's `extract` job diffs them, and
  that job follows a branch until 0.4.0 is tagged.

- **No CI step guards the trusted side.** A change to `Spec/`, `Claims/`, `comparator.json`,
  the extraction scripts or the gates is caught only by review of the pull request.
- **CI's `extract` job has never run** and cannot until solana-winternitz 0.4.0 is
  published: the path override is not on the runner. Once it follows a tag, a later fix to
  the sibling's Lean reaches this repo only when the copy is regenerated by hand.
- **A `cfg` fork.** Charon extracts the host build. A `#[cfg(target_os = "solana")]` branch
  in the verify path would not reach Lean; there is none today (only `hashv`, trusted
  above), and nothing in CI forbids one until the `.so` differential exists.
- **The range check and the root comparison** are pinned by the proofs and by no vector:
  the "leaf 256" vector is refused with or without the check. The TypeScript package is
  tested on vectors only.
