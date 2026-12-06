# formal/

Lean 4 proofs for the `solana-xmss` verifier. The claims are the theorems in
[`Claims/SolanaXmss.lean`](Claims/SolanaXmss.lean); each has a proof under `Proofs/` that
`lake comparator` checks in CI.

## What is claimed

The verifier is generic over a `Hash` and an `Encoding`, and so are the claims: for every
hash implementation that computes some function `H` (`Spec.Bridge.Models`) and every
encoding that is some spec encoding `E` (`Spec.Bridge.EncodingModels`), `verify` never
panics on any byte slice, returns `InvalidLength` exactly when the slice is not the
signature length, and otherwise returns `Ok(leaf)` exactly when DKKW25's Ver accepts at
that leaf (claim 1; `Spec.TreeBridge.Answers`), and an honest signature at any leaf, from
any chain starts, is accepted at it (claim 2b). Every accepted leaf
is below 256 with no assumption at all about the hash or the encoding (claim 2), which is
what the example program's replay bitmap indexes by. Claim 3 says the crate's
`TargetSum<T>` is its spec encoding for every `T` that compiles; `Checksum<4>` and
`Checksum<8>` are not reached from this crate, so they are not in its extraction, and
solana-winternitz's claim 4 proves them. Claim 3b states claim 1 for the default
`VerifyingKey`, and claim 4 is honest authentication paths in the spec.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `Spec/Xmss.lean` | DKKW25 (ePrint 2025/055) Construction 3, transcribed | by hand, reviewed |
| `Spec/Keccak.lean`, `Spec/Winternitz.lean`, `Spec/Bridge.lean` | The Winternitz specs and `Models`, `EncodingModels` | **copied from solana-winternitz by `extract.sh`, never edit** |
| `Spec/Vectors.lean`, `Spec/Vectors/Xmss.lean` | Test data from `tests/vectors.json`; the spec run on it | generated; by hand |
| `Spec/Vectors/Keccak.lean` | Keccak-256 on OpenSSL vectors, checked by the kernel | **copied from solana-winternitz, never edit** |
| `Spec/Extracted/SolanaXmss/{Types,Funs}.lean` | The shipped Rust, with the solana-winternitz code it calls, as Lean | **Aeneas, never edit** |
| `Spec/TreeBridge.lean` | `Answers`: `verify`'s result answers as the spec | by hand, trusted |
| `Spec/Extracted/SolanaXmss/{Types,Funs}External.lean` | Models of what Aeneas leaves external | **copied from solana-winternitz, never edit** |
| `Spec/ExtractedVectors.lean` | The extracted Rust run on the crate's vectors, under a Keccak `Hash` instance | by hand |
| `Claims/` | Every claim, ending `:= sorry` | by hand, trusted |
| `Proofs/SolanaWinternitz/Lemmas.lean`, `Proofs/SolanaWinternitz/Encodings/Lemmas.lean` | solana-winternitz's leaf, node and encoding lemmas, re-checked against this extraction | **copied, never edit** |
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
| `Spec/Xmss.lean` | 66 | DKKW25 Construction 3 transcription; pinned by the crate's eleven vectors and an independent Python/OpenSSL verifier |
| `Spec/TreeBridge.lean` | 21 | what "`verify` answers as the spec" means, length check included |
| `Spec/Keccak.lean`, `Spec/Winternitz.lean`, `Spec/Bridge.lean` | 115, 150, 86 | copies of solana-winternitz's; see its `formal/README.md` |
| `Claims/SolanaXmss.lean` | 128 | the claims |
| `Spec/Extracted/SolanaXmss/{Funs,Types}External.lean` | 46, 12 | copies of solana-winternitz's models of four `core` functions and the opaque `Keccak256` type |
| `formal/extract.sh`, `formal/vectors.py` | 61, 38 | make the copies (`sed` rewrites of imports, namespaces and source paths) and the vector data |
| solana-winternitz `src/hash.rs`, `solana-define-syscall` | — | outside the claims: they hold for any `Hash`. That `Keccak256` computes Keccak-256 (a syscall on chain) is trusted |
| Aeneas's Lean models of `core` (`from_be_bytes`, slice-to-array `try_from`, `Range::next`, indexing, shifts) | — | part of the Aeneas library at the pinned commit |
| Lean compiler and interpreter | — | run the `#guard` vector checks |
| Charon, Aeneas (pins above) | — | translate Rust to Lean; the extracted code is run on the crate's vectors |
| rustc, LLVM sBPF backend, the SVM | — | compile and run what Aeneas read |
| Lean 4 kernel, `propext`, `Quot.sound`, `Classical.choice` | — | check the proofs |

## Not covered

- Unforgeability. It rests on the hash (DKKW25, Theorems 1 and 2) and is a pen-and-paper
  argument; the solana-winternitz claims `codewords`, `incomparable` and
  `hash_inputs_distinct` are the mechanised parts of it.
- Signing, key generation and derivation from the seed, key files, the TypeScript package.
- Constant time: the verifier holds no secrets.
- Compute-unit cost.
- **Replay.** Nothing here says a leaf is used once; that is the caller's state.
- **The shipped signer** is not extracted: claim 2b's Gen and Sign are the spec's, pinned
  to the Rust signer by the vectors.
- **From transaction bytes to `verify`.** `VerifyingKey`'s `From`, `TryFrom` and `as_bytes`
  are extracted with no claim; its derived impls are excluded from extraction.
- **Which function a hash computes.** Every claim holds for any `Hash` computing some `H`
  with 32-byte outputs; that `Keccak256` is Keccak-256 is trusted, and only the vectors run
  Keccak. The `Checksum` and `Sha256` trees have no vectors.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel.
- **The copies** match solana-winternitz only as far as CI's `extract` job diffs them, and
  that job follows a branch until 0.4.0 is tagged.

- **No CI step guards the trusted side.** A change to `Spec/`, `Claims/`, `comparator.json`,
  the extraction scripts or the gates is caught only by review of the pull request.
- **CI's `extract` job has never run** and cannot until solana-winternitz 0.4.0 is
  published: the path override is not on the runner. Once it follows a tag, a later fix to
  the sibling's Lean reaches this repo only when the copy is regenerated by hand.
- **A `cfg` fork.** Charon extracts the host build. A `#[cfg(target_os = "solana")]` branch
  in the verify path would not reach Lean; there is none today (only the hash, trusted
  above), and nothing in CI forbids one until the `.so` differential exists.
- **The range check** is pinned by the proofs (claims 1 and 2) and by no vector: under
  Keccak an index of 256 or more never climbs to the root, so the "leaf 256" vector is
  refused with or without it. The TypeScript package is
  tested on vectors only.
