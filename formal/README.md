# formal/

Lean 4 proofs for the `solana-xmss` verifier. Claims and the trusted base are in
[`CLAIM.md`](CLAIM.md).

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
