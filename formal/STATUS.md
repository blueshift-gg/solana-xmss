# Status

solana-xmss 0.2.0, verifier. Scope, trusted base and "What the claims do not say" are in
[`CLAIM.md`](CLAIM.md); the red-team rounds are in [`REDTEAM.md`](REDTEAM.md).

## Grade: none

Against the skill's bar (`references/bar.md`):

| Item | State | Evidence |
|---|---|---|
| Bronze: `CLAIM.md`, cited spec, spec on vectors, claims and `theorem_names`, pins | met, with one caveat | `CLAIM.md`, `Spec/`, `comparator.json`, `README.md`. Whole verifications are checked compiled (`#guard`), not by `decide`: about 160 Keccak calls each |
| Bronze: per-PR CI green | **not met** | no CI run exists: nothing is pushed, and the `extract` job cannot run until solana-winternitz 0.4.0 is published. The same gates pass in the Linux sandbox (below) |
| Silver: Lean reads the shipped artifact, regenerated and diffed in CI | met locally | `extract.sh` extracts this crate with the solana-winternitz code it calls; red-team rounds 1 to 3 regenerated it byte for byte |
| Silver: claims in strong form | met | claims 1 and 2: every input, no hypotheses |
| Silver: external models checked against Rust on edge cases | partly | rounds 1 to 3 ran 46, 12 and 56 boundary inputs through Rust, the extraction and the spec; not a gate |
| Silver: coverage allowlist | not met | the byte wrappers are extracted and unclaimed |
| Silver: `.so` differential in CI | not met | round 3 ran both sBPF builds on 67 inputs by hand |
| Gold: two consecutive clean red-team rounds | met | rounds 2 and 3 |
| Gold: nightly paranoid comparator and mutation run | not met | no CI; round 1 ran `--paranoid` once in the sandbox |

## Gates

Run in the Linux sandbox (`fv-linux-gates.sh`) on the commit named in the first line:

```
== 67ab9df
== lake env lean --run fv_witness.lean
fv_witness: every hypothesised claim in comparator.json has a matching witness
-- ok: lake env lean --run fv_witness.lean
== lake comparator
Lean default kernel accepts the solution
Your solution is okay!
-- ok: lake comparator
== lake env lean --run fv_axioms.lean
fv_axioms: 895 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]
-- ok: lake env lean --run fv_axioms.lean
```

`lake check` is replaced by `fv_axioms` in Aeneas repos (the skill's `ci.md`).

## Claims

As stated in `Claims/SolanaXmss.lean`, all proven under `Proofs/`:

| # | Theorem | Says |
|---|---|---|
| 1 | `verify_correct` | `VerifyingKey::verify` never panics and returns `Ok` exactly when the spec's Ver accepts |
| 2 | `leaf_index` | `Signature::leaf` is the first four bytes big-endian, and `verify` refuses every index of 256 or more |
| 3 | `path_complete` | in the spec, the authentication path of any leaf climbs to the root |

The Winternitz leaf and node under claim 1 are proven here too: solana-winternitz's
correspondence lemmas are re-checked against this crate's own extraction of that code.

## Red team

Three rounds. Every claim is approved as stated. Round 1 had twelve findings, fixed or
written into `CLAIM.md`; rounds 2 and 3 had no new finding against a claim and no new
mutation survivor. Mutants: round 1 killed 14 of 17 Rust and 18 of 18 spec mutants (the
three Rust survivors, a `cfg` fork, the dependency's level-0 assertion and the host hash,
are in `CLAIM.md`); round 3 killed 14 of 14 new ones. Approved by: red team (Claude).
Leo: not yet.

## Build time

Clean `lake build` of `formal/` (Mathlib and Aeneas prebuilt), Apple Silicon: 32 s wall.
No build-time pass was needed.
