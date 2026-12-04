# Red team

## Round 1: claims, proofs, link and the copy mechanism

- Date: 2026-12-04
- Target: `457a2a1` (HEAD, `feat/target-sum-388`) plus the uncommitted `[patch.crates-io]`
  block in `Cargo.toml` and its `Cargo.lock`. `src/`, `tests/`, `program/` and `Cargo.toml`
  are identical between `deb5d5a` (the identity `CLAIM.md` names) and HEAD
  (`git diff --stat deb5d5a HEAD -- src Cargo.toml Cargo.lock tests program` is empty).
  Dependency: the sibling checkout `../solana-winternitz` at `e5507da`, clean tree.
- Paper: `dkkw25.txt` (ePrint 2025/055) read: Constructions 1, 2, 3, Lemma 1, §7.1
  eqs. (17)–(19), §7.2.
- Scope: what is specific to XMSS (`Spec/Xmss.lean`, `Claims/SolanaXmss.lean`, both proofs,
  `extract.sh` and the copy mechanism, the extraction including the dependency, vectors).
  The copied Winternitz files were treated as reviewed by the sibling's rounds, except
  where the copy itself is the question.
- Nothing was edited in either repo except this file. Every build, mutant and probe ran in
  scratch copies; `git status` here still shows only the two pre-existing `Cargo.*` edits.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | `verify_correct` | **Approve.** |
| 2 | `path_complete` (+ `.witness`) | **Approve the statement.** The prose around it says more than it does (R1-9). |

Reasons:

- **1.** Equality over every `[u8; 41]`, `[u8; 32]`, `[u8; 1041]`, no hypotheses,
  `Result.ok` on the left (no panic, no overflow, termination), both outcomes pinned. This
  is the unconditional invariant. `VerifyingKey.verify` resolves to the XMSS function
  (`Funs.lean:822`, source `src/lib.rs`), not the Winternitz one that the same extraction
  contains. `octets` is injective. `Spec.Xmss.verify` is Construction 3 Ver with
  Construction 1 VerPath: `X := Th(P, tweakmt(0, ep), pk_ep)` is inside `Winternitz.leaf`;
  at level `l` the node is left when `î mod 2 = 0`, the tweak is `tweakmt(l + 1, ⌊î/2⌋)`;
  the result is compared with all 23 bytes of the root. Checked against the paper line by
  line, by an independent implementation (lane 5) and by 18 spec mutants.
- **2.** Lemma 1 for the inner tree of the spec. Both hypotheses are necessary: evaluating
  the two sides with 22-byte leaves, with `leaf = 256`, or with 255 leaves gives `false`
  each time (and `true` at the stated lengths). No boundary input the hypotheses admit is
  excluded (`leaf = 0` and `255` are inside).

Deviations from the paper that the spec carries: the epoch is counted from 0 and travels
inside the signature (`ep ‖ ρ ‖ σ ‖ path`) where Construction 3 hands `ep` to Ver as its own
argument; the verifier refuses `ep ≥ 2^8`. Both are harmless (the epoch is bound by every
tweak) but `CLAIM.md` says "None against the paper" without naming the first; the replay
note covers its consequence.

### Lane 1: gates

| Gate | Outcome |
|---|---|
| `python3 fv_init.py .. --check` | `fv_init: in sync` (scratch copy) |
| `lake build` | `Build completed successfully (3622 jobs)` (scratch copy on macOS, and Linux VM on `457a2a1`) |
| `lake comparator` | macOS: blocked (`bwrap` needs Linux namespaces). Linux VM (`fv-linux-gates.sh`, committed HEAD `457a2a1`): `Lean default kernel accepts the solution`, `Your solution is okay!` |
| `lake comparator --paranoid` | Linux VM: nanoda, con-leche, con-ron (7143 declarations each) and the default kernel accept; `Your solution is okay!` |
| `fv_witness` | `every hypothesised claim in comparator.json has a matching witness` |
| `fv_axioms` | `888 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]` |
| `lake check` | Not run: replaced by `fv_axioms` in Aeneas repos (`ci.md`). |
| Aeneas regeneration and diff | `extract.sh <scratch>` with Aeneas `d86aa34c`, sibling `e5507da`: all seven generated files byte-identical to the repo. |
| Spec vectors | 11 `#guard`s on the spec and 11 on the extracted code pass in the build. `Spec/Vectors.lean` is byte-identical to `tests/vectors.json` (23 definitions, checked by script). |
| Trusted-side guard | CI never ran. The guard's `git diff` was simulated in a scratch clone: edits to `Spec/Xmss.lean`, `Spec/Keccak.lean`, `Spec/Vectors.lean`, `FunsExternal.lean`, `Claims/SolanaXmss.lean`, `comparator.json` are listed (label required); `Funs.lean` is exempt as designed; `extract.sh`, `lakefile.toml`, `lake-manifest.json`, `fv_axioms.lean`, `fv.yml`, `Cargo.toml` are not listed (R1-10). |
| `.so` differential | Does not exist (`CLAIM.md` lists it as missing for Silver). |
| A CI run | None exists; the `extract` job cannot run as written (R1-5). |

### Lane 2: claims

Verdicts above. Spec hygiene: no `implemented_by`, `extern`, `partial`, `unsafe`, `opaque`
or `native_decide` under `Spec/`, `Claims/`, `Proofs/`; `permitted_axioms` is the standard
three; `Spec.Xmss.verify` depends on those three only. `Spec.Xmss` is structurally
recursive, but apart from one `decide` on `beNat` nothing in it is evaluated by the kernel
(disclosed in `CLAIM.md`). Names: R1-9. Missing claim: R1-2.

### Lane 3: link and coverage

- **Extraction reproduces** from the working tree and the sibling at `e5507da`. It does not
  reproduce from any commit alone (R1-3).
- **Entry points without a claim.** `Signature::leaf` (R1-2). The byte wrappers
  (`from_bytes`, `from_slice`, `as_bytes`, `to_bytes`, `into_bytes`, `TryFrom`, `AsRef`,
  `parameter`) are extracted and unclaimed, disclosed. `ref_from_bytes` is excluded from
  extraction and has a trusted-base line; no Miri or Kani harness.
- **`cfg` variants.** Charon extracts the host expansion. Today the only fork on the verify
  path is `hashv` (trusted, listed). A new fork would not be noticed (R1-1).
- **External models.** The XMSS extraction needs six externals (template kept in a scratch
  regeneration): five `core` functions and `hashv`. The copied file models seven (R1-11).
  The models and Aeneas's own `from_be_bytes` / `try_from` were exercised against the real
  Rust: 46 boundary inputs (every field boundary of the leaf-128 vector bit-flipped, leaf
  indices `0x100`, `0x1ff`, `0x10000`, `0x01000000`, `0x80000000`, `0xffffffff`, key bytes
  0, 22, 23, 40, all-zero and all-`0xff` inputs) run through `cargo run --release` and
  through the extracted `VerifyingKey.verify` and `Spec.Xmss.verify`: 46 of 46 agree.
- **Vectors.** `Spec/Vectors.lean` has no generator in the repo (R1-8).
- **The copy.** See R1-4, R1-5, R1-6.

### Lane 4: bug-class walk

| # | Class | Applies | Caught by / status |
|---|---|---|---|
| 1 | Missed carry | No: no limb arithmetic. | — |
| 2 | Hand-rolled overflow check | No. | — |
| 3 | Lazy reduction overflow | No. | — |
| 4 | Non-canonical output | No: fixed-width bytes compared bytewise; the 23-byte root comparison is inside claim 1 (mutant `root_cmp_trunc` killed). | — |
| 5 | Rounding direction | No: shifts and `& 1` only, inside claim 1. | — |
| 6 | `cfg` fast path forks proven code | Yes: `hashv`; and any future fork. | `hashv`: trusted base. A fork in `verify`: nothing. **R1-1.** |
| 7 | Host vs sBPF lowering | Yes. | No `.so` differential (disclosed). The sBPF test uses its own signatures, not `vectors.json`. |
| 8 | Release-mode wrap | Yes: `i as u8 + 1`, `level - 1`, `PATH + i * ELEMENT_LEN`, `leaf >> level`. | Claim 1: `Result.ok` on every input. |
| 9 | OOB / pointer UB | Yes: `ref_from_bytes`, on-chain `hashv`. | Trusted-base lines; no harness. Example program's bitmap index rests on R1-2. |
| 10 | Under-constrained circuit | No. | — |
| 11 | Value not absorbed | No transcript. Analogue read off the spec: `ep` is in the chain, leaf and message tweaks and selects every node index; ρ, σ, path and all of `pk` reach a hash or the comparison. 30 single-bit flips across every field are rejected by Rust, spec and extraction. | Claim 1. |
| 12 | Completeness break | Yes. | Claim 2 for the spec's path; six accepting vectors; the shipped signer has no link (R1-9). |
| 13 | LLVM miscompilation | Yes (`opt-level = 3`, `lto = "fat"`). | Trusted base. |
| 14 | Trusted constant table | No tables in this crate. | — |
| 15 | Spec bug | Yes. | `Spec.Xmss`: 11 compiled vectors, an independent verifier (lane 5), and claim 1 ties it to the code. Gaps: R1-6, R1-7. |
| 16 | False lemma in an admitted module | Yes. | `lake comparator` (and `--paranoid`) and `fv_axioms`, both green. |
| 17 | Vacuous claim | Yes. | `fv_witness` green; claim 1 has no hypotheses. |
| 18 | Hypothesis excludes the buggy inputs | Yes. | Claim 1: none. Claim 2: both necessary; nothing discharges them at an entry point because the claim is about the spec only (R1-9). |
| 19 | Invented axioms | Yes. | `permitted_axioms` standard; guard lists `comparator.json` (simulated). |
| 20 | Claim about the wrong object | Yes. | Regeneration identical. Open: R1-1, R1-2, R1-3, R1-4. |
| 21 | Translator bug | Yes. | Charon and Aeneas pinned and trusted; extraction agrees with the real Rust on 11 vectors and 46 boundary inputs. |

### Lane 5: break it

All in scratch copies; each mutant re-extracted (Rust) and rebuilt with `lake build Spec Proofs`.

**Rust mutants** (17). Killed by `verify_correct` (and by `ExtractedVectors` where marked V):
`leaf > LEAVES`; range check removed; side bit flipped (V); `index = leaf >> (level - 1)` (V);
loop to `HEIGHT - 1` (V); `from_le_bytes` (V); root compared on 22 bytes; final `Err` → `Ok`
(V); sibling offset from `ELEMENTS` (V); `else` branch order (V). Dependency mutants killed by
the copied `Lemmas.lean` and `ExtractedVectors`: tree tweak index little-endian;
`TARGET_SUM = 387`; `tree_tweak(0, 0)` for leaves; chain position `k` for `k + 1`.

Survivors:

| Mutant | Outcome | Status |
|---|---|---|
| `#[cfg(target_os = "solana")] if signature.0[0] == 0xff { return Ok(()); }` at the top of `verify` | Extraction changes in source-line comments only; build green | **R1-1** |
| `assert!(level != 0)` removed from `primitives::node` | Build green here | Covered by the sibling's `node_level_zero`, not by this repo; `verify` never passes level 0 (claim 1). R1-11. |
| host `hashv` hashes only the first slice | Extraction unchanged | By design: `hash.rs` is opaque and in the trusted base. |

**Spec mutants** (`Spec/Xmss.lean`, 18). All killed. By vectors and proof: height 9, side
swapped, level `i`, index `leaf >>> i`, path offset 856, salt offset 3, elements length 827,
`beNat` little-endian, leaf from the low byte only, parameter offset 24, `none => true`. By
the proof only: `leaf ≤ 2 ^ height`, range check dropped, root compared on 22 bytes (R1-7);
and the four Gen-side mutants (`authPath` without the xor, `parents` level, `parents`
children swapped, `root` at index 1), killed by `path_complete` alone (R1-9).

**Copied-spec mutants.** `targetSum = 387`: killed (lemmas, vectors). `rhoOffsets` over 23
steps: killed by the vectors only, as expected (the proofs hold for any hash). Keccak
padding branch `q = 1` (`0x81` → `0x80`): **survives** (R1-6).

**Counterexamples.** An independent verifier written from the paper with its own
Keccak-f[1600] (Python, no shared code with the crate or the spec) agrees with
`vectors.json` on all 11 cases and with the shipped Rust (`cargo run --release`) on 271
boundary inputs (the lane 3 mutations applied to all six valid vectors): 7 accept, 264
reject, no disagreement. `.so` not evaluated.

**ZK**: not applicable.

### Findings

**R1-1. A `cfg(target_os = "solana")` fork in `verify` passes every Lean gate.**
Confirmed, medium. Reproducer (scratch): insert at the top of `VerifyingKey::verify`

```rust
#[cfg(target_os = "solana")]
if signature.0[0] == 0xff {
    return Ok(());
}
```

run `extract.sh`, `lake build Spec Proofs`: green. `Funs.lean` differs only in `Source:`
line numbers, and the guard exempts that file. The claims are about the host expansion of
the source; what ships is the sBPF expansion. No such fork exists today. Cheapest closing
gate: run `tests/vectors.json`, negatives included, through the built `.so` (the Silver
item already listed), or fail CI on any `cfg` in `src/lib.rs` and the sibling's
`primitives.rs`. Until then "What the claims do not say" should say it. Bug class 6, 20.

**R1-2. `Signature::leaf` is in the threat model and has no claim.** Confirmed, medium.
`CLAIM.md` lists it as an entry point whose wrong answer breaks one-time security.
`Claims/SolanaXmss.lean` and `comparator.json` do not mention it. `program/src/lib.rs`
indexes its bitmap with `signature.leaf()` after `verify` and relies on the bound
("Verification checks the leaf bound before it is used to index the bitmap"). The facts
are proven as internal lemmas (`sig_leaf_spec`, and the bound inside `verify_spec`) but
are not statements comparator checks. Missing: `Signature.leaf sig = ok r` with
`r.val = beNat ((octets sig).take 4)`, and `verify pk m sig = ok (Ok ()) → r.val < 256`.
Bug class 20.

**R1-3. The source identity does not name what was extracted.** Confirmed, medium.
`CLAIM.md`: `deb5d5a` "with solana-winternitz resolved by the temporary
`[patch.crates-io]` path override to the local checkout". The override is uncommitted
(`git status`: ` M Cargo.toml`, ` M Cargo.lock`); at HEAD `Cargo.toml` requires 0.4.0,
`Cargo.lock` pins 0.3.0 from the registry, and crates.io has 0.3.0 only, so neither
`deb5d5a` nor `457a2a1` resolves on its own. The dependency has no hash in `CLAIM.md`; I
reproduced the extraction with `e5507da`. Name it. Bug class 20.

**R1-4. `extract.sh` takes the Rust from one place and the trusted Lean from another, and
never compares them.** Confirmed, medium. Charon reads what Cargo resolves (`$wsrc`); the
specs, `FunsExternal.lean` and `Lemmas.lean` are copied from `$WINTERNITZ/formal`.
Reproducer: a second checkout with `TARGET_SUM = 300` in `src/primitives.rs` and a changed
`formal/Spec/Keccak.lean`, passed as `WINTERNITZ`: `extract.sh` exits 0, `Funs.lean` is
the Cargo-resolved code, `Spec/Keccak.lean` is the other checkout's. In CI the two are
different places by construction (`path: solana-winternitz` inside the repo against the
`../solana-winternitz` patch, later the crates.io tarball, whose `include` has no
`formal/`). The lemmas are re-proven against the extraction, so a Rust difference that
matters is loud; a difference in the trusted copies is not. One line closes it:
`diff -r "$wsrc/src" "$WINTERNITZ/src"` in `extract.sh`. Bug class 20, 21.

**R1-5. The CI check that keeps the copies honest has never run and cannot run as
written.** Suspected (read from `.github/workflows/fv.yml` and `Cargo.toml`, not executed).
With the patch committed, `../solana-winternitz` does not exist on the runner; without
it, 0.4.0 is not published. The job follows the mutable branch `feat/target-sum-388`
(disclosed). Once pinned to a tag, a later fix to the sibling's specs or external models
never reaches this repo and nothing turns red: the copy goes stale silently. `git diff
--exit-code` also ignores untracked files, so a file `extract.sh` newly generates is not
seen. A nightly diff against the sibling's default branch would alert on staleness.

**R1-6. In this repo the copied Keccak spec is pinned on four input lengths only.**
Confirmed, low. Mutant: `Spec/Keccak.lean:101`, `if q = 1 then m ++ [0x81]` → `[0x80]`;
`lake build Spec Proofs` green. `hashv` is modeled as the same `keccak256`, so
`verify_correct` holds for any hash function, and the XMSS vectors hash 48, 70, 80 and
852 bytes, never 135 mod 136. The sibling's kernel-checked OpenSSL vectors
(`Spec/Vectors/Keccak.lean`) are not copied. What protects the file is byte identity with
the sibling, which only R1-5's job checks. Adding that vectors file to the `cp` line pins
it locally. Bug class 15.

**R1-7. Three verifier checks are pinned by the proof and by no vector.** Confirmed, low.
Spec mutants `range dropped`, `leaf ≤ 2 ^ height`, `root on 22 bytes` pass all 11
`#guard`s; Rust mutants `leaf > LEAVES`, `range check removed`, `root on 22 bytes` pass
`ExtractedVectors`. The case named "leaf 256 is out of range" is rejected with or without
the range check. The Rust is covered by claim 1; the TypeScript package is verified
against these same vectors only and is out of scope of every claim. Two vectors close it:
one valid signature with the last root byte flipped in the key, and one signature at
`ep = 256` under a key whose root is set to what the climb computes (accepted exactly when
the range check is missing). Bug class 15.

**R1-8. `Spec/Vectors.lean` has no generator, and the cited independent verifier is not
in the repo.** Confirmed, low. `README.md` calls the file generated; no script produces it
and no job diffs it against `tests/vectors.json`, so the two are hand-maintained copies of
one fact. They agree today. `CLAIM.md` and `Spec/Vectors/Xmss.lean` cite "an independent
Python and OpenSSL verifier"; none is in either repo. My own agrees (lane 5), so the
sentence is true, but it is not reproducible from the tree.

**R1-9. Claim 2's prose says more than its statement.** Note. "Ver is not stricter than
Gen" is stated for `climb` against `root`, both spec-only. `Spec.Xmss` has no `sign` and
no theorem that an assembled signature makes `Spec.Xmss.verify` true; the composition
with the sibling's `complete` is prose (disclosed), and `complete` is not re-checked
against this extraction (only `Lemmas.lean` is copied). The spec's Gen has no link to the
shipped signer (`src/hazmat.rs:70-88`, `103-123`) and no vector: `parents`, `layer`,
`root`, `authPath` are pinned only relative to `climb`. The hypothesis `l.length = 23` is
dischargeable by the length of `leafHash` but no theorem does it.

**R1-10. The guard does not cover what selects the proven object.** Suspected for CI,
confirmed for the diff it computes (simulated). Unlisted: `extract.sh` (`--opaque`,
`--exclude`, the `sed` rewrites; in the trusted base), `Cargo.toml` and `Cargo.lock` (which
dependency source is extracted), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`,
the gate scripts, and `fv.yml` (including the sibling `ref`). Same as the sibling's R1-7;
the `Cargo.*` and `ref` parts are specific to this repo. Bug class 19, 21.

**R1-11. Trusted-base inaccuracies.** Note. `FunsExternal.lean` carries
`split_first_chunk`, which this extraction does not use (its template lists five `core`
functions and `hashv`; `CLAIM.md` says six). The `hashv` model lacks the template's
`rust_fun` attribute, against the file's own header. `extract.sh` has five `sed` rules in
`retarget` plus one path rewrite; `CLAIM.md` says four. `Cargo.toml`/`Cargo.lock` and the
430 lines of `Spec/Vectors.lean` are not listed. The survivor `assert!(level != 0)` is
caught only in the sibling.

**R1-12. Wrong length in shipped docs.** Note. `src/lib.rs:96` and
`packages/xmss/src/signature.ts:10` say a signature is 1,037 bytes; `SIGNATURE_LEN` is
1041 (`src/tests.rs:80`, `Signature := Array U8 1041#usize`).

### Can the copy silently diverge?

Locally, yes: nothing but CI compares the copies with the sibling, `extract.sh` accepts
any `WINTERNITZ` (R1-4), and a changed Keccak copy passes every local gate (R1-6). In CI,
a changed copy is caught twice in principle (the `extract` diff and the label guard on
`Spec/`), but the job has not run, follows a branch, and after pinning will not see
sibling fixes (R1-5). The `sed` rewrites themselves fail loudly: a pattern that stops
matching leaves an import, namespace or `hashv` name that does not resolve, and the build
goes red. Today the copies are byte-identical to `e5507da` after `retarget`, and the
toolchain, manifest, lakefile and gate scripts are identical in both repos.

### Before approval

R1-2 (two short claims) and R1-3 (one hash in `CLAIM.md`) are cheap and block the claims
meaning what the threat model says. R1-1 needs either the `.so` vectors run or a line in
"What the claims do not say". R1-4 is one line in `extract.sh`. The rest can ride.
