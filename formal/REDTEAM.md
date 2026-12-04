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

## Round 2: the delta since round 1 (`leaf_index`, the `extract.sh` check, the vector generator)

- Date: 2026-12-04
- Target: `fb09513` (HEAD) plus the same uncommitted `[patch.crates-io]` block in
  `Cargo.toml` / `Cargo.lock`. Delta reviewed: `457a2a1..fb09513` (`1700252`, the doc
  comment, and `fb09513`). `.github/`, `Cargo.*`, `program/` and `tests/` did not change in
  that range.
- Dependency: the sibling checkout is at `c0f20cf`, clean tree. `CLAIM.md` names `092694f`.
  Between the two, `src/tests.rs`, `tests/vectors.json` and four files under `formal/`
  changed; none of them is extracted or copied (R2-1).
- Scope: the delta against R1-1 to R1-12, and claim 2. Claims 1 and 3 keep their round 1
  verdicts; their statements did not change (claim 3's doc comment did).
- Nothing was edited in either repo except this file. Every regeneration, build, mutant and
  probe ran in APFS clones under the scratch directory; `git status` here still shows only
  the two `Cargo.*` edits.

### Answer to the round's question

**No new confirmed finding against a claim, and no new mutation survivor.** Every survivor
and gap seen this round is one round 1 already recorded, and each is either closed or
written in `CLAIM.md` ("What the claims do not say" or the trusted base). What is new is
three notes about documentation (R2-1 to R2-3), none of which changes what a claim says or
what a gate checks.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | `verify_correct` | **Approve** (unchanged since round 1). |
| 2 | `leaf_index` | **Approve.** It is the statement R1-2 asked for. |
| 3 | `path_complete` (+ `.witness`) | **Approve** (unchanged; the prose now says "about the spec alone"). |

Claim 2, checked:

- **Object.** With full names printed, the statement is about `solana_xmss.Signature.leaf`
  and `solana_xmss.VerifyingKey.verify` (the XMSS functions, `Funs.lean:738`, `:822`),
  `Spec.Xmss.beNat` and `Spec.Bridge.octets`. The type in `Claims` and the type in `Proofs`
  print identically and have the same hash, for all four theorems (comparator's check, done
  by hand since comparator does not run on macOS).
- **Not vacuous.** No hypotheses. `r` is fixed by `Signature.leaf sig = ok r`, so the
  existential cannot be met by a convenient value. The premise `256 ≤ r.val` is met by a
  real input: `beNat (outOfRangeSignature.take 4) = 256` is kernel-checked in
  `Spec/Vectors/Xmss.lean`.
- **Not too weak.** Conjunct 1 is panic freedom. Conjunct 2 says the index is the same
  expression `beNat (sig.take 4)` that `Spec.Xmss.verify` feeds to the chain, leaf and tree
  tweaks, so two accepted signatures under one one-time key have the same `leaf()`; that
  is what a replay record needs. Conjunct 3 is the contrapositive of round 1's wording
  (`verify = ok (Ok ()) → r < 256`) with the returned error named; the two are equivalent
  because claim 1 makes `verify` total. The bound is tight: the vectors at leaf 255 and 254
  are accepted.
- **What it adds over claim 1.** Conjunct 3 follows from claim 1 and the spec; conjuncts 1
  and 2 do not. A `leaf()` that disagreed with what `verify` reads would leave claim 1 true
  and make claim 2 false (mutants below).
- **Name and prose.** `CLAIM.md` and the doc comment say what the statement says. The `256`
  is a literal, not `2 ^ height`; it matches the consumer's "256-entry record".
- **Axioms.** `propext`, `Classical.choice`, `Quot.sound`.

What claim 2 does not say, all already in `CLAIM.md`: that a caller records the index
(Replay), and that the example program's `signature.leaf() as usize` and bitmap arithmetic
are right (the program is not extracted; "From transaction bytes to `verify`").

### Round 1 findings: status

| Finding | Status | Evidence this round |
|---|---|---|
| R1-1 `cfg` fork passes every gate | **Disclosed, not closed.** | "A `cfg` fork" in "What the claims do not say". No gate was added; the round 1 mutant would still survive. No `cfg` on the verify path today (`src/lib.rs`, sibling `primitives.rs` read). |
| R1-2 `Signature::leaf` has no claim | **Closed.** | Claim 2, approved above; in `comparator.json`. |
| R1-3 source identity | **Closed**, with a new note. | Both hashes are named and the uncommitted patch is stated. `src/` here is identical at `1700252` and HEAD. The sibling hash is one test-only commit behind the checkout (R2-1); the extraction is byte-identical from either. |
| R1-4 Rust and trusted Lean from two places | **Closed for the Rust, disclosed for the Lean.** | A sibling copy with `TARGET_SUM = 300`: `extract.sh` exits 1. A sibling copy with identical `src/` and one changed line in `formal/Spec/Keccak.lean`: exits 0 and copies the changed file. `CLAIM.md` says the check is on `src/` and that the copies match "only as far as CI's `extract` job diffs them". |
| R1-5 the `extract` job cannot run | **Open, suspected, unchanged.** | `fv.yml` did not change. Partly disclosed ("follows a branch until 0.4.0 is tagged"; "a CI run" is listed as failing for Bronze). Not stated anywhere: with the patch committed the runner has no `../solana-winternitz`, and `git diff --exit-code` does not see untracked files. |
| R1-6 Keccak pinned on four lengths | **Closed.** | The sibling's `Spec/Vectors/Keccak.lean` is copied and imported. Round 1's survivor (`0x81` → `0x80`) is now killed: `Spec/Vectors/Keccak.lean:20:81: (kernel) application type mismatch`. |
| R1-7 three checks pinned by no vector | **Disclosed, not closed.** | "The range check and the root comparison" in "What the claims do not say". The two vectors were not added. Spec mutants `range dropped` and `leaf ≤ 2 ^ height` still pass every `#guard` and are killed by `verify_correct` only. |
| R1-8 no vector generator; verifier not in the repo | **First half closed, second half open.** | `vectors.py` reproduces `Spec/Vectors.lean` byte for byte, and `extract.sh` runs it. `CLAIM.md` and `Spec/Vectors/Xmss.lean` still cite an independent Python/OpenSSL verifier that is in neither repo. |
| R1-9 claim prose | **Closed.** | The doc comment and `CLAIM.md` now say "about the spec alone"; the missing spec Sign and the unextracted signer are in "What the claims do not say". |
| R1-10 guard coverage | **Open, unchanged, not disclosed.** | `fv.yml` did not change. `vectors.py` joins `extract.sh` as a trusted file the guard does not list. |
| R1-11 trusted-base inaccuracies | **Mostly closed.** | Line counts recounted and correct (59; 114, 110, 36; 39; 78; 43, 38; 33, 67). "Five of which this extraction uses" is right. Left: the `sed` count (R2-2), `hashv` without `rust_fun`, and the vector files and `Cargo.*` not in the table. |
| R1-12 wrong length in docs | **Closed.** | `1,041` in `src/lib.rs:96` and `packages/xmss/src/signature.ts:10`; no `1,037` left outside this file. |

Round 1 also noted, outside the numbered findings, that "None against the paper" does not
name the epoch travelling inside the signature. Unchanged.

**Regressions: none found.** The doc-comment commit does not move any extracted line
(`Funs.lean` regenerates identically). The new generated `Spec/Vectors.lean` differs from
round 1's only by its header and the `hex` / `ascii` helpers the Keccak vectors need.

### Lane 1: gates

| Gate | Outcome |
|---|---|
| `python3 fv_init.py .. --check` | `fv_init: in sync` |
| `lake build` (clone, with the repo's `.lake`) | `Build completed successfully (3626 jobs)`; nothing was rebuilt, so the repo's build is current with its sources. |
| `lake comparator`, `--paranoid` | **Not run by me**: `bwrap` needs Linux; run separately in the Linux sandbox. In its place: the `Claims` and `Proofs` types of the four theorems compared by hand (equal) and `#print axioms` on the three claims (standard three). That is weaker than comparator. |
| `fv_witness` | `every hypothesised claim in comparator.json has a matching witness` (claim 2 has no hypotheses, so needs none). |
| `fv_axioms` | `895 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]` |
| `lake check` | Not run: replaced by `fv_axioms` in Aeneas repos. |
| Regeneration and diff | `extract.sh <scratch>` with Aeneas `d86aa34c`: all nine generated files (`Types`, `Funs`, `FunsExternal`, `Keccak`, `Winternitz`, `Bridge`, `Vectors`, `Vectors/Keccak`, `Lemmas`) byte-identical to the repo, with the sibling at `c0f20cf` and again with `git archive 092694f`. |
| Spec vectors | 11 + 11 `#guard`s and the five kernel-checked Keccak vectors pass in the build. |
| Hygiene | No `implemented_by`, `extern`, `partial`, `unsafe`, `opaque`, `native_decide` or `axiom` under `Spec/`, `Claims/`, `Proofs/`; `sorry` only in `Claims/`. |
| Trusted-side guard | Not rerun: `fv.yml` is unchanged, so round 1's simulation stands. The new `Spec/Vectors/Keccak.lean` is under a listed path. |
| `.so` differential, a CI run | Still do not exist. |

### Lane 2: claims

Verdicts above. `permitted_axioms` is the standard three.

### Lane 3: link and coverage

- **Entry points.** `verify` and `leaf` both have claims now. The byte wrappers and
  `ref_from_bytes` are as in round 1 (disclosed).
- **Identity.** See R1-3 and R2-1.
- **`extract.sh` check.** See R1-4. When it refuses, it has already written `Types.lean`
  and `Funs.lean` to the destination with absolute paths in their comments (57 in the
  probe) and copied nothing; run in place, a refusal leaves a dirty tree. Harmless, the
  exit code is 1.
- **`vectors.py`.** Names are bound to cases by position (`NAMES`), and `valid` goes into a
  doc comment only; the expected results live in the hand-written guards. A reordered or
  re-flagged `vectors.json` changes `Spec/Vectors.lean`, which the `extract` job's diff
  would show once that job runs (R1-5).
- **External models.** `Signature::leaf` in the real Rust (`cargo run --release`, a scratch
  example), in the extraction and as `beNat` in the spec, on 12 index encodings (0, 1, 128,
  255, 256, 511, `0xff00`, `0x10000`, `0x01000000`, `0x01000005`, `0x80000000`,
  `0xffffffff`): 12 of 12 agree, and `verify` rejects in all three.

### Lane 4: bug-class walk

Rows whose status changed since round 1; every other row stands as written there.

| # | Class | Status now |
|---|---|---|
| 6 | `cfg` fork | Still nothing catches a fork in `verify`; now disclosed (R1-1). |
| 9 | OOB / pointer UB | The example program's bitmap index now rests on claim 2 rather than on an internal lemma. `ref_from_bytes` and the program itself: unchanged, trusted and unextracted. |
| 15 | Spec bug | The Keccak copy is pinned in this repo by five kernel-checked OpenSSL vectors, including both padding branches (R1-6 closed). R1-7 disclosed. |
| 18 | Hypothesis excludes the buggy inputs | Claim 2 has none. |
| 20 | Claim about the wrong object | R1-2 closed, R1-3 closed, R1-4 closed for the Rust. R1-1 disclosed. |
| 21 | Translator bug | Plus the 12 `leaf` probes above. |

### Lane 5: break it

Each mutant in its own clone; Rust mutants re-extracted, then `lake build Spec Proofs`. An
unmutated control clone regenerates with no diff and builds green.

| Mutant | Outcome |
|---|---|
| Rust: `leaf()` reads `from_le_bytes`, `verify` reads big-endian inline | Killed: `verify_correct.lean:48:72: unsolved goals` (`sig_leaf_spec`, the lemma that is conjunct 2). Claim 1 stays true under this mutant; claim 2 is false at `00 00 00 01`. |
| Rust: `leaf()` returns the index `& 0xff`, `verify` reads it whole inline | Killed, same place. Claim 2 is false at `00 00 01 00`. |
| Rust: `leaf > LEAVES` | Killed: `verify_correct.lean:142:77`. |
| Spec: Keccak pad `0x81` → `0x80` (round 1's survivor) | **Killed** by `Spec/Vectors/Keccak.lean:20`. |
| Spec: range check dropped; `leaf ≤ 2 ^ height` | Killed by `verify_correct` only; every vector passes. Recorded (R1-7, `CLAIM.md`). |
| `extract.sh`: sibling with a different `src/` | Refused, exit 1. |
| `extract.sh`: sibling with the same `src/`, different `formal/Spec/Keccak.lean` | Accepted. Recorded (R1-4, `CLAIM.md`). |

The first two Rust mutants fail in the proof script of the shared lemma, before
`leaf_index.lean` is reached, so the build does not by itself show that the *statement*
rejects them; the counterexamples do.

Not rerun: round 1's 17 Rust and 18 spec mutants, its 271-input independent verifier, and
its `cfg` survivor. **`.so`**: not evaluated. **ZK**: not applicable.

### Findings

**R2-1. The sibling hash in `CLAIM.md` is one test-only commit behind what was extracted.**
Confirmed, note. `CLAIM.md` names `092694f`; the checkout Cargo resolves is `c0f20cf`.
`git diff --stat 092694f c0f20cf -- src` shows `src/tests.rs` only, so `extract.sh`'s own
`diff -r` would refuse one against the other, though nothing extracted or copied differs
(regenerated from both, byte-identical). Name the commit that is checked out, or say the
identity is "`src/` minus tests".

**R2-2. `CLAIM.md` counts five `sed` rewrites; there are six.** Confirmed, note. `retarget`
has five rules and the source-path rewrite is a sixth. Round 1 said so (R1-11); the count
went from four to five.

**R2-3. `README.md`'s layout table does not list `Spec/Vectors/Keccak.lean`.** Confirmed,
note. It is a copied file ("never edit") like the three specs, and the table is where a
reader learns which files those are.

### Before approval

Nothing in this round blocks the three claims. Still owed from round 1, in order of weight:
a CI run of `fv.yml` at all (R1-5, and with it the guard, R1-10); the `.so` run of
`tests/vectors.json`, which closes R1-1 instead of disclosing it; the two vectors of R1-7.
R1-5's two unstated parts and R1-10 are the only round 1 items that are neither closed nor
written in `CLAIM.md`.

## Round 3: the round 2 notes, and a fresh pass over the claims, the spec and the link

- Date: 2026-12-04
- Target: `f6ded11` (HEAD) plus the same uncommitted `[patch.crates-io]` block in
  `Cargo.toml` / `Cargo.lock`. `git diff --stat fb09513 HEAD` lists `formal/CLAIM.md`,
  `formal/README.md` and `formal/REDTEAM.md` only: nothing on the trusted side, in the
  proofs, the extraction, `extract.sh`, the workflow or `src/` changed since round 2.
- Dependency: the sibling checkout at `12e6f3c`, clean tree, which is the hash `CLAIM.md`
  now names.
- Paper: `dkkw25.txt` reread for this round: Constructions 1, 2, 3, 6, Lemmas 1 and 2,
  §7.1 eqs. (17)–(19), §7.2.1.
- Nothing was edited in either repo except this file. Every regeneration, build, mutant and
  probe ran in APFS clones under the scratch directory; `git status` here still shows only
  the two `Cargo.*` edits.

### Answer to the round's question

**No new confirmed finding against a claim, the spec or the extraction link, and no new
mutation survivor.** 14 new mutants (8 spec, 6 Rust) are all killed, and 67 inputs, 56 of
them built for this round to reach checks the committed vectors do not, give the same
answer in an independent verifier, the host build, the sBPF program (v0 and v3), the
extracted Lean and the spec.

Two things are not new but are still **not written in `CLAIM.md`**, so they are named here
rather than counted as findings of this round: one part of R1-5 and two parts of R1-10
(R3-1, R3-2 below). Both are about CI, which has never run; neither changes what a claim
says.

### The round 2 notes (`f6ded11`) against R2-1 to R2-3, R1-5 and R1-10

| Item | Status | Evidence |
|---|---|---|
| R2-1 sibling hash one commit behind | **Closed.** | `CLAIM.md` names `12e6f3c…`; `git -C ../solana-winternitz log -1` is `12e6f3c`, tree clean; the regeneration below used it. |
| R2-2 `sed` count | **Closed.** | "six `sed` rewrites": five rules in `retarget` (`extract.sh:37-41`) and the path rewrite (`:28`). |
| R2-3 README row | **Closed.** | `README.md:13` lists `Spec/Vectors/Keccak.lean` as copied, never edit. |
| R1-5 the `extract` job | **Disclosed, one part left.** | "CI's `extract` job has never run and cannot until solana-winternitz 0.4.0 is published" and "once it follows a tag, a later fix … reaches this repo only when the copy is regenerated by hand" are both accurate against `fv.yml` and `Cargo.toml`. Not written: the job's `git diff --exit-code` does not see untracked files (R3-2). |
| R1-10 guard coverage | **Disclosed, two parts left.** | The new bullet matches the guard's path list for everything it names. It omits the gate scripts and says `Spec/` where two files under it are exempt (R3-1). |

Other lines of `CLAIM.md` rechecked: every line count in the trusted-base table (59; 114,
110, 36; 39; 78; 43, 38; 33, 67; 5) is right; "six `core` functions, five of which this
extraction uses" is right (`split_first_chunk` does not occur in `Funs.lean`). The status
line says "round 2 with no new finding"; round 2 had three notes, and the Approval section
words it correctly ("no new finding against a claim").

Still open from earlier rounds and unchanged by `f6ded11`: R1-1 and R1-7 (disclosed, not
closed); R1-8's second half (the "independent Python/OpenSSL verifier" cited in `CLAIM.md`
and `Spec/Vectors/Xmss.lean` is in neither repo); R1-11's leftovers (`hashv` without
`rust_fun` against the file's own header; the vector files and `Cargo.*` not in the
trusted-base table); "None against the paper" does not name the deviations (below).

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | `verify_correct` | **Approve.** |
| 2 | `leaf_index` | **Approve.** |
| 3 | `path_complete` (+ `.witness`) | **Approve.** |

Reread from the statements and the paper, not from rounds 1 and 2:

- **1.** No hypotheses, `Result.ok` on the left, both outcomes named, over every
  `[u8; 41]`, `[u8; 32]`, `[u8; 1041]`. `Spec.Xmss.verify` against Construction 3 Ver and
  Construction 1 VerPath: offsets 4, 29, 857 and lengths 25, 828, 184 add up to 1041; `P`
  is `pk.drop 23`; the leaf is `Th(P, tweakmt(0, ep), ends)`; going to level `l + 1` the
  node is left when bit `l` of `ep` is 0 and the tweak is `tweakmt(l + 1, ⌊ep / 2^(l+1)⌋)`;
  the result is compared with 23 bytes of the key. The paper counts epochs and chains from
  1 (`[L]`, `[v]`) and leaves from `i − 1`; the crate counts all three from 0, carries `ep`
  inside the signature, uses Keccak-256 where §7.2 says SHA-3, and writes `ep`
  little-endian in the message tweak only. Each keeps the tweak maps injective and
  disjoint (the four hash inputs have lengths 48, 70, 852 and 80); none is named under
  "Findings: None against the paper".
- **2.** No hypotheses; `r` is fixed by `Signature.leaf sig = ok r`. Conjunct 2 is what
  both known consumers need: the example program indexes its bitmap with `leaf()` after
  `verify`, and Vector (`programs/vector/src/schemes/xmss.rs` at `1c7ad66`, outside this
  tree) compares `leaf()` with a stored lowest unused leaf before `verify` and stores
  `leaf() + 1` after it. Vector keeps a high-water mark, not a 256-entry record; the claim
  covers it all the same.
- **3.** Lemma 1 for the spec's tree over already-hashed 23-byte leaves, which is what
  `Winternitz.leaf` returns. Hypotheses as in round 1; the witness matches their shape.

Spec hygiene: no `implemented_by`, `extern`, `partial`, `unsafe`, `opaque`,
`native_decide` or `axiom` under `Spec/`, `Claims/`, `Proofs/`; `sorry` only in `Claims/`.
`permitted_axioms` is the standard three.

### Lane 1: gates

| Gate | Outcome |
|---|---|
| `python3 fv_init.py .. --check` | `fv_init: in sync` |
| `lake build` (clone, with the repo's `.lake`) | `Build completed successfully (3626 jobs)` in 5 s; nothing rebuilt, so the repo's build is current with its sources. |
| `lake comparator`, `--paranoid` | **Not run by me**: `bwrap` needs Linux; run separately in the Linux sandbox. In its place, weaker: the types of the four theorems in `Claims` and in `Proofs` print identically with `pp.explicit` and have equal hashes (1465634632, 1110225463, 2382175401, 500560293), and `#print axioms` gives the standard three for the claims and `propext` alone for the witness. |
| `fv_witness` | `every hypothesised claim in comparator.json has a matching witness` |
| `fv_axioms` | `895 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]` |
| `lake check` | Not run: replaced by `fv_axioms` in Aeneas repos. |
| Regeneration and diff | `extract.sh <scratch>` with Aeneas `d86aa34c` and the sibling at `12e6f3c`: all nine generated files byte-identical to the repo. |
| Spec vectors | 11 + 11 `#guard`s and the five kernel-checked Keccak vectors pass in the build. All eleven signatures are 1041 bytes and all messages 32, so no negative case passes on a wrong length (`arr` in `ExtractedVectors` would turn one into zeros). |
| Trusted-side guard | CI has never run. The guard's `git diff` simulated in a scratch `git clone` with one blank line added to 23 files: it lists `Spec/Xmss.lean`, `Spec/Vectors.lean`, `Spec/Vectors/Keccak.lean`, `Spec/ExtractedVectors.lean`, `FunsExternal.lean`, `Claims/SolanaXmss.lean`, `comparator.json`. Not listed: R3-1. |
| `.so` differential | Does not exist as a gate. Run by hand this round (lane 5). |
| A CI run | None exists. |

### Lane 2: claims

Verdicts above.

### Lane 3: link and coverage

- **Identity.** `src/` here is identical at `1700252` and HEAD; the sibling's `src/` is
  the one Cargo resolves (`extract.sh`'s own `diff -r` passes) and regenerates the
  extraction byte for byte.
- **Entry points.** `verify` and `leaf` have claims. The byte wrappers and
  `ref_from_bytes` are as before (disclosed). Charon reads the default features, which is
  what the on-chain build uses (`sign` is host-only).
- **`cfg`.** `src/lib.rs` and the sibling's `primitives.rs` have no `cfg` on the verify
  path; the only fork is `hash.rs` (trusted). R1-1 stands as disclosed.
- **External models.** Read against `core` and `hash.rs` again: array-to-slice equality,
  `then_some`, `Option`'s `branch` and `from_residual`, `as_flattened`, `hashv` as the
  concatenation's Keccak-256. Exercised by the 56 probes below, six of which run every
  model to an accepting comparison.
- **Pins.** `README.md` pins Aeneas, Charon and Lean. The compiler that builds what ships
  is pinned only in `ci.yml` (`cargo-build-sbf 4.2.0`, which brings platform-tools v1.56
  and rustc 1.89.0); `rust-toolchain.toml` says `stable`. The bar's Bronze line asks for
  the platform-tools pin; it is worth a row in the README table.
- **A changed instruction makes CI red** only through the `extract` job, which cannot run
  (disclosed). Locally every changed instruction tried is caught (lane 5).

### Lane 4: bug-class walk

| # | Class | Applies | Status this round |
|---|---|---|---|
| 1 | Missed carry | No: no limb arithmetic. | — |
| 2 | Hand-rolled overflow check | No. | — |
| 3 | Lazy reduction overflow | No. | — |
| 4 | Non-canonical output | No: fixed-width bytes, compared bytewise. | Root comparison probed on first and last byte in host, `.so`, extraction and spec. |
| 5 | Rounding direction | No: shifts and `& 1`, inside claim 1. | — |
| 6 | `cfg` fork | Yes. | `hashv`: trusted base. A fork in `verify`: nothing but the disclosure (R1-1). The hand-run `.so` probes below are the gate that would catch one; it is not in CI. |
| 7 | Host vs sBPF lowering | Yes. | No gate (disclosed). By hand: host and `.so` (v0, v3) agree on 67 inputs. |
| 8 | Release-mode wrap | Yes. | Claim 1: `Result.ok` on every input. |
| 9 | OOB / pointer UB | Yes. | `ref_from_bytes`, on-chain `hashv`: trusted-base lines, no harness. The bitmap index rests on claim 2; the probe checks the bit the `.so` sets on each accept. |
| 10 | Under-constrained circuit | No. | — |
| 11 | Value not absorbed | No transcript. | Analogue: `ep`, ρ, σ, path, `P` and the root each change the outcome in the probes (relabelled `ep`, zeroed siblings at levels 0 and 7, flipped `P` and root bytes). Claim 1. |
| 12 | Completeness break | Yes. | Claim 3 for the spec's path; six accepting vectors; six more accepts under fabricated keys. The shipped signer has no link (disclosed). |
| 13 | LLVM miscompilation | Yes. | Trusted base; the 67 inputs through the `.so`. |
| 14 | Trusted constant table | No tables. | — |
| 15 | Spec bug | Yes. | `Spec.Xmss`: 11 compiled vectors, a second independent verifier written this round, claim 1. Keccak: five kernel-checked vectors. R1-7 disclosed. |
| 16 | False lemma in an admitted module | Yes. | `fv_axioms` green; comparator run separately. |
| 17 | Vacuous claim | Yes. | `fv_witness` green; claims 1 and 2 have no hypotheses. |
| 18 | Hypothesis excludes the buggy inputs | Yes. | Claims 1, 2: none. Claim 3: both necessary (round 1), about the spec only. |
| 19 | Invented axioms | Yes. | `permitted_axioms` standard; the guard lists `comparator.json`; it does not list `fv_axioms.lean` (R3-1). |
| 20 | Claim about the wrong object | Yes. | Regeneration identical; statement types equal in `Claims` and `Proofs`. Open as disclosed: R1-1. |
| 21 | Translator bug | Yes. | Charon and Aeneas trusted; extraction agrees with the real Rust on the 11 vectors and 56 new inputs. |

### Lane 5: break it

**New spec mutants** (`Spec/Xmss.lean`, one clone, `lake build Spec Proofs` each, restored
and rebuilt green at the end). None repeats a round 1 mutant. "Killed by" names the first
errors the build reported, here and in the next table; a mutant may fail elsewhere too.

| Mutant | Killed by |
|---|---|
| side taken from bit 0 at every level | vectors (`Spec/Vectors/Xmss.lean:14-16`) |
| OTS leaf computed at epoch 0 | vectors (`:14-16`) |
| node index 0 in the left branch | `verify_correct`, `path_complete`, vector `:16` (leaf 128; leaves 0, 1 and 127 cannot see it) |
| path read top-down | `verify_correct`, `path_complete`, vectors |
| salt of 24 bytes | vectors |
| `beNat` in base 255 | `verify_correct.lean:37`, and the kernel `decide` at `Spec/Vectors/Xmss.lean:26` |
| Gen: `parents` keeps `nodes.length` entries | `path_complete.lean:36`, in the proof script; the statement itself probably survives, since the extra entries sit past every index `root` and `authPath` read |
| Gen: `authPath` over `height − 1` levels | `path_complete.lean:61` |

**New Rust mutants** (each re-extracted, then `lake build Spec Proofs`; the unmutated
control regenerates and builds green before and after).

| Mutant | Killed by |
|---|---|
| `verify`: `primitives::leaf(parameter, 0, …)` | `ExtractedVectors:27-29` |
| `verify`: `if leaf & 1 == 0` | `verify_correct.lean:99` |
| `verify`: sibling `HEIGHT - 1 - i` | `verify_correct.lean:88` |
| `verify`: `node(parameter, level, 0, &current, sibling)` | `verify_correct.lean:102`, `ExtractedVectors:29-30` |
| dependency: high nibble first in `encode` | copied `Lemmas.lean:436` |
| dependency: message tweak `to_be_bytes` | `ExtractedVectors:27-29` (the leaf 0 vector cannot see it) |

The second and third fail where the proof script names a variable the mutant renames, so
the build alone does not show the statement rejects them; the leaf 1 vector does (bit 0
set, bits 1 to 7 clear), by reasoning, not rerun.

Not rerun: rounds 1 and 2's mutants, and the `cfg` survivor (R1-1, same code, recorded).

**Counterexamples.** A verifier written this round from the paper, with its own
Keccak-f[1600] (Python, 150 lines, sharing nothing with the crate, the spec or round 1's),
agrees with `tests/vectors.json` on 11 of 11. It then built 56 inputs the committed vectors
do not have:

- For each of the six accepted vectors, the honest salt with random chain elements and a
  random path under a key whose root is whatever the climb reaches: **accepted**, so the
  final comparison is reached with data no signer made. Then the same with the last root
  byte, the first root byte and the last byte of `P` flipped, with sibling 0 and sibling 7
  zeroed, and the published key with its last root byte flipped: rejected (R1-7's first
  vector, six times over).
- For `ep` = 256, 257, 511, 65536, `0x01000000`, `0x80000000`, `0xffffffff`: a salt found
  by search that meets the target sum at that `ep` (on the order of 2^20 tries each), random
  elements and path, and the root the climb reaches. Each is accepted by my verifier with
  the range check turned off and rejected with it on: **the range check alone decides**
  (R1-7's second vector). Each relabelled to `ep mod 256` is rejected too.

Results, 56 of 56 in every column (6 accept, 50 reject), plus the 11 vectors where run:

| Evaluator | Outcome |
|---|---|
| Shipped Rust on the host (`VerifyingKey::verify`, scratch test) | 67 of 67 agree |
| The example program built for sBPF v3 and again for v0 (`cargo-build-sbf 4.2.0`, Mollusk, scratch test) | 67 of 67 agree; every refusal is `Custom(1)` (from `verify`), every accept sets exactly bit `leaf()` of the bitmap; the `ep ≥ 256` cases stop after 408 CU |
| Extracted `VerifyingKey.verify` (`lake env lean`) | 56 of 56 agree |
| `Spec.Xmss.verify` | 56 of 56 agree |
| Extracted `Signature.leaf` against `beNat (sig.take 4)` | 56 of 56 agree |

This is the first time the vectors went through a `.so` in any round. It is a hand run in
a scratch copy, not a gate: R1-1 stays disclosed, not closed.

**ZK**: not applicable.

### Findings

No finding of this round is new. The two below complete round 1 findings that `CLAIM.md`
now records only in part.

**R3-1. The guard-coverage note leaves out the gate scripts and the two exempt files
(rest of R1-10).** Confirmed, note. `CLAIM.md`: "The trusted-side CI guard covers `Spec/`,
`Claims/` and `comparator.json`, not `extract.sh`, `vectors.py`, `Cargo.*`, the lakefile,
the toolchain pins or the workflow." Simulated diff: `fv_axioms.lean`, `fv_witness.lean`,
`fv_init.py` and `install-aeneas.sh` are not listed either, so an unlabelled PR can make a
gate a no-op; and `Spec/Extracted/SolanaXmss/{Funs,Types}.lean` are under `Spec/` but
excluded. `fv.yml`'s own comment says that exemption holds "only while the extract job
regenerates and diffs them", and `CLAIM.md` says that job has never run: today a hand edit
to `Funs.lean` is seen by no check that can run. Add the scripts and the exemption to the
bullet. Bug class 19, 20.

**R3-2. The `extract` job's diff does not see untracked files (rest of R1-5).** Confirmed
for the command, suspected for CI. In a scratch clone, a new `formal/Spec/New.lean`:
`git diff --exit-code -- formal/Spec formal/Proofs/SolanaWinternitz` exits 0.
`fv_init.py --check` does report it (`Spec.lean` out of sync), but that runs in the `fv`
job on the committed tree, not after `extract.sh`. `git status --porcelain` in place of
`git diff` closes it; until then one clause in the `extract` bullet records it.

### Before approval

Nothing in this round blocks the three claims. Owed, in order of weight, all from round 1:
a CI run of `fv.yml` at all; the `.so` run of `tests/vectors.json` as a gate (the scratch
test of this round is that gate, 60 lines); the two vectors of R1-7 (this round's probes
are instances of both); R3-1 and R3-2 as two clauses in `CLAIM.md`.
