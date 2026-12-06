import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge

/-! Claims for `solana-xmss`. Trusted: every theorem ends in `:= sorry`.

The code is generic over a `Hash` and a `TreeEncoding`, and so are claims 1–2: they hold
for every hash implementation that computes some function `H` (`Spec.Bridge.Models`) and
every tree encoding that is some spec encoding `E` (`Spec.Bridge.TreeEncodingModels`).
Claim 3 says the crate's three tree encodings are their spec encodings, claim 3b states
claim 1 for the default `VerifyingKey`, and claim 4 is about the spec alone. -/

namespace SolanaXmss

open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

/-- **Claim 1, the verifier.** For every key, digest and signature, `verify` returns — it
never panics — `Ok(leaf)` exactly when Construction 3's Ver (`Spec.Xmss.verify`) accepts
at that leaf index, over the same hash and encoding; every other input gets
`InvalidSignature`. -/
theorem verify_correct {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : TreeEncoding Self TS Cw Sig Err Err')
    (E : Encoding) (hE : TreeEncodingModels inst E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : TS) (s : Slice U8)
    (hs : inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s) :
    ∃ r, generic.VerifyingKey.verify h inst pk m sig = Result.ok r ∧
      Answers (Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val)) r := sorry

theorem verify_correct.witness :
    ∃ (S Self TS Cw Sig Err Err' : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : TreeEncoding Self TS Cw Sig Err Err') (E : Encoding)
      (_pk : generic.VerifyingKey S Self) (_m : Array U8 32#usize) (sig : TS) (s : Slice U8),
      Models h H ∧ TreeEncodingModels inst E ∧
        inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s := sorry

/-- **Claim 2, the leaf index.** Every leaf `verify` accepts is below 256, so it is a
valid position in a caller's 256-entry replay record: for every hash and tree encoding
implementation, with no assumption about either. -/
theorem leaf_index {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (inst : TreeEncoding Self TS Cw Sig Err Err') (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : TS) (leaf : U32)
    (hok : generic.VerifyingKey.verify h inst pk m sig = Result.ok (.Ok leaf)) :
    leaf.val < 256 := sorry

theorem leaf_index.witness :
    ∃ (S Self TS Cw Sig Err Err' : Type) (h : hash.Hash S)
      (inst : TreeEncoding Self TS Cw Sig Err Err') (pk : generic.VerifyingKey S Self)
      (m : Array U8 32#usize) (sig : TS) (leaf : U32),
      generic.VerifyingKey.verify h inst pk m sig = Result.ok (.Ok leaf) := sorry

/-- **Claim 2b, completeness.** A signature made honestly at any leaf is accepted at that
leaf: the key's root is Gen's over the leaves' one-time public keys, and the signature is
the leaf index, a salt the encoding accepts, Sign's chain elements, and the leaf's
authentication path. -/
theorem complete {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : TreeEncoding Self TS Cw Sig Err Err')
    (E : Encoding) (hE : TreeEncodingModels inst E) (hcw : Codewords E)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (sig : TS) (s : Slice U8)
    (hs : inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s)
    (starts : Nat → List (List UInt8))
    (hstarts : ∀ i, (starts i).length = E.chains ∧ ∀ x ∈ starts i, x.length = 32)
    (leaf : Nat) (hleaf : leaf < 2 ^ height) (salt σ : List UInt8)
    (hpk : (octets pk.1).take 32 = root H ((octets pk.1).drop 32)
      ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i)))
    (hsign : sign H E ((octets pk.1).drop 32) leaf (starts leaf) salt (octets m) = some σ)
    (hsig : bytes s.val = be32 leaf ++ salt ++ σ ++ authPath H ((octets pk.1).drop 32)
      ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i))
      leaf) :
    ∃ l, generic.VerifyingKey.verify h inst pk m sig = Result.ok (.Ok l) ∧ l.val = leaf := sorry

theorem complete.witness :
    ∃ (S Self TS Cw Sig Err Err' : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : TreeEncoding Self TS Cw Sig Err Err') (E : Encoding)
      (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (sig : TS) (s : Slice U8)
      (starts : Nat → List (List UInt8)) (leaf : Nat) (salt σ : List UInt8),
      Models h H ∧ TreeEncodingModels inst E ∧ Codewords E ∧
      inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s ∧
      (∀ i, (starts i).length = E.chains ∧ ∀ x ∈ starts i, x.length = 32) ∧
      leaf < 2 ^ height ∧
      (octets pk.1).take 32 = root H ((octets pk.1).drop 32)
        ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i)) ∧
      sign H E ((octets pk.1).drop 32) leaf (starts leaf) salt (octets m) = some σ ∧
      bytes s.val = be32 leaf ++ salt ++ σ ++ authPath H ((octets pk.1).drop 32)
        ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i))
        leaf := sorry

/-- **Claim 3, the crate's tree encodings.** `TargetSum<T>` (every `T` the Rust compiles),
`Checksum<4>` and `Checksum<8>` are Construction 6 at `T` and classical Winternitz at 4
and 8 bits, with the tree signature lengths 1,437, 2,404 and 1,348. -/
theorem encodings_correct :
    (∀ T : U16, T.val ≤ 540 → TreeEncodingModels (TreeTargetSum T) (targetSum T.val)) ∧
    TreeEncodingModels TreeChecksum4 checksum4 ∧ TreeEncodingModels TreeChecksum8 checksum8 :=
  sorry

/-- **Claim 3b, the default scheme.** Claims 1 and 3 together, for what the crate's
`VerifyingKey` names (`generic::VerifyingKey<Keccak256, TargetSum<388>>`, 1,437-byte
signatures), over whatever function its hash computes. -/
theorem default_verify_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (pk : generic.VerifyingKey S (encoding.TargetSum 388#u16))
    (m : Array U8 32#usize) (sig : generic.Signature 1437#usize) :
    ∃ r, generic.VerifyingKey.verify h (TreeTargetSum 388#u16) pk m sig = Result.ok r ∧
      Answers (Spec.Xmss.verify H (targetSum 388) (octets pk.1) (octets m) (octets sig)) r :=
  sorry

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_sig : generic.Signature 1437#usize), Models h H := sorry

/-- **Claim 4, honest paths.** About the spec alone, over any hash with 32-byte outputs:
in a tree of `2 ^ height` leaves built by `layer`, the `authPath` of any leaf climbs from
that leaf to `root`. -/
theorem path_complete (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32)
    (hleaf : leaf < 2 ^ height) :
    climb H p leaf (authPath H p leaves leaf) height (leaves.getD leaf []) = root H p leaves :=
  sorry

theorem path_complete.witness :
    ∃ (H : List UInt8 → List UInt8) (_p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat),
      (∀ x, (H x).length = 32) ∧
        (leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32) ∧ leaf < 2 ^ height := sorry

end SolanaXmss
