import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss

/-!
Claims for `solana-xmss` 0.2.0 (`formal/CLAIM.md`). Every theorem is stated for every input
the Rust types admit unless it names a hypothesis.
-/
namespace SolanaXmss

/-- Claim 1. `VerifyingKey::verify` never panics, and accepts exactly the signatures the
spec's Ver accepts: on every key, digest and signature it returns `Ok(())` when
`Spec.Xmss.verify` holds and `Err(InvalidSignature)` otherwise. -/
theorem verify_correct (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig = Result.ok
      (if Spec.Xmss.verify (octets pk) (octets m) (octets sig) then core.result.Result.Ok ()
       else core.result.Result.Err solana_winternitz.Error.InvalidSignature) := sorry

/-- Claim 2. `Signature::leaf` never panics and is the signature's first four bytes read
big-endian; and `verify` refuses every signature whose leaf index is 256 or more, so an
accepted signature's index is a valid position in a caller's 256-entry replay record. -/
theorem leaf_index (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    ∃ r, Signature.leaf sig = Result.ok r ∧ r.val = beNat ((octets sig).take 4) ∧
      (256 ≤ r.val → VerifyingKey.verify pk m sig =
        Result.ok (core.result.Result.Err solana_winternitz.Error.InvalidSignature)) := sorry

/-- Claim 3. About the spec alone: in a tree of `2 ^ height` leaves built by `layer`, the
`authPath` of any leaf climbs from that leaf to `root`. -/
theorem path_complete (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23)
    (hleaf : leaf < 2 ^ height) :
    climb p leaf (authPath p leaves leaf) height (leaves.getD leaf []) = root p leaves := sorry

theorem path_complete.witness :
    ∃ (_p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat),
      (leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23) ∧ leaf < 2 ^ height := sorry

end SolanaXmss
