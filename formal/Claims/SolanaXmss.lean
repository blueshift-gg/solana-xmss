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

/-- Claim 2. The spec's Ver is not stricter than Gen: in a tree of `2 ^ height` leaves, the
path of any leaf climbs from that leaf to the root. -/
theorem path_complete (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23)
    (hleaf : leaf < 2 ^ height) :
    climb p leaf (authPath p leaves leaf) height (leaves.getD leaf []) = root p leaves := sorry

theorem path_complete.witness :
    ∃ (_p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat),
      (leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23) ∧ leaf < 2 ^ height := sorry

end SolanaXmss
