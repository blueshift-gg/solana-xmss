import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.Bridge
import Proofs.SolanaXmss.verify_correct
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss

namespace SolanaXmss

theorem leaf_index (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    ∃ r, Signature.leaf sig = Result.ok r ∧ r.val = beNat ((octets sig).take 4) ∧
      (256 ≤ r.val → VerifyingKey.verify pk m sig =
        Result.ok (core.result.Result.Err solana_winternitz.Error.InvalidSignature)) := by
  obtain ⟨r, hr, hv⟩ := SolanaWinternitz.spec_ok_exists (sig_leaf_spec sig)
  refine ⟨r, hr, hv, fun h => ?_⟩
  have hge : ¬ beNat ((octets sig).take 4) < 256 := by
    have : beNat ((octets sig).take 4) = r.val := hv.symm
    omega
  have hf : Spec.Xmss.verify (octets pk) (octets m) (octets sig) = false := by
    simp [Spec.Xmss.verify, height, hge]
  rw [verify_correct, hf]; rfl

end SolanaXmss
