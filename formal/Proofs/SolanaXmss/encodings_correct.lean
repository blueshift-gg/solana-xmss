import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaWinternitz.Encodings.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

private theorem tree_sig (N : Usize) (sig : generic.Signature N) : ∃ s back,
    generic.Signature.Insts.CoreConvertAsRefSliceU8.as_ref sig = Result.ok s ∧
    generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut sig = Result.ok (s, back) ∧
      s.val.length = N.val := by
  simp [generic.Signature.Insts.CoreConvertAsRefSliceU8.as_ref,
    generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut, Array.to_slice_mut, Array.to_slice,
    Aeneas.Std.lift]

theorem encodings_correct :
    (∀ T : U16, T.val ≤ 540 → TreeEncodingModels (TreeTargetSum T) (targetSum T.val)) ∧
    TreeEncodingModels TreeChecksum4 checksum4 ∧ TreeEncodingModels TreeChecksum8 checksum8 :=
  ⟨fun T hT => ⟨SolanaWinternitz.Encodings.models_targetSum T hT, fun sig => by
      simpa [targetSum, height] using tree_sig _ sig⟩,
    ⟨SolanaWinternitz.Encodings.models_checksum4, fun sig => by
      simpa [checksum4, Spec.Winternitz.checksum, height] using tree_sig _ sig⟩,
    ⟨SolanaWinternitz.Encodings.models_checksum8, fun sig => by
      simpa [checksum8, Spec.Winternitz.checksum, height] using tree_sig _ sig⟩⟩

end SolanaXmss
