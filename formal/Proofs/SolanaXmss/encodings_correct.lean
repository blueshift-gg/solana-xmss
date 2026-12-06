import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaWinternitz.Encodings.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem encodings_correct (T : U16) (hT : T.val ≤ 540) :
    EncodingModels (TargetSum T) (targetSum T.val) :=
  SolanaWinternitz.Encodings.models_targetSum T hT

theorem encodings_correct.witness : ∃ T : U16, T.val ≤ 540 := ⟨388#u16, by decide⟩

end SolanaXmss
