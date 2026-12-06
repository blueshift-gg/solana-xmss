import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.verify_correct
import Proofs.SolanaXmss.encodings_correct
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem default_verify_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (pk : generic.VerifyingKey S (encoding.TargetSum 388#u16))
    (m : Array U8 32#usize) (s : Slice U8) :
    ∃ r, generic.VerifyingKey.verify h (TargetSum 388#u16) pk m s = Result.ok r ∧
      Answers (s.val.length = 1437)
        (Spec.Xmss.verify H (targetSum 388) (octets pk.1) (octets m) (bytes s.val)) r := by
  have := verify_correct h H hH _ _ (encodings_correct 388#u16 (by decide)) pk m s
  simpa [targetSum, height] using this

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_s : Slice U8), Models h H :=
  ⟨_, SolanaWinternitz.zeroHash, _, (Array.repeat 50#usize 0#u8, ⟨⟩), Array.repeat 32#usize 0#u8,
    (Array.repeat 1437#usize 0#u8).to_slice, SolanaWinternitz.zeroHash_models⟩

end SolanaXmss
