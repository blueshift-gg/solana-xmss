import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.verify_correct
import Proofs.SolanaXmss.encodings_correct
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem default_verify_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (pk : generic.VerifyingKey S (encoding.TargetSum 388#u16))
    (m : Array U8 32#usize) (sig : generic.Signature 1437#usize) :
    ∃ r, generic.VerifyingKey.verify h (TreeTargetSum 388#u16) pk m sig = Result.ok r ∧
      Answers (Spec.Xmss.verify H (targetSum 388) (octets pk.1) (octets m) (octets sig)) r := by
  have hs : (TreeTargetSum 388#u16).coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig =
      Result.ok sig.to_slice := by
    simp [generic.Signature.Insts.CoreConvertAsRefSliceU8.as_ref]
  have := verify_correct h H hH _ _ (encodings_correct.1 388#u16 (by decide)) pk m sig _ hs
  rwa [Array.val_to_slice] at this

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_sig : generic.Signature 1437#usize), Models h H :=
  ⟨_, SolanaWinternitz.zeroHash, _, (Array.repeat 50#usize 0#u8, ⟨⟩), Array.repeat 32#usize 0#u8,
    Array.repeat 1437#usize 0#u8, SolanaWinternitz.zeroHash_models⟩

end SolanaXmss
