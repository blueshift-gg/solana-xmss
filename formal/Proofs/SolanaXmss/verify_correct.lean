import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem verify_correct {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : TreeEncoding Self TS Cw Sig Err Err')
    (E : Encoding) (hE : TreeEncodingModels inst E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : TS) (s : Slice U8)
    (hs : inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s) :
    ∃ r, generic.VerifyingKey.verify h inst pk m sig = Result.ok r ∧
      Answers (Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val)) r :=
  SolanaWinternitz.spec_ok_exists (Lemmas.verify_spec h H hH inst E hE pk m sig s hs)

theorem verify_correct.witness :
    ∃ (S Self TS Cw Sig Err Err' : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : TreeEncoding Self TS Cw Sig Err Err') (E : Encoding)
      (_pk : generic.VerifyingKey S Self) (_m : Array U8 32#usize) (sig : TS) (s : Slice U8),
      Models h H ∧ TreeEncodingModels inst E ∧
        inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s :=
  ⟨_, _, _, _, _, _, _, SolanaWinternitz.zeroHash, _, Lemmas.zeroTree, _,
    (Array.repeat 50#usize 0#u8, ⟨⟩), Array.repeat 32#usize 0#u8, Array.repeat 260#usize 0#u8, _,
    SolanaWinternitz.zeroHash_models, Lemmas.zeroTree_models, Lemmas.zeroTree_as_ref _⟩

end SolanaXmss
