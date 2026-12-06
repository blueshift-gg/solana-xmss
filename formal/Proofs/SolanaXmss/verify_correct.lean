import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem verify_correct {S Self Cw : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw)
    (E : Encoding) (hE : EncodingModels inst E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (s : Slice U8) :
    ∃ r, generic.VerifyingKey.verify h inst pk m s = Result.ok r ∧
      Answers (s.val.length = 4 + E.saltLen + 32 * E.chains + 32 * height)
        (Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val)) r :=
  SolanaWinternitz.spec_ok_exists (Lemmas.verify_spec h H hH inst E hE pk m s)

theorem verify_correct.witness :
    ∃ (S Self Cw : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw) (E : Encoding)
      (_pk : generic.VerifyingKey S Self) (_m : Array U8 32#usize) (_s : Slice U8),
      Models h H ∧ EncodingModels inst E :=
  ⟨_, _, _, SolanaWinternitz.zeroHash, _, SolanaWinternitz.constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)), _,
    (Array.repeat 50#usize 0#u8, ⟨⟩), Array.repeat 32#usize 0#u8,
    (Array.repeat 260#usize 0#u8).to_slice, SolanaWinternitz.zeroHash_models,
    SolanaWinternitz.emptyEnc_models⟩

end SolanaXmss
