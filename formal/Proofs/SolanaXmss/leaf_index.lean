import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.verify_correct
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

theorem leaf_index {S Self Cw : Type} (h : hash.Hash S)
    (inst : encoding.Encoding Self Cw) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (s : Slice U8) (leaf : U32)
    (hok : generic.VerifyingKey.verify h inst pk m s = Result.ok (.Ok leaf)) :
    leaf.val < 256 := by
  obtain ⟨i2, hi2, hv⟩ := SolanaWinternitz.spec_ok_exists Lemmas.leaves_spec
  unfold generic.VerifyingKey.verify at hok
  simp only [Lemmas.bind_eq_ok_iff, hi2, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := hok
  split_ifs at hok
  · simp at hok
  simp only [Lemmas.bind_eq_ok_iff, uncurry_apply_pair, Prod.exists] at hok
  obtain ⟨_, _, _, _, _, _, _, leaf1, _, hok⟩ := hok
  split_ifs at hok with hge
  · simp at hok
  have hlt : leaf1.val < 256 := by scalar_tac
  simp only [Lemmas.bind_eq_ok_iff, uncurry_apply_pair, Prod.exists] at hok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, r1, _, cf, _, hok⟩ := hok
  split at hok
  · simp only [Lemmas.bind_eq_ok_iff] at hok
    obtain ⟨cur, _, hok⟩ := hok
    rcases pk with ⟨a1, _⟩
    simp only [Lemmas.bind_eq_ok_iff, uncurry_apply_pair] at hok
    obtain ⟨_, _, b, _, hok⟩ := hok
    split_ifs at hok
    · simp at hok; rw [← hok]; exact hlt
    · simp at hok
  · rename_i residual _
    rcases residual with ⟨⟨⟩⟩ | e
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at hok

theorem leaf_index.witness :
    ∃ (S Self Cw : Type) (h : hash.Hash S)
      (inst : encoding.Encoding Self Cw) (pk : generic.VerifyingKey S Self)
      (m : Array U8 32#usize) (s : Slice U8) (leaf : U32),
      generic.VerifyingKey.verify h inst pk m s = Result.ok (.Ok leaf) := by
  obtain ⟨r, hr, hm⟩ := verify_correct SolanaWinternitz.zeroHash _ SolanaWinternitz.zeroHash_models
    _ _ SolanaWinternitz.emptyEnc_models
    ((Array.repeat 50#usize 0#u8, ⟨⟩) : generic.VerifyingKey Unit Unit)
    (Array.repeat 32#usize 0#u8) (Array.repeat 260#usize 0#u8).to_slice
  cases r with
  | Ok leaf => exact ⟨_, _, _, _, _, _, _, _, leaf, hr⟩
  | Err e =>
    rw [Lemmas.zero_verify] at hm
    have hl : (Array.repeat 260#usize 0#u8).to_slice.val.length = 260 := by
      rw [Array.val_to_slice]; exact (Array.repeat 260#usize 0#u8).property
    simp only [Answers, hl, SolanaWinternitz.emptyEncoding, height] at hm
    simp at hm

end SolanaXmss
