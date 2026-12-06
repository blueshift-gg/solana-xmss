import Proofs.SolanaWinternitz.Lemmas
import Spec.TreeBridge
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_xmss solana_xmss.solana_winternitz

/-! Correspondence lemmas for `generic::VerifyingKey::verify`: the leaf index, the path loop and
the whole verifier against `Spec.Xmss.verify`. -/

namespace SolanaXmss.Lemmas

theorem fromLEBytes_toNat (l : List Byte) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b n => b.toNat + 256 * n) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have hx := (BitVec.fromLEBytes l).isLt
    have hb := b.isLt
    rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth]
    simp only [List.foldr_cons, List.length_cons, ← ih]
    have h1 : 2 ^ 8 ≤ 2 ^ (8 * (l.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 2 ^ (8 * l.length) * 2 ^ 8 = 2 ^ (8 * (l.length + 1)) := by
      rw [← Nat.pow_add]; congr 1
    rw [Nat.mod_eq_of_lt (by omega : b.toNat < _),
      Nat.mod_eq_of_lt (by nlinarith : (BitVec.fromLEBytes l).toNat < _), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by rw [← h2]; exact Nat.mul_lt_mul_of_pos_right hx (by omega)),
      Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
    rw [show (2:ℕ)^8 = 256 from rfl]; ring

theorem be_val (a : Array U8 4#usize) :
    (core.num.U32.from_be_bytes a).val = Spec.Xmss.beNat (bytes a.val) := by
  have hl : a.val.length = 4 := by simp
  simp only [core.num.U32.from_be_bytes, BitVec.fromBEBytes, UScalar.val, BitVec.toNat_cast,
    fromLEBytes_toNat]
  generalize a.val = l at hl ⊢
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    simp [Spec.Xmss.beNat, bytes]
    ring

theorem height_eq : HEIGHT = 8#usize := by unfold HEIGHT; rfl

theorem climb_succ (H : List UInt8 → List UInt8) (p : List UInt8) (leaf : Nat) (path : List UInt8)
    (n : Nat) (cur : List UInt8) :
    Spec.Xmss.climb H p leaf path (n + 1) cur =
      let c := Spec.Xmss.climb H p leaf path n cur
      if (leaf >>> n) % 2 = 0 then node H p (n + 1) (leaf >>> (n + 1)) c (element path n)
      else node H p (n + 1) (leaf >>> (n + 1)) (element path n) c := by
  simp [Spec.Xmss.climb, List.range_succ, List.foldl_append]

theorem verify_loop_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) (leaf : U32) (path : Slice U8) (hpath : path.val.length = 256)
    (p : Array U8 18#usize) (cur : Array U8 32#usize) :
    generic.VerifyingKey.verify_loop h { start := 0#usize, «end» := HEIGHT } leaf path p cur
      ⦃ r => bytes r.val = Spec.Xmss.climb H (bytes p.val) leaf.val (bytes path.val) 8 (bytes cur.val) ⦄ := by
  unfold generic.VerifyingKey.verify_loop
  rw [height_eq]
  apply loop.spec_decr_nat (measure := fun (it, _) => 8 - it.start.val)
    (inv := fun (it, c) => it.end = 8#usize ∧ it.start.val ≤ 8 ∧
      bytes c.val = Spec.Xmss.climb H (bytes p.val) leaf.val (bytes path.val) it.start.val (bytes cur.val))
  · rintro ⟨it, c⟩ ⟨he, hle, hc⟩
    unfold generic.VerifyingKey.verify_loop.body
    simp only [SolanaWinternitz.element_len_eq]
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 8 := by rw [he] at hlt; exact hlt
      have N := SolanaWinternitz.node_spec hH p
      step*
      · simp only [Slice.length] at *; scalar_tac
      all_goals
        have hi2 : i2.val = it.start.val := by
          rw [i2_post]; simp [UScalar.cast_val_eq]; scalar_tac
        have hl : level.val = it.start.val + 1 := by omega
        have hsib : bytes sibling.val = element (bytes path.val) it.start.val := by
          have e : (core.result.Result.Ok sibling : core.result.Result _ core.array.TryFromSliceError)
              = .Ok a := r_post.symm.trans ‹r = core.result.Result.Ok a›
          injection e with e
          rw [e, r_post1, s1_post, s_post, i1_post]
          simp only [element, elementLen, List.slice, SolanaWinternitz.bytes_take,
            SolanaWinternitz.bytes_drop, Nat.mul_comm, List.drop_zero, Nat.sub_zero]
        have hb : i5.val = (leaf.val >>> it.start.val) % 2 := by
          rw [i5_post, UScalar.val_and, i4_post, i3_post, hl]
          simp [Nat.and_one_is_mod]
      · have h0 : (leaf.val >>> it.start.val) % 2 = 0 := by rw [← hb, ‹i5 = 0#u32›]; rfl
        refine ⟨by rw [o_post1, he], by omega, ?_, by omega⟩
        rw [current1_post, hst, climb_succ]
        simp only [h0, ↓reduceIte]
        rw [hc, hsib, index_post, hl]
      · have h0 : ¬ (leaf.val >>> it.start.val) % 2 = 0 := by
          intro h0; apply ‹¬ i5 = 0#u32›; apply UScalar.eq_of_val_eq; rw [hb, h0]; rfl
        refine ⟨by rw [o_post1, he], by omega, ?_, by omega⟩
        rw [current1_post, hst, climb_succ]
        simp only [h0, ↓reduceIte]
        rw [hc, hsib, index_post, hl]
    · obtain ⟨rfl, hst⟩ := o_post
      have hn' : it.start.val = 8 := by rw [he] at hlt; simp at hlt; omega
      step*
  · exact ⟨rfl, by simp, by simp [Spec.Xmss.climb]⟩

theorem leaves_spec : LEAVES ⦃ x => x.val = 256 ⦄ := by
  unfold LEAVES HEIGHT
  step*

theorem parameter_spec {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (inst : TreeEncoding Self TS Cw Sig Err Err') (pk : generic.VerifyingKey S Self) :
    generic.VerifyingKey.parameter h inst pk ⦃ p => p.val = pk.1.val.drop 32 ⦄ := by
  unfold generic.VerifyingKey.parameter
  obtain ⟨a, _⟩ := pk
  simp only [SolanaWinternitz.element_len_eq]
  step*

theorem signature_len_spec {Self Cw Sig Err : Type} (inst : encoding.Encoding Self Cw Sig Err)
    (n : Usize) (hn : inst.SIGNATURE_LEN = ok n) (hb : n.val + 4 + 256 ≤ Usize.max) :
    signature_len inst ⦃ i => i.val = 4 + n.val + 256 ⦄ := by
  unfold signature_len
  rw [hn]
  simp only [height_eq, LEAF_LEN, SolanaWinternitz.element_len_eq]
  step*

open SolanaWinternitz in
theorem verify_spec {S Self TS Cw Sig Err Err' : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : TreeEncoding Self TS Cw Sig Err Err')
    (E : Encoding) (hE : TreeEncodingModels inst E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : TS) (s : Slice U8)
    (hs : inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s) :
    generic.VerifyingKey.verify h inst pk m sig ⦃ r =>
      match r with
      | .Ok leaf => Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val) = some leaf.val
      | .Err e => e = Error.InvalidSignature ∧
          Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val) = none ⦄ := by
  obtain ⟨s', back, has, ham, hlen⟩ := hE.signature sig
  rw [hs] at has; obtain rfl : s = s' := by simpa using has
  obtain ⟨n, hn, hnv⟩ := hE.encoding.signatureLen
  obtain ⟨sl, hsl, hslv⟩ := hE.encoding.saltLen
  have hlen' := s.property
  have SL := signature_len_spec _ n hn (by simp [Spec.Xmss.height] at hlen; omega)
  have SN : inst.solana_winternitzencodingEncodingInst.SIGNATURE_LEN ⦃ y => y = n ⦄ := by
    rw [hn]; exact (WP.spec_ok _).2 rfl
  have SS : inst.solana_winternitzencodingEncodingInst.SALT_LEN ⦃ y => y = sl ⦄ := by
    rw [hsl]; exact (WP.spec_ok _).2 rfl
  have LV := leaves_spec
  have PS := parameter_spec h inst pk
  have LS := leaf_spec hH hE.encoding hE.encoding.chainsLe
  have VL := verify_loop_spec hH
  have FB (a : Array U8 4#usize) : lift (core.num.U32.from_be_bytes a) ⦃ y =>
      y.val = Spec.Xmss.beNat (bytes a.val) ⦄ := by
    simp only [lift, WP.spec_ok]; exact be_val a
  have TF (s : Slice U8) (hs : s.val.length = 4) :
      core.array.TryFromArrayCopySlice.try_from 4#usize core.marker.CopyU8 s ⦃ r =>
        ∃ a, r = .Ok a ∧ a.val = s.val ⦄ := by
    have hl : s.length = 4#usize := by simp [Slice.length, hs]
    simp [core.array.TryFromArrayCopySlice.try_from, hl]
  have hl8 : s.val.length = 4 + n.val + 256 := by simp [Spec.Xmss.height] at hlen; omega
  unfold generic.VerifyingKey.verify
  rw [hs, ham]
  simp only [LEAF_LEN]
  step*
  all_goals try simp only [Slice.length] at *
  all_goals
    subst r_post
    simp only [core.result.Result.Ok.injEq] at *
    subst_vars
    have hv : leaf1.val = Spec.Xmss.beNat ((bytes s.val).take 4) := by
      rw [leaf1_post, r_post1, leaf_post2, bytes_take]
  · simp only [Spec.Xmss.verify, ← hv]
    exact ite_eq_right_of_eq_false _ _ (eq_false (by simp [Spec.Xmss.height]; scalar_tac))
  · simp only [salt_post3, one_time_post2, List.length_drop, List.length_take,
      leaf_post3, hl8, hnv, hslv]
    omega
  have hP : (octets pk.1).drop elementLen = bytes parameter.val := by
    rw [parameter_post, octets_eq, bytes_drop]; rfl
  have hS : ((bytes s.val).drop 4).take E.saltLen = bytes salt.val := by
    rw [salt_post2, one_time_post2, leaf_post3, bytes_take, bytes_take, bytes_drop, hslv,
      List.take_take]
    congr 1; omega
  have hEl : (((bytes s.val).drop 4).drop E.saltLen).take (elementLen * E.chains) =
      bytes elements.val := by
    rw [salt_post3, one_time_post2, leaf_post3, bytes_drop, bytes_take, bytes_drop, hslv, hnv,
      List.drop_take, elementLen]
    congr 1; omega
  have hPa : ((bytes s.val).drop 4).drop (E.saltLen + elementLen * E.chains) =
      bytes path.val := by
    rw [one_time_post3, leaf_post3, bytes_drop, bytes_drop, hnv, elementLen]
  have hpl : path.val.length = 256 := by
    rw [one_time_post3, leaf_post3]; simp [hl8, hnv]
  have hspec : Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val) =
      match Spec.Winternitz.leaf H E (bytes parameter.val) leaf1.val (bytes salt.val)
          (bytes elements.val) (bytes m.val) with
      | some l => if Spec.Xmss.climb H (bytes parameter.val) leaf1.val (bytes path.val) 8 l =
          bytes (pk.1.val.take 32) then some leaf1.val else none
      | none => none := by
    simp only [Spec.Xmss.verify, ← hv, hP, hS, hEl, hPa, Spec.Xmss.height, ← octets_eq]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac))]
    simp [octets_eq, bytes_take, elementLen]
    rfl
  rw [hspec, ← o_post]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or_none]
    step*
    rw [r_post]
    simp
    simp_all
  | some val =>
    simp only [core.option.Option.ok_or_some]
    step*
    subst cf_post
    simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at *
    subst_vars
    rcases pk with ⟨a1, ph⟩
    simp only [element_len_eq]
    step*
    · simp [Slice.length, Array.to_slice]
    rw [array_eq_slice]
    have hs2 : s2.val = a1.val.take 32 := by rw [s2_post]; simp [List.slice, Array.to_slice]
    by_cases hc : current.val = s2.val
    · have e : Spec.Xmss.climb H (bytes parameter.val) leaf1.val (bytes path.val) 8 (bytes val.val) =
          bytes (a1.val.take 32) := by rw [← current_post, hc, hs2]
      simp only [hc, decide_true]
      simp [e]
    · have e : Spec.Xmss.climb H (bytes parameter.val) leaf1.val (bytes path.val) 8 (bytes val.val) ≠
          bytes (a1.val.take 32) := by
        rw [← current_post, ← hs2]; exact fun h => hc (bytes_inj h)
      simp only [hc, decide_false]
      simp [e]

theorem bind_eq_ok_iff {α β : Type} (x : Result α) (f : α → Result β) (y : β) :
    Std.bind x f = ok y ↔ ∃ a, x = ok a ∧ f a = ok y := by
  constructor
  · intro h
    cases x with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis e k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩; simpa using h

/-! ## A witness tree encoding: no salt, no chains, 260-byte tree signatures -/

/-- The tree encoding for witnesses: `constEnc` with no chains under a 260-byte tree
signature, `4 + 0 + 0 + 32 · 8` bytes. -/
def zeroTree : TreeEncoding Unit (generic.Signature 260#usize) (Array U8 0#usize)
    (generic.Signature 0#usize) solana_winternitz.Error solana_winternitz.Error where
  solana_winternitzencodingEncodingInst :=
    SolanaWinternitz.constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8))
  coremarkerCopyInst := generic.Signature.Insts.CoreMarkerCopy 260#usize
  coreconvertAsRefSelf_TreeSignatureSliceU8Inst := generic.Signature.Insts.CoreConvertAsRefSliceU8 260#usize
  coreconvertAsMutSelf_TreeSignatureSliceU8Inst := generic.Signature.Insts.CoreConvertAsMutSliceU8 260#usize
  coreconvertTryFromSelf_TreeSignatureSharedSliceU8Self_Clause4_ErrorInst :=
    generic.Signature.Insts.CoreConvertTryFromShared0SliceU8Error 260#usize

theorem zeroTree_as_ref (sig : generic.Signature 260#usize) :
    zeroTree.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = ok sig.to_slice := by
  simp [zeroTree, generic.Signature.Insts.CoreConvertAsRefSliceU8,
    generic.Signature.Insts.CoreConvertAsRefSliceU8.as_ref, Array.to_slice]

theorem zeroTree_models : TreeEncodingModels zeroTree SolanaWinternitz.emptyEncoding where
  encoding := SolanaWinternitz.emptyEnc_models
  signature sig := ⟨_, fun s1 => Array.from_slice sig s1, zeroTree_as_ref sig, by
    simp [zeroTree, generic.Signature.Insts.CoreConvertAsMutSliceU8,
      generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut, Array.to_slice_mut, Array.to_slice,
      lift], by simp [Array.to_slice, SolanaWinternitz.emptyEncoding, Spec.Xmss.height]⟩

/-- Under the all-zero hash and `emptyEncoding`, the all-zero key accepts the all-zero tree
signature at leaf 0. -/
theorem zero_verify : Spec.Xmss.verify (fun _ => List.replicate 32 0) SolanaWinternitz.emptyEncoding
    (octets (Array.repeat 50#usize 0#u8)) (octets (Array.repeat 32#usize 0#u8))
    (bytes (Array.repeat 260#usize 0#u8).to_slice.val) = some 0 := by
  have hb (n : Nat) : bytes (List.replicate n 0#u8) = List.replicate n 0 := by
    simp [bytes, List.map_replicate]
  have hn : Spec.Xmss.beNat (List.replicate 4 (0 : UInt8)) = 0 := by decide
  have hc : Spec.Xmss.climb (fun _ => List.replicate 32 0) (List.replicate 18 0) 0
      (List.replicate 256 0) 8 (List.replicate 32 0) = List.replicate 32 (0 : UInt8) := by
    rw [climb_succ]; simp [node]
  have hs : (Array.repeat 260#usize 0#u8).to_slice.val = List.replicate 260 0#u8 := by
    rw [Array.val_to_slice, Array.repeat_val]; simp
  have hp : (Array.repeat 50#usize 0#u8).val = List.replicate 50 0#u8 := by
    rw [Array.repeat_val]; congr
  simp only [Spec.Xmss.verify, octets, hs, hp, hb, List.take_replicate, List.drop_replicate,
    Spec.Winternitz.leaf, SolanaWinternitz.emptyEncoding, elementLen, Spec.Xmss.height]
  simp only [Option.map_some, leafHash]
  rw [show min 4 260 = 4 from rfl, show 256 - (0 + 0) = 256 from rfl, show min 32 50 = 32 from rfl,
    hn, hc]
  rfl

end SolanaXmss.Lemmas
