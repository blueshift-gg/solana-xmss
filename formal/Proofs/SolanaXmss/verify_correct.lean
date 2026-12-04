import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss SolanaWinternitz

namespace SolanaXmss

/-! ## The leaf index -/

theorem fromLEBytes_toNat (l : List (BitVec 8)) :
    (BitVec.fromLEBytes l).toNat = l.foldr (fun b n => b.toNat + 256 * n) 0 := by
  induction l with
  | nil => simp [BitVec.fromLEBytes]
  | cons b l ih =>
    have hb := b.isLt
    have hl := (BitVec.fromLEBytes l).isLt
    simp only [BitVec.fromLEBytes, List.length_cons, BitVec.toNat_or, BitVec.toNat_setWidth,
      BitVec.toNat_shiftLeft, List.foldr_cons, ← ih]
    have e : 2 ^ (8 * (l.length + 1)) = 2 ^ (8 * l.length) * 256 := by
      rw [show 8 * (l.length + 1) = 8 * l.length + 8 by omega, Nat.pow_add]
    have h1 : b.toNat % 2 ^ (8 * (l.length + 1)) = b.toNat := Nat.mod_eq_of_lt (by rw [e]; have := Nat.two_pow_pos (8 * l.length); omega)
    have h2 : (BitVec.fromLEBytes l).toNat % 2 ^ (8 * (l.length + 1)) = (BitVec.fromLEBytes l).toNat :=
      Nat.mod_eq_of_lt (by rw [e]; omega)
    rw [h1, h2, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [e]; omega), Nat.or_comm,
      show (BitVec.fromLEBytes l).toNat * 2 ^ 8 = (BitVec.fromLEBytes l).toNat <<< 8 from (Nat.shiftLeft_eq _ _).symm,
      ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
    omega

theorem beNat_eq (l : List U8) :
    beNat (oct l) = (BitVec.fromBEBytes (l.map U8.bv)).toNat := by
  simp only [BitVec.fromBEBytes, BitVec.toNat_cast, fromLEBytes_toNat, beNat,
    List.foldr_reverse, oct]
  generalize 0 = init
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons, ih]; congr 1; simp; omega

@[step]
theorem try_from_copy_spec (N : Usize) (s : Slice U8) (h : s.val.length = N.val) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 s
      ⦃ r => ∃ a, r = core.result.Result.Ok a ∧ a.val = s.val ⦄ := by
  have hl : s.length = N := by scalar_tac
  simp [core.array.TryFromArrayCopySlice.try_from, hl]

@[step]
theorem sig_leaf_spec (sig : Signature) :
    Signature.leaf sig ⦃ r => r.val = beNat ((oct sig.val).take 4) ⦄ := by
  unfold Signature.leaf
  simp only [SALT]
  step*
  have ha : a.val = sig.val.take 4 := by
    have : a.val = s.val := by simp_all
    rw [this, s_post]; simp [List.slice]
  simp only [core.num.U32.from_be_bytes, UScalar.val, ← oct_take, ← ha, beNat_eq]
  simp

/-! ## The authentication path -/

theorem climb_succ (p : List UInt8) (leaf : Nat) (path : List UInt8) (n : Nat) (cur : List UInt8) :
    climb p leaf path (n + 1) cur =
      (if (leaf >>> n) % 2 = 0
        then node p (n + 1) (leaf >>> (n + 1)) (climb p leaf path n cur) (element path n)
        else node p (n + 1) (leaf >>> (n + 1)) (element path n) (climb p leaf path n cur)) := by
  simp [climb, List.range_succ]

@[step]
theorem verify_loop_spec (sig : Signature) (leaf : U32) (parameter : Array U8 18#usize)
    (start : Usize) (hs : start.val ≤ 8) (current : Array U8 23#usize) (c0 : List UInt8)
    (hc : oct current.val =
      climb (oct parameter.val) leaf.val ((oct sig.val).drop 857) start.val c0) :
    VerifyingKey.verify_loop 857#usize { start := start, «end» := 8#usize } sig leaf parameter
        current
      ⦃ r => oct r.val = climb (oct parameter.val) leaf.val ((oct sig.val).drop 857) 8 c0 ⦄ := by
  unfold VerifyingKey.verify_loop
  apply loop.spec_decr_nat (measure := fun (it, _) => 8 - it.start.val)
    (inv := fun (it, cur) => it.end = 8#usize ∧ it.start.val ≤ 8 ∧
      oct cur.val = climb (oct parameter.val) leaf.val ((oct sig.val).drop 857) it.start.val c0)
  · rintro ⟨it, cur⟩ ⟨hend, hle, hcur⟩
    unfold VerifyingKey.verify_loop.body
    simp only [element_len_eq]
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 8 := by rw [hend] at hlt; scalar_tac
      have hsl : sig.val.length = 1041 := by simp
      step*
      · simp only [s_post1, Array.to_slice, Slice.length]; simp [hsl]; scalar_tac
      all_goals
        rename_i hb
        have hlev : level.val = it.start.val + 1 := by
          rw [level_post, i4_post]; simp [UScalar.cast_val_eq]; scalar_tac
        have hsv : sibling.val = s1.val := by
          rw [← r_post1]
          exact congrArg _ (core.result.Result.Ok.inj (r_post.symm.trans ‹r = core.result.Result.Ok a›))
        have hsib : oct sibling.val = element ((oct sig.val).drop 857) it.start.val := by
          rw [hsv, s1_post, s_post, i3_post, i2_post]
          simp [element, elementLen, List.slice, oct_take, oct_drop, Nat.mul_comm]
        have hbit : i7.val = (leaf.val >>> it.start.val) % 2 := by
          rw [i7_post]; simp [i6_post, i5_post, hlev, Nat.and_one_is_mod]
        refine ⟨by rw [o_post1, hend], by omega, ?_, by omega⟩
        rw [hst, climb_succ, current1_post, hcur, hsib, hlev, index_post, hlev]
      · have h0 : (leaf.val >>> it.start.val) % 2 = 0 := by rw [← hbit, hb]; rfl
        simp [h0]
      · have h0 : ¬(leaf.val >>> it.start.val) % 2 = 0 := by
          rw [← hbit]; intro h; exact hb (UScalar.eq_of_val_eq h)
        simp [h0]
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h8 : it.start.val = 8 := by rw [hend] at hlt; scalar_tac
      step*
  · exact ⟨rfl, hs, hc⟩

/-! ## The verifier -/

@[step] theorem leaves_spec : LEAVES ⦃ r => r = 256#u32 ⦄ := by
  unfold LEAVES; simp only [HEIGHT]; step*
@[step] theorem elements_spec : ELEMENTS ⦃ r => r = 29#usize ⦄ := by
  unfold ELEMENTS; simp only [SALT, solana_winternitz.primitives.SALT_LEN]; step*
@[step] theorem path_spec : PATH ⦃ r => r = 857#usize ⦄ := by
  unfold PATH solana_winternitz.primitives.ELEMENTS_LEN
  simp only [solana_winternitz.primitives.CHAINS, element_len_eq]
  step*

@[step]
theorem parameter_spec (pk : VerifyingKey) :
    VerifyingKey.parameter pk ⦃ a => a.val = pk.val.drop 23 ⦄ := by
  unfold VerifyingKey.parameter
  simp only [element_len_eq]
  step*

theorem verify_spec (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig
      ⦃ r => r = if Spec.Xmss.verify (oct pk.val) (oct m.val) (oct sig.val)
        then core.result.Result.Ok ()
        else core.result.Result.Err solana_winternitz.Error.InvalidSignature ⦄ := by
  unfold VerifyingKey.verify
  simp only [element_len_eq, HEIGHT, SALT]
  step*
  · have : ¬ beNat (List.take 4 (oct sig.val)) < 256 := by rw [← leaf_post]; scalar_tac
    simp [Spec.Xmss.verify, height, this]
  have hlt : beNat (List.take 4 (oct sig.val)) < 256 := by rw [← leaf_post]; scalar_tac
  have hsalt : ∀ x : Array U8 25#usize, r = core.result.Result.Ok x →
      x.val = (sig.val.drop 4).take 25 := by
    intro x hx
    obtain ⟨y, hy, hyv⟩ : ∃ y, r = core.result.Result.Ok y ∧ y.val = s.val :=
      ⟨_, by assumption, r_post1⟩
    rw [core.result.Result.Ok.inj (hx.symm.trans hy), hyv, s_post, i1_post]
    simp [List.slice]
  have hels : a1.val = (sig.val.drop 29).take 828 := by
    obtain ⟨y, hy, hyv⟩ : ∃ y, r1 = core.result.Result.Ok y ∧ y.val = s1.val :=
      ⟨_, by assumption, r1_post1⟩
    rw [core.result.Result.Ok.inj (r1_post.symm.trans hy), hyv, s1_post, i1_post, i2_post]
    simp [List.slice]
  have hleaf : Option.map (fun a => oct a.val) o =
      Spec.Winternitz.leaf ((oct pk.val).drop 23) (beNat (List.take 4 (oct sig.val)))
        (((oct sig.val).drop 4).take 25) (((oct sig.val).drop 29).take 828) (oct m.val) := by
    rw [o_post, parameter_post, hsalt _ r_post, hels, leaf_post]; simp [oct_take, oct_drop]
  subst i2_post
  have hpar : oct parameter.val = (oct pk.val).drop 23 := by rw [parameter_post]; simp [oct_drop]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*
    simp [Spec.Xmss.verify, elementLen, saltLen, ← hleaf]
  | some v =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, array_eq_slice]
    have L := verify_loop_spec sig leaf parameter 0#usize (by simp) v (oct v.val) (by simp [climb])
    step*
    all_goals
      rename_i hb
      have hs2 : oct s2.val = (oct pk.val).take 23 := by rw [s2_post]; simp [List.slice, oct_take]
      rw [hpar, leaf_post] at current_post
      simp only [Option.map_some] at hleaf
    · have hv : current.val = s2.val := by simpa using hb
      simp [Spec.Xmss.verify, elementLen, saltLen, height, hlt, ← hleaf, ← current_post, hv, hs2]
    · have hv : oct current.val ≠ (oct pk.val).take 23 := by
        intro h; apply hb; simp; exact oct_inj (h.trans hs2.symm)
      simp [Spec.Xmss.verify, elementLen, saltLen, height, hlt, ← hleaf, ← current_post, hv]

theorem verify_correct (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig = Result.ok
      (if Spec.Xmss.verify (octets pk) (octets m) (octets sig) then core.result.Result.Ok ()
       else core.result.Result.Err solana_winternitz.Error.InvalidSignature) := by
  obtain ⟨r, hr, h⟩ := spec_ok_exists (verify_spec pk m sig)
  rw [hr, h]; rfl

end SolanaXmss
