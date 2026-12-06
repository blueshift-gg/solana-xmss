import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
import Proofs.SolanaXmss.verify_correct
import Proofs.SolanaXmss.path_complete
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

private theorem layer_len (H : List UInt8 → List UInt8) (p : List UInt8) (leaves : List (List UInt8))
    (i : Nat) : (layer H p leaves i).length = leaves.length / 2 ^ i := by
  induction i with
  | zero => simp [layer]
  | succ i ih => simp [layer, parents, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem layer_mem (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32) (p : List UInt8)
    (leaves : List (List UInt8)) (hl : ∀ l ∈ leaves, l.length = 32) (i : Nat) :
    ∀ x ∈ layer H p leaves i, x.length = 32 := by
  cases i with
  | zero => exact hl
  | succ i =>
    simp only [layer, parents, List.mem_map]
    rintro _ ⟨j, -, rfl⟩
    exact hH _

private theorem authPath_length (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaves : List (List UInt8))
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32)
    (leaf : Nat) (hleaf : leaf < 2 ^ height) : (authPath H p leaves leaf).length = 256 := by
  unfold authPath
  rw [SolanaWinternitz.flatten_len32 height _ (fun i hi => ?_)]
  · rfl
  have hlen : (layer H p leaves i).length = 2 ^ (height - i) := by
    rw [layer_len, hleaves.1, Nat.pow_div (by omega) (by omega)]
  have hx : leaf >>> i < 2 ^ (height - i) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
      Nat.sub_add_cancel (by omega)]
    exact hleaf
  have := Nat.xor_lt_two_pow hx (Nat.one_lt_two_pow (by omega) |>.trans_le' le_rfl)
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact layer_mem H hH p leaves hleaves.2 i _ (List.getElem_mem _)

private theorem beNat_be32 (n : Nat) (hn : n < 256) : beNat (be32 n) = n := by
  simp [beNat, be32, Nat.mod_eq_of_lt hn]
  omega

theorem complete {S Self Cw : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw)
    (E : Encoding) (hE : EncodingModels inst E) (hcw : Codewords E)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (s : Slice U8)
    (starts : Nat → List (List UInt8))
    (hstarts : ∀ i, (starts i).length = E.chains ∧ ∀ x ∈ starts i, x.length = 32)
    (leaf : Nat) (hleaf : leaf < 2 ^ height) (salt σ : List UInt8)
    (hsalt : salt.length = E.saltLen)
    (hpk : (octets pk.1).take 32 = root H ((octets pk.1).drop 32)
      ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i)))
    (hsign : sign H E ((octets pk.1).drop 32) leaf (starts leaf) salt (octets m) = some σ)
    (hsig : bytes s.val = be32 leaf ++ salt ++ σ ++ authPath H ((octets pk.1).drop 32)
      ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i))
      leaf) :
    ∃ l, generic.VerifyingKey.verify h inst pk m s = Result.ok (.Ok l) ∧ l.val = leaf := by
  set p := (octets pk.1).drop 32
  set leaves := (List.range (2 ^ height)).map fun i => publicLeaf H E p i (starts i)
  have hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32 := by
    refine ⟨by simp [leaves], ?_⟩
    simp only [leaves, List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    exact hH.length _
  have hm : (octets m).length = 32 := by simp [octets, SolanaWinternitz.bytes_length]
  -- σ is `E.chains` elements
  have hσ : σ.length = 32 * E.chains :=
    SolanaWinternitz.sign_length H hH.length E p leaf (starts leaf) (hstarts leaf) salt _ σ hsign
  have hpath := authPath_length H hH.length p leaves hleaves leaf hleaf
  have hlen := congrArg List.length hsig
  simp only [SolanaWinternitz.bytes_length, List.length_append, hσ, hpath, hsalt, be32,
    List.length_cons, List.length_nil] at hlen
  have hl : Spec.Winternitz.leaf H E p leaf salt σ (octets m) = some (publicLeaf H E p leaf (starts leaf)) :=
    SolanaWinternitz.leaf_sign H hH.length E hcw p leaf (starts leaf) (hstarts leaf) salt (octets m) σ hm hsign
  have hc : climb H p leaf (authPath H p leaves leaf) height (publicLeaf H E p leaf (starts leaf)) =
      (octets pk.1).take 32 := by
    rw [hpk]
    have := path_complete H hH.length p leaves leaf hleaves hleaf
    rwa [show leaves.getD leaf [] = publicLeaf H E p leaf (starts leaf) by
      simp [leaves, List.getD_eq_getElem?_getD, hleaf]] at this
  have hv : Spec.Xmss.verify H E (octets pk.1) (octets m) (bytes s.val) = some leaf := by
    have h4 : (be32 leaf).length = 4 := by simp [be32]
    simp only [Spec.Xmss.verify, hsig, elementLen]
    simp only [List.append_assoc, List.take_left' h4, List.drop_left' h4, beNat_be32 leaf (by simpa [height] using hleaf),
      List.take_left' hsalt, List.drop_left' hsalt, List.take_left' (show σ.length = 32 * E.chains from hσ),
      hleaf]
    have hd : List.drop (E.saltLen + 32 * E.chains) (salt ++ (σ ++ authPath H p leaves leaf)) =
        authPath H p leaves leaf := by
      rw [← List.append_assoc]; exact List.drop_left' (by simp [hsalt, hσ])
    rw [hd, ite_true]
    rw [hl]
    simp only [ite_eq_left_iff]
    exact fun h => absurd hc h
  obtain ⟨r, hr, hmr⟩ := verify_correct h H hH inst E hE pk m s
  cases r with
  | Ok l => exact ⟨l, hr, by rw [hv] at hmr; exact (Option.some.inj hmr.2).symm⟩
  | Err e => rw [hv] at hmr; simp [Answers, hlen, height] at hmr

theorem complete.witness :
    ∃ (S Self Cw : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw) (E : Encoding)
      (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (s : Slice U8)
      (starts : Nat → List (List UInt8)) (leaf : Nat) (salt σ : List UInt8),
      Models h H ∧ EncodingModels inst E ∧ Codewords E ∧
      (∀ i, (starts i).length = E.chains ∧ ∀ x ∈ starts i, x.length = 32) ∧
      leaf < 2 ^ height ∧ salt.length = E.saltLen ∧
      (octets pk.1).take 32 = root H ((octets pk.1).drop 32)
        ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i)) ∧
      sign H E ((octets pk.1).drop 32) leaf (starts leaf) salt (octets m) = some σ ∧
      bytes s.val = be32 leaf ++ salt ++ σ ++ authPath H ((octets pk.1).drop 32)
        ((List.range (2 ^ height)).map fun i => publicLeaf H E ((octets pk.1).drop 32) i (starts i))
        leaf := by
  let Z : List UInt8 → List UInt8 := fun _ => List.replicate 32 0
  let E := SolanaWinternitz.emptyEncoding
  let pk : generic.VerifyingKey Unit Unit := (Array.repeat 50#usize 0#u8, ⟨⟩)
  let p := (octets pk.1).drop 32
  let leaves := (List.range (2 ^ height)).map fun i => publicLeaf Z E p i ([] : List (List UInt8))
  have hz : ∀ i, ∀ x ∈ layer Z p leaves i, x = List.replicate 32 0 := by
    intro i
    cases i with
    | zero =>
      simp only [layer, leaves, List.mem_map]
      rintro _ ⟨j, -, rfl⟩; rfl
    | succ i =>
      simp only [layer, parents, List.mem_map]
      rintro _ ⟨j, -, rfl⟩; rfl
  have hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32 := by
    refine ⟨by simp [leaves], fun l hl => by rw [hz 0 l hl]; simp⟩
  have hroot : root Z p leaves = List.replicate 32 0 := by
    have hl : (layer Z p leaves height).length = 1 := by
      rw [layer_len, hleaves.1]; simp
    rw [root, List.getD_eq_getElem _ _ (by omega)]
    exact hz _ _ (List.getElem_mem _)
  have hpath : authPath Z p leaves 0 = List.replicate 256 0 := by
    refine List.eq_replicate_iff.2 ⟨authPath_length Z (fun _ => by simp [Z]) p leaves hleaves 0
      (by simp [height]), fun b hb => ?_⟩
    simp only [authPath, List.mem_flatten, List.mem_map, List.mem_range] at hb
    obtain ⟨_, ⟨i, -, rfl⟩, hb⟩ := hb
    have key : ∀ (l : List (List UInt8)), (∀ x ∈ l, x = List.replicate 32 0) → ∀ k,
        b ∈ l.getD k [] → b = 0 := by
      intro l hl k hb
      by_cases hk : k < l.length
      · rw [List.getD_eq_getElem _ _ hk, hl _ (List.getElem_mem _)] at hb
        exact List.eq_of_mem_replicate hb
      · rw [List.getD_eq_default _ _ (by omega)] at hb; simp at hb
    exact key _ (hz i) _ hb
  have hs : (Array.repeat 260#usize 0#u8).to_slice.val = List.replicate 260 0#u8 := by
    rw [Array.val_to_slice, Array.repeat_val]; simp
  refine ⟨_, _, _, SolanaWinternitz.zeroHash, Z,
    SolanaWinternitz.constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)), E, pk,
    Array.repeat 32#usize 0#u8, (Array.repeat 260#usize 0#u8).to_slice, fun _ => [], 0, [], [],
    SolanaWinternitz.zeroHash_models, SolanaWinternitz.emptyEnc_models, ?_,
    fun _ => ⟨rfl, by simp⟩, by simp [height], rfl, ?_, rfl, ?_⟩
  · intro _ _ _ _ _ x _ hx
    simp only [E, SolanaWinternitz.emptyEncoding, Option.some.injEq] at hx
    subst hx; exact ⟨rfl, by simp⟩
  · show (octets pk.1).take 32 = root Z p leaves
    rw [hroot, octets, Array.repeat_val]
    simp [bytes]
  · show bytes _ = be32 0 ++ [] ++ [] ++ authPath Z p leaves 0
    have hbz (n : Nat) : bytes (List.replicate n 0#u8) = List.replicate n 0 := by
      simp [bytes, List.map_replicate]
    rw [hpath, hs, hbz, List.append_nil, List.append_nil, show 260 = 4 + 256 from rfl,
      List.replicate_add]
    rfl

end SolanaXmss
