import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss

namespace SolanaXmss

private theorem node_length (p : List UInt8) (l i : Nat) (a b : List UInt8) :
    (node p l i a b).length = 23 := by
  simp [node, trunc, SolanaWinternitz.keccak256_length, elementLen]

private theorem xor_one (a : Nat) : a ^^^ 1 = if a % 2 = 0 then a + 1 else a - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  split <;> rename_i h <;> cases i with
  | zero => simp [Nat.testBit_zero]; omega
  | succ i =>
    first
      | (have : (a + 1) / 2 = a / 2 := by omega)
        simp [Nat.testBit_succ, this]
      | (have : (a - 1) / 2 = a / 2 := by omega)
        simp [Nat.testBit_succ, this]

private theorem layer_spec (p : List UInt8) (leaves : List (List UInt8))
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23) :
    ∀ i, i ≤ height → (layer p leaves i).length = 2 ^ (height - i) ∧
      ∀ l ∈ layer p leaves i, l.length = 23
  | 0, _ => hleaves
  | i + 1, hi => by
    have ih := (layer_spec p leaves hleaves i (by omega)).1
    have e : height - i = (height - (i + 1)) + 1 := by omega
    constructor
    · simp only [layer, parents, List.length_map, List.length_range, ih]
      rw [e, pow_succ]; omega
    · intro l hl
      simp only [layer, parents, List.mem_map] at hl
      obtain ⟨j, _, rfl⟩ := hl
      exact node_length ..

private theorem element_flatten : ∀ (L : List (List UInt8)), (∀ l ∈ L, l.length = 23) →
    ∀ i, i < L.length → element L.flatten i = L.getD i []
  | [], _, i, hi => by simp at hi
  | l :: L, h, 0, _ => by
    have hl := h l (by simp)
    simp [element, elementLen, hl]
  | l :: L, h, i + 1, hi => by
    have hl := h l (by simp)
    have ih := element_flatten L (fun x hx => h x (by simp [hx])) i (by simpa using hi)
    simp only [element, elementLen] at ih ⊢
    have e : 23 * (i + 1) = l.length + 23 * i := by omega
    rw [List.flatten_cons, e, List.drop_length_add_append, ih]
    simp

private theorem element_authPath (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23)
    (hleaf : leaf < 2 ^ height) (n : Nat) (hn : n < height) :
    element (authPath p leaves leaf) n = (layer p leaves n).getD ((leaf >>> n) ^^^ 1) [] := by
  unfold authPath
  rw [element_flatten _ _ n (by simpa using hn)]
  · simp [List.getD, hn]
  · intro l hl
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨i, hi, rfl⟩ := hl
    obtain ⟨hlen, h23⟩ := layer_spec p leaves hleaves i (by omega)
    have e : height - i = (height - (i + 1)) + 1 := by omega
    have hb : (leaf >>> i) ^^^ 1 < (layer p leaves i).length := by
      rw [hlen, xor_one, e, pow_succ]
      have : leaf >>> i < 2 ^ (height - (i + 1)) * 2 := by
        rw [← pow_succ, ← e, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
          ← pow_add, Nat.sub_add_cancel (by omega)]
        exact hleaf
      have hp : 0 < 2 ^ (height - (i + 1)) := by positivity
      split <;> omega
    rw [List.getD_eq_getElem _ _ hb]
    exact h23 _ (List.getElem_mem hb)

private theorem climb_layer (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23)
    (hleaf : leaf < 2 ^ height) : ∀ n, n ≤ height →
    climb p leaf (authPath p leaves leaf) n (leaves.getD leaf []) =
      (layer p leaves n).getD (leaf >>> n) []
  | 0, _ => by simp [climb, layer]
  | n + 1, hn => by
    have ih := climb_layer p leaves leaf hleaves hleaf n (by omega)
    unfold climb at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [element_authPath p leaves leaf hleaves hleaf n (by omega)]
    have hlen := (layer_spec p leaves hleaves n (by omega)).1
    have e : height - n = (height - (n + 1)) + 1 := by omega
    have ha : leaf >>> n < 2 ^ (height - (n + 1)) * 2 := by
      rw [← pow_succ, ← e, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity),
        ← pow_add, Nat.sub_add_cancel (by omega)]
      exact hleaf
    have hs : leaf >>> (n + 1) = (leaf >>> n) / 2 := Nat.shiftRight_succ ..
    have hj : leaf >>> (n + 1) < (layer p leaves n).length / 2 := by
      rw [hlen, e, pow_succ]; omega
    have hr : (layer p leaves (n + 1)).getD (leaf >>> (n + 1)) [] =
        node p (n + 1) (leaf >>> (n + 1)) ((layer p leaves n).getD (2 * leaf >>> (n + 1)) [])
          ((layer p leaves n).getD (2 * leaf >>> (n + 1) + 1) []) := by
      simp only [layer, parents]
      rw [List.getD_eq_getElem _ _ (by simpa using hj)]
      simp only [List.getElem_map, List.getElem_range]
    rw [hr, xor_one]
    split <;> rename_i h
    · rw [show 2 * leaf >>> (n + 1) = leaf >>> n by omega,
        show leaf >>> n + 1 = leaf >>> n + 1 from rfl]
    · rw [show 2 * leaf >>> (n + 1) + 1 = leaf >>> n by omega,
        show 2 * leaf >>> (n + 1) = leaf >>> n - 1 by omega]

theorem path_complete (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23)
    (hleaf : leaf < 2 ^ height) :
    climb p leaf (authPath p leaves leaf) height (leaves.getD leaf []) = root p leaves := by
  rw [climb_layer p leaves leaf hleaves hleaf height (Nat.le_refl _), root,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hleaf]

theorem path_complete.witness :
    ∃ (_p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat),
      (leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 23) ∧ leaf < 2 ^ height :=
  ⟨[], List.replicate 256 (List.replicate 23 0), 0, ⟨List.length_replicate .., by
    intro l hl; rw [List.eq_of_mem_replicate hl]; exact List.length_replicate ..⟩, by decide⟩

end SolanaXmss
