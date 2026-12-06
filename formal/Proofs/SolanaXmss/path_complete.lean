import Spec.Extracted.SolanaXmss.Funs
import Spec.Xmss
import Spec.TreeBridge
open Aeneas.Std Spec.Bridge Spec.Winternitz Spec.Xmss solana_xmss solana_xmss.solana_winternitz

namespace SolanaXmss

private theorem xor_one (x : Nat) : x ^^^ 1 = 2 * (x / 2) + (x + 1) % 2 := by
  have h1 : (x ^^^ 1) / 2 = x / 2 := by rw [Nat.xor_div_two]; simp
  have h2 : (x ^^^ 1) % 2 = (x + 1) % 2 := Nat.xor_mod_two_eq
  omega

private theorem element_flatten (xs : List (List UInt8)) (hxs : ∀ x ∈ xs, x.length = 32)
    (i : Nat) : element xs.flatten i = xs.getD i [] := by
  induction xs generalizing i with
  | nil => simp [element]
  | cons x xs ih =>
    have hx : x.length = 32 := hxs x (by simp)
    cases i with
    | zero => simp [element, elementLen, hx]
    | succ i =>
      rw [List.flatten_cons, List.getD_cons_succ, ← ih (fun y hy => hxs y (by simp [hy]))]
      simp only [element, elementLen]
      rw [show 32 * (i + 1) = x.length + 32 * i by omega, ← List.drop_drop, List.drop_left]

variable (H : List UInt8 → List UInt8) (p : List UInt8) (leaves : List (List UInt8))

private theorem layer_length (i : Nat) : (layer H p leaves i).length = leaves.length / 2 ^ i := by
  induction i with
  | zero => simp [layer]
  | succ i ih => simp [layer, parents, ih, Nat.pow_succ, Nat.div_div_eq_div_mul]

private theorem layer_elem (hH : ∀ x, (H x).length = 32) (hl : ∀ l ∈ leaves, l.length = 32) :
    ∀ i, ∀ x ∈ layer H p leaves i, x.length = 32
  | 0 => hl
  | _ + 1 => by simp [layer, parents, node, hH]

private theorem parents_getD (lvl : Nat) (nodes : List (List UInt8)) (j : Nat)
    (hj : j < nodes.length / 2) : (parents H p lvl nodes).getD j [] =
      node H p lvl j (nodes.getD (2 * j) []) (nodes.getD (2 * j + 1) []) := by
  rw [parents, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

private theorem climb_succ (leaf : Nat) (path : List UInt8) (n : Nat) (cur : List UInt8) :
    climb H p leaf path (n + 1) cur =
      let c := climb H p leaf path n cur
      if (leaf >>> n) % 2 = 0 then node H p (n + 1) (leaf >>> (n + 1)) c (element path n)
      else node H p (n + 1) (leaf >>> (n + 1)) (element path n) c := by
  simp only [climb, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem climb_layer (hH : ∀ x, (H x).length = 32)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32)
    (leaf : Nat) (hleaf : leaf < 2 ^ height) :
    ∀ n ≤ height, climb H p leaf (authPath H p leaves leaf) n (leaves.getD leaf []) =
      (layer H p leaves n).getD (leaf >>> n) []
  | 0, _ => by simp [climb, layer]
  | n + 1, hn => by
    have hlen : (layer H p leaves n).length = 2 ^ (height - n) := by
      rw [layer_length, hleaves.1, Nat.pow_div (by omega) (by omega)]
    have hx : leaf >>> n < 2 ^ (height - n) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
        Nat.sub_add_cancel (by omega)]
      exact hleaf
    have hsib : element (authPath H p leaves leaf) n =
        (layer H p leaves n).getD ((leaf >>> n) ^^^ 1) [] := by
      unfold authPath
      rw [element_flatten]
      · simp [List.getD_eq_getElem?_getD, show n < height by omega]
      · simp only [List.mem_map, List.mem_range]
        rintro _ ⟨i, hi, rfl⟩
        have hlen' : (layer H p leaves i).length = 2 ^ (height - i) := by
          rw [layer_length, hleaves.1, Nat.pow_div (by omega) (by omega)]
        have hx' : leaf >>> i < 2 ^ (height - i) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add,
            Nat.sub_add_cancel (by omega)]
          exact hleaf
        have := Nat.xor_lt_two_pow hx' (Nat.one_lt_two_pow (by omega) |>.trans_le' le_rfl)
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact layer_elem H p leaves hH hleaves.2 i _ (List.getElem_mem _)
    have hj : leaf >>> (n + 1) = (leaf >>> n) / 2 := by
      rw [Nat.shiftRight_add, Nat.shiftRight_one]
    have hjlt : (leaf >>> n) / 2 < (layer H p leaves n).length / 2 := by
      have he : 2 ^ (height - n) = 2 * 2 ^ (height - (n + 1)) := by
        rw [← Nat.pow_succ']; congr 1; omega
      rw [hlen, he]; generalize leaf >>> n = x at hx ⊢; omega
    rw [climb_succ, climb_layer hH hleaves leaf hleaf n (by omega), hsib, hj, xor_one]
    simp only [layer]
    rw [parents_getD H p _ _ _ hjlt]
    generalize leaf >>> n = x
    split <;> congr 2 <;> omega

theorem path_complete (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat)
    (hleaves : leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32)
    (hleaf : leaf < 2 ^ height) :
    climb H p leaf (authPath H p leaves leaf) height (leaves.getD leaf []) = root H p leaves := by
  rw [climb_layer H p leaves hH hleaves leaf hleaf height le_rfl, root,
    Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hleaf]

theorem path_complete.witness :
    ∃ (H : List UInt8 → List UInt8) (_p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat),
      (∀ x, (H x).length = 32) ∧
        (leaves.length = 2 ^ height ∧ ∀ l ∈ leaves, l.length = 32) ∧ leaf < 2 ^ height :=
  ⟨fun _ => List.replicate 32 0, [], List.replicate (2 ^ height) (List.replicate 32 0), 0,
    fun _ => List.length_replicate, ⟨List.length_replicate, fun l hl => by
      rw [List.eq_of_mem_replicate hl, List.length_replicate]⟩, Nat.two_pow_pos _⟩

end SolanaXmss
