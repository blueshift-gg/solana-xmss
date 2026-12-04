import Spec.Winternitz

/-!
XMSS verification as `solana-xmss` computes it: DKKW25 (ePrint 2025/055) Construction 3,
Ver, over the Winternitz leaf of Construction 6 (`Spec.Winternitz`). A signature is
`ep ‖ ρ ‖ σ_OTS ‖ path` with `ep` (the leaf index) as 4 big-endian bytes; a public key is
`root ‖ P`.
-/
namespace Spec.Xmss

open Spec.Winternitz

/-- Tree height `h`: `2 ^ h` one-time keys under one root. -/
def height : Nat := 8

/-- Big-endian octets as a number. -/
def beNat (b : List UInt8) : Nat := b.foldl (fun n x => 256 * n + x.toNat) 0

/-- Construction 3, Ver, the path: `n` levels up from `current`, the node at leaf index
`leaf`. Going to level `i + 1`, bit `i` of `leaf` says whether the node so far is the left
child (0) or the right, and the parent's index is `leaf` without its low `i + 1` bits. -/
def climb (p : List UInt8) (leaf : Nat) (path : List UInt8) (n : Nat) (current : List UInt8) :
    List UInt8 :=
  (List.range n).foldl (fun cur i =>
    let sibling := element path i
    if (leaf >>> i) % 2 = 0 then node p (i + 1) (leaf >>> (i + 1)) cur sibling
    else node p (i + 1) (leaf >>> (i + 1)) sibling cur) current

/-- Construction 3, Ver: the leaf index is in range, the one-time signature gives a leaf, and
its authentication path leads to the root. -/
def verify (pk m sig : List UInt8) : Bool :=
  let p := pk.drop elementLen
  let leaf := beNat (sig.take 4)
  leaf < 2 ^ height &&
    match Winternitz.leaf p leaf ((sig.drop 4).take saltLen) ((sig.drop 29).take 828) m with
    | some l => climb p leaf (sig.drop 857) height l == pk.take elementLen
    | none => false

/-! Gen's side of Construction 3, to say what an honest path is. -/

/-- The nodes one level up: node `j` at `level` hashes nodes `2j` and `2j + 1` below it. -/
def parents (p : List UInt8) (level : Nat) (nodes : List (List UInt8)) : List (List UInt8) :=
  (List.range (nodes.length / 2)).map fun j =>
    node p level j (nodes.getD (2 * j) []) (nodes.getD (2 * j + 1) [])

/-- The tree's nodes at a level; level 0 is the leaves. -/
def layer (p : List UInt8) (leaves : List (List UInt8)) : Nat → List (List UInt8)
  | 0 => leaves
  | level + 1 => parents p (level + 1) (layer p leaves level)

/-- Gen's root. -/
def root (p : List UInt8) (leaves : List (List UInt8)) : List UInt8 :=
  (layer p leaves height).getD 0 []

/-- The authentication path of `leaf`: its ancestors' siblings, from the bottom up. -/
def authPath (p : List UInt8) (leaves : List (List UInt8)) (leaf : Nat) : List UInt8 :=
  ((List.range height).map fun i => (layer p leaves i).getD ((leaf >>> i) ^^^ 1) []).flatten

end Spec.Xmss
