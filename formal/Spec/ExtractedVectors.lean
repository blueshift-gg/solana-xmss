import Spec.Extracted.SolanaXmss.Funs
import Spec.Keccak
import Spec.Bridge
import Spec.TreeBridge
import Spec.Vectors

/-!
The extracted Rust (`Spec/Extracted/`), with its hand-written external models, run on the
crate's vectors (`tests/vectors.json`) under a test `Hash` implementation that computes
Keccak-256 by `Spec.Keccak`. Compiled evaluation (`#guard`), not a kernel proof:
the kernel cannot unfold an extracted `loop`. A red build here means the extraction or an
external model disagrees with the shipped code's documented output.
-/
namespace Spec.ExtractedVectors

open Aeneas Aeneas.Std solana_xmss solana_xmss.solana_winternitz Spec.Vectors Spec.Bridge

/-- Octets as the extracted `[u8; N]` (test data only; zeros on a wrong length). -/
def arr (N : Usize) (l : List UInt8) : Array Std.U8 N :=
  if h : (l.map fun b => (⟨b.toBitVec⟩ : Std.U8)).length = N.val then Array.from _ h
  else Array.repeat N 0#u8

/-- Keccak-256 as a Rust `Hash` implementation (test data only). -/
def keccak : hash.Hash Unit := ⟨fun data => .ok (arr 32#usize (Spec.Keccak.keccak256 (concat data)))⟩

/-- The accepted leaf, `none` on `InvalidSignature`, `some 999` on anything else. -/
def run (m s : List UInt8) : Option Nat :=
  match (generic.VerifyingKey.verify keccak (TreeTargetSum 388#u16)
      ((arr 50#usize publicKey, ()) : generic.VerifyingKey Unit (encoding.TargetSum 388#u16))
      (arr 32#usize m) (arr 1437#usize s)).match with
  | .ok (.Ok l) => some l.val
  | .ok (.Err .InvalidSignature) => none
  | _ => some 999

#guard run leaf0Message leaf0Signature == some 0
#guard run leaf1Message leaf1Signature == some 1
#guard run leaf127Message leaf127Signature == some 127
#guard run leaf128Message leaf128Signature == some 128
#guard run leaf254Message leaf254Signature == some 254
#guard run leaf255Message leaf255Signature == some 255
#guard run relabelledMessage relabelledSignature == none
#guard run outOfRangeMessage outOfRangeSignature == none
#guard run missedSumMessage missedSumSignature == none
#guard run flippedPathMessage flippedPathSignature == none
#guard run otherMessageMessage otherMessageSignature == none

end Spec.ExtractedVectors
