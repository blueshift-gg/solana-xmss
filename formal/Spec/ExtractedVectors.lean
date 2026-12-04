import Spec.Extracted.SolanaXmss.Funs
import Spec.Vectors

/-!
The extracted Rust (`Spec/Extracted/`), with its hand-written external models, run on the
crate's vectors (`tests/vectors.json`). Compiled evaluation (`#guard`), not a kernel proof:
the kernel cannot unfold an extracted `loop`. A red build here means the extraction or an
external model disagrees with the shipped code's documented output.
-/
namespace Spec.ExtractedVectors

open Aeneas Aeneas.Std solana_xmss Spec.Vectors

/-- Octets as the extracted `[u8; N]` (test data only; zeros on a wrong length). -/
def arr (N : Usize) (l : List UInt8) : Array Std.U8 N :=
  if h : (l.map fun b => (⟨b.toBitVec⟩ : Std.U8)).length = N.val then Array.from _ h
  else Array.repeat N 0#u8

/-- 1 accepted, 0 `InvalidSignature`, 2 anything else. -/
def run (m s : List UInt8) : Nat :=
  match (VerifyingKey.verify (arr 41#usize publicKey) (arr 32#usize m) (arr 1041#usize s)).match with
  | .ok (.Ok ()) => 1
  | .ok (.Err .InvalidSignature) => 0
  | _ => 2

#guard run leaf0Message leaf0Signature == 1
#guard run leaf1Message leaf1Signature == 1
#guard run leaf127Message leaf127Signature == 1
#guard run leaf128Message leaf128Signature == 1
#guard run leaf254Message leaf254Signature == 1
#guard run leaf255Message leaf255Signature == 1
#guard run relabelledMessage relabelledSignature == 0
#guard run outOfRangeMessage outOfRangeSignature == 0
#guard run missedSumMessage missedSumSignature == 0
#guard run flippedPathMessage flippedPathSignature == 0
#guard run otherMessageMessage otherMessageSignature == 0

end Spec.ExtractedVectors
