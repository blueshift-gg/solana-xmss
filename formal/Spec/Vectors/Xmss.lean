import Spec.Xmss
import Spec.Keccak
import Spec.Vectors

/-!
The spec on the crate's vectors (`tests/vectors.json`); an independent Python and OpenSSL
verifier gives the same eleven answers, at the default scheme (Keccak-256, target sum 388). Compiled evaluation (`#guard`): one verification is
about 160 Keccak calls, minutes each in the kernel.
-/
namespace Spec.Vectors

open Spec.Xmss

def v (m s : List UInt8) : Option Nat :=
  verify Spec.Keccak.keccak256 (Spec.Winternitz.targetSum 388) publicKey m s

#guard v leaf0Message leaf0Signature == some 0
#guard v leaf1Message leaf1Signature == some 1
#guard v leaf127Message leaf127Signature == some 127
#guard v leaf128Message leaf128Signature == some 128
#guard v leaf254Message leaf254Signature == some 254
#guard v leaf255Message leaf255Signature == some 255
#guard v relabelledMessage relabelledSignature == none
#guard v outOfRangeMessage outOfRangeSignature == none
#guard v missedSumMessage missedSumSignature == none
#guard v flippedPathMessage flippedPathSignature == none
#guard v otherMessageMessage otherMessageSignature == none

/-- The leaf index is big-endian, and 256 is the first one refused (kernel-checked). -/
example : beNat (outOfRangeSignature.take 4) = 256 := by decide

end Spec.Vectors
