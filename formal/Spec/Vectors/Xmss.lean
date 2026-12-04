import Spec.Xmss
import Spec.Vectors

/-!
The spec on the crate's vectors (`tests/vectors.json`); an independent Python and OpenSSL
verifier gives the same eleven answers. Compiled evaluation (`#guard`): one verification is
about 160 Keccak calls, minutes each in the kernel.
-/
namespace Spec.Vectors

open Spec.Xmss

#guard verify publicKey leaf0Message leaf0Signature
#guard verify publicKey leaf1Message leaf1Signature
#guard verify publicKey leaf127Message leaf127Signature
#guard verify publicKey leaf128Message leaf128Signature
#guard verify publicKey leaf254Message leaf254Signature
#guard verify publicKey leaf255Message leaf255Signature
#guard !verify publicKey relabelledMessage relabelledSignature
#guard !verify publicKey outOfRangeMessage outOfRangeSignature
#guard !verify publicKey missedSumMessage missedSumSignature
#guard !verify publicKey flippedPathMessage flippedPathSignature
#guard !verify publicKey otherMessageMessage otherMessageSignature

/-- The leaf index is big-endian, and 256 is the first one refused (kernel-checked). -/
example : beNat (outOfRangeSignature.take 4) = 256 := by decide

end Spec.Vectors
