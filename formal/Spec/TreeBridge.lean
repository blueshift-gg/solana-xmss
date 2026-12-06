import Spec.Bridge
import Spec.Xmss

/-!
From the extracted tree verifier to the spec: what it means for `verify`'s result to be
the spec's answer.
-/
namespace Spec.Bridge

open Aeneas.Std solana_xmss solana_xmss.solana_winternitz

/-- `verify`'s result `r` is the spec's answer `v` for a signature slice whose length is
the scheme's exactly when `lengthOk`: `InvalidLength` when it is not; otherwise `Ok(leaf)`
when Ver accepts at `leaf`, `InvalidSignature` when it refuses. -/
def Answers (lengthOk : Prop) (v : Option Nat) :
    core.result.Result U32 solana_winternitz.Error → Prop
  | .Ok leaf => lengthOk ∧ v = some leaf.val
  | .Err e => (lengthOk ∧ e = solana_winternitz.Error.InvalidSignature ∧ v = none) ∨
      (¬ lengthOk ∧ e = solana_winternitz.Error.InvalidLength)

end Spec.Bridge
