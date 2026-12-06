import Spec.Bridge
import Spec.Xmss

/-!
From the extracted tree to the spec: a Rust `TreeEncoding` implementation is a spec
`Encoding` whose tree signature is `ep ‖ ρ ‖ σ_OTS ‖ path`.
-/
namespace Spec.Bridge

open Aeneas.Std solana_xmss solana_xmss.solana_winternitz Spec.Winternitz

/-- The Rust `TreeEncoding` implementation `inst` is the spec encoding `E`: its one-time
encoding is `E` (`EncodingModels`), and its tree signature is
`4 + SIGNATURE_LEN + 32 · height` bytes, the same bytes through `as_ref` and `as_mut`. -/
structure TreeEncodingModels {Self TS Cw Sig Err Err' : Type}
    (inst : TreeEncoding Self TS Cw Sig Err Err') (E : Encoding) : Prop where
  encoding : EncodingModels inst.solana_winternitzencodingEncodingInst E
  signature : ∀ sig, ∃ s back,
    inst.coreconvertAsRefSelf_TreeSignatureSliceU8Inst.as_ref sig = Result.ok s ∧
    inst.coreconvertAsMutSelf_TreeSignatureSliceU8Inst.as_mut sig = Result.ok (s, back) ∧
      s.val.length = 4 + E.saltLen + 32 * E.chains + 32 * Spec.Xmss.height

/-- `verify`'s result `r` is the spec's answer `v`: `Ok(leaf)` when Ver accepts at `leaf`,
`InvalidSignature` when it refuses. -/
def Answers (v : Option Nat) : core.result.Result U32 solana_winternitz.Error → Prop
  | .Ok leaf => v = some leaf.val
  | .Err e => e = solana_winternitz.Error.InvalidSignature ∧ v = none

/-- The crate's `TargetSum<T>` tree implementation. -/
abbrev TreeTargetSum (T : U16) :=
  encoding.TargetSum.Insts.Solana_xmssTreeEncodingSignature1437ArrayU836Signature1177ErrorError T
/-- The crate's `Checksum<4>` tree implementation. -/
abbrev TreeChecksum4 :=
  encoding.Checksum4.Insts.Solana_xmssTreeEncodingSignature2404ArrayU867Signature2144ErrorError
/-- The crate's `Checksum<8>` tree implementation. -/
abbrev TreeChecksum8 :=
  encoding.Checksum8.Insts.Solana_xmssTreeEncodingSignature1348ArrayU834Signature1088ErrorError

end Spec.Bridge
