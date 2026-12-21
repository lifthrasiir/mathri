/-
The promises of the binary64 `rsqrt` (`Mathri.Rsqrt.Spec` has the binary32 ones and `rsqrtR`):
every finite positive input has a finite, normal result between `2^-512` and `2^537`; `+0` gives
`+∞`, `-0` gives `-∞`, `+∞` gives `+0`, every `x < 0` (`-∞` included) and NaN give NaN.
-/
module

public import Mathri.Rsqrt.Spec

@[expose] public section

namespace Mathri.Rsqrt

open Mathri.F64 FloatLib.Floats

/-- `-0` in binary64. -/
def nzero64 : Binary64 := ExecFloat.Binary.ofNatBits 0x8000000000000000

/-- `rsqrt` on `±0`, the negative inputs, `+∞` and NaN. -/
def RsqrtEnds64 (f : Binary64 → Binary64) : Prop :=
  f zero64 = inf64 ∧ f nzero64 = ninf64 ∧ f inf64 = zero64 ∧
  (∀ x : Binary64, Fin64 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f ninf64) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `1/√x` on every finite positive input, and the ends. -/
def RsqrtSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (f x) ∧ |val (f x) - rsqrtR (val x)| ≤ 2 ^ p * ulp (rsqrtR (val x))) ∧
  RsqrtEnds64 f

/-- Correct rounding: `RN(1/√x)` on every finite positive input, and the ends. -/
def RsqrtSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x →
    Fin64 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (rsqrtR (val x))) ∧
  RsqrtEnds64 f

/-- What a correctly rounded `rsqrt` promises in the mode `m`: the rounding of `1/√x` in `m` on
every finite positive input, and the ends. -/
def RsqrtSpec64RM (m : Formats.BinaryInterchange.Model.IEEERoundingMode) (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → IsRound m (rsqrtR (val x)) (f x)) ∧ RsqrtEnds64 f

/-- A binary64 MathriIR function together with its `RsqrtSpec64`. -/
structure CertifiedRsqrt where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : RsqrtSpec64 fn.run p

/-- A binary64 MathriIR function together with its `RsqrtSpec64CR`. -/
structure CertifiedRsqrtCR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : RsqrtSpec64CR fn.run

/-- The binary64 interval version of `rsqrt`: on every finite positive input a strict enclosure of
`1/√x` (`Mathri.F64.EnclX`), `[+∞, +∞]` at `+0`, `[-∞, -∞]` at `-0`, `[+0, +0]` at `+∞`, and
`[NaN, NaN]` at every `x < 0` (`-∞` included) and on NaN. -/
def RsqrtSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → 0 < val x → EnclX (f x).1 (f x).2 (rsqrtR (val x))) ∧
  f zero64 = (inf64, inf64) ∧ f nzero64 = (ninf64, ninf64) ∧ f inf64 = (zero64, zero64) ∧
  (∀ x : Binary64, Fin64 x → val x < 0 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (ExecFloat.Binary.isNaN (f ninf64).1 = true ∧ ExecFloat.Binary.isNaN (f ninf64).2 = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- A binary64 MathriIR interval function together with its `RsqrtSpec64In`. -/
structure CertifiedRsqrtIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : RsqrtSpec64In fn.run

end Mathri.Rsqrt
