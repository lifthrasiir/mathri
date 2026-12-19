/-
The promises of the base-10 logarithms.

`log10 x` is defined for `x > 0`, and every finite positive input has a finite result (its magnitude
is below `46` for binary32 and `324` for binary64). The functions return it within the stated ulps,
or correctly rounded. The other inputs are those of `log2` (`Mathri.Log2.Log2SpecEnds32`,
`Log2SpecEnds64`): `±0` give `-∞`, negative inputs (`-∞` included) give NaN, `+∞` gives `+∞`, and
NaN gives NaN.
-/
module

public import Mathri.Log2.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Log10

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- Within `2^p` binary32 ulp of `log10 x` on every finite positive input, and the special inputs. -/
def Log10Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ |val (f x) - Real.logb 10 (val x)| ≤ 2 ^ p * ulp (Real.logb 10 (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log10Spec32`. -/
structure CertifiedLog10f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Log10Spec32 fn.run p

/-- Correct rounding: `RN(log10 x)` on every finite positive input, and the special inputs. -/
def Log10Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.logb 10 (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log10Spec32CR`. -/
structure CertifiedLog10fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Log10Spec32CR fn.run

/-- The interval version: on every finite positive input a strict enclosure of `log10 x`
(`Mathri.F32.EnclX`: `[k, k]` at `x = 10^k`, `0 ≤ k ≤ 10`, the only exact values), and the special
inputs of `log2f_in`'s. -/
def Log10Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → EnclX (f x).1 (f x).2 (Real.logb 10 (val x))) ∧
  Log2SpecEnds32In f

/-- A binary32 MathriIR interval function together with its `Log10Spec32In`. -/
structure CertifiedLog10fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Log10Spec32In fn.run

/-! ## binary64 -/

/-- Within `2^p` binary64 ulp of `log10 x` on every finite positive input, and the special inputs. -/
def Log10Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.logb 10 (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.logb 10 (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log10Spec64`. -/
structure CertifiedLog10 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Log10Spec64 fn.run p

/-- Correct rounding: `RN(log10 x)` on every finite positive input, and the special inputs. -/
def Log10Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.logb 10 (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log10Spec64CR`. -/
structure CertifiedLog10CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Log10Spec64CR fn.run

/-- The binary64 interval version: on every finite positive input a strict enclosure of `log10 x`
(`Mathri.F64.EnclX`: `[k, k]` at `x = 10^k`, `0 ≤ k ≤ 22`, the only exact values), and the special inputs of
`log2`'s. -/
def Log10Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.EnclX (f x).1 (f x).2 (Real.logb 10 (F64.val x))) ∧
  Log2SpecEnds64In f

/-- A binary64 MathriIR interval function together with its `Log10Spec64In`. -/
structure CertifiedLog10In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Log10Spec64In fn.run

end Mathri.Log10
