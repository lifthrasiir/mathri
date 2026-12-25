/-
The promises of `erfcinv`, the inverse of the complementary error function `erfc x = 1 - erf x`
(`Mathri.Special.Erfinv.erfcInv`: `erfc (erfcInv u) = u` for `0 < u < 2`).

`erfc⁻¹` is defined on `(0, 2)` and decreasing, and every binary32 or binary64 in there has a finite
result (below `11` and `28` in magnitude). `±0` give `+∞`, `2` gives `-∞`, `1` gives `+0`; `x < 0`, `x > 2`,
`±∞` and NaN give NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR
public import Mathri.Special.Erfinv.Inv

@[expose] public section

namespace Mathri.Special.Erfcinv

open Mathri.F32 FloatLib.Floats FloatLib.Numerics Mathri.Special.Erfinv

/-- `erfcinvf` at `1`, at the poles `±0` and `2`, off the domain, at `±∞` and NaN. -/
def ErfcinvEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 1 → f x = zero32) ∧
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = inf32) ∧
  (∀ x : Binary32, Fin32 x → val x = 2 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 ∨ 2 < val x → ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f inf32) = true ∧ ExecFloat.Binary.isNaN (f ninf32) = true ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary32 ulp of `erfc⁻¹ x` for `0 < x < 2`, and the ends. -/
def ErfcinvSpec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 →
    Fin32 (f x) ∧ |val (f x) - erfcInv (val x)| ≤ 2 ^ p * ulp (erfcInv (val x))) ∧
  ErfcinvEnds32 f

/-- Correct rounding: `RN(erfc⁻¹ x)` for `0 < x < 2`, and the ends. -/
def ErfcinvSpec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (erfcInv (val x))) ∧
  ErfcinvEnds32 f

/-- A binary32 MathriIR function together with its `ErfcinvSpec32`. -/
structure CertifiedErfcinvf where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : ErfcinvSpec32 fn.run p

/-- A binary32 MathriIR function together with its `ErfcinvSpec32CR`. -/
structure CertifiedErfcinvfCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : ErfcinvSpec32CR fn.run

/-- The interval version: on the domain a strict enclosure of the result (`Mathri.F32.EnclX`: the
ends differ only when it is no binary32, so that they are its directed roundings); both ends as
`ErfcinvEnds32` says elsewhere, and at a zero of the function. -/
def ErfcinvSpec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → val x < 2 → EnclX (f x).1 (f x).2 (erfcInv (val x))) ∧
  ErfcinvEnds32 (fun x => (f x).1) ∧ ErfcinvEnds32 (fun x => (f x).2)

/-- A binary32 MathriIR interval function together with its `ErfcinvSpec32In`. -/
structure CertifiedErfcinvfIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : ErfcinvSpec32In fn.run

/-! ## binary64 -/

/-- `erfcinv` at `1`, at the poles `±0` and `2`, off the domain, at `±∞` and NaN. -/
def ErfcinvEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 1 → f x = ExecFloat.Binary.ofNatBits 0) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = ExecFloat.Binary.ofNatBits 0x7ff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 2 → f x = ExecFloat.Binary.ofNatBits 0xfff0000000000000) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 ∨ 2 < F64.val x →
    ExecFloat.Binary.isNaN (f x) = true) ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0x7ff0000000000000)) = true ∧
  ExecFloat.Binary.isNaN (f (ExecFloat.Binary.ofNatBits 0xfff0000000000000)) = true ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true)

/-- Within `2^p` binary64 ulp of `erfc⁻¹ x` for `0 < x < 2`, and the ends. -/
def ErfcinvSpec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.val x < 2 →
    F64.Fin64 (f x) ∧ |F64.val (f x) - erfcInv (F64.val x)| ≤ 2 ^ p * F64.ulp (erfcInv (F64.val x))) ∧
  ErfcinvEnds64 f

/-- Correct rounding: `RN(erfc⁻¹ x)` for `0 < x < 2`, and the ends. -/
def ErfcinvSpec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.val x < 2 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (erfcInv (F64.val x))) ∧
  ErfcinvEnds64 f

/-- A binary64 MathriIR function together with its `ErfcinvSpec64`. -/
structure CertifiedErfcinv where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : ErfcinvSpec64 fn.run p

end Mathri.Special.Erfcinv
