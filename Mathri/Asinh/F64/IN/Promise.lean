/-
What the binary64 interval versions `asinh_in`, `acosh_in` and `atanh_in` promise, as the binary32
ones (`Mathri.Asinh.AsinhSpec32In` and the like): a strict enclosure (`Mathri.F64.EnclX`) on every
finite input of the domain, the IEEE value as both ends at the infinities and poles, `[NaN, NaN]`
elsewhere.
-/
module

public import Mathri.Asinh.Spec
public import Mathri.F64.Directed

@[expose] public section

namespace Mathri.Asinh

open FloatLib.Floats Mathri.F64

/-- The interval version of `asinh`: on every finite input a strict enclosure of `arsinh x`,
`[x, x]` at the signed zeros and at `±∞`, NaN for NaN. -/
def AsinhSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → EnclX (f x).1 (f x).2 (Real.arsinh (val x))) ∧
  f inf64 = (inf64, inf64) ∧ f ninf64 = (ninf64, ninf64) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = (x, x))

/-- The interval version of `acosh`: on every finite input at least `1` a strict enclosure of
`arcosh x` (`[+0, +0]` at `1`), `[+∞, +∞]` at `+∞`, NaN elsewhere. -/
def AcoshSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → 1 ≤ val x → EnclX (f x).1 (f x).2 (Real.arcosh (val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) =
    (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) ∧
  f inf64 = (inf64, inf64) ∧
  (∀ x : Binary64, ¬ (Fin64 x ∧ 1 ≤ val x) → x ≠ inf64 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true)

/-- The interval version of `atanh`: on every finite input of `(-1, 1)` a strict enclosure of
`artanh x`, `[x, x]` at the signed zeros, `[±∞, ±∞]` at `±1`, NaN outside `[-1, 1]`. -/
def AtanhSpec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, Fin64 x → |val x| < 1 → EnclX (f x).1 (f x).2 (Real.artanh (val x))) ∧
  f (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) = (inf64, inf64) ∧
  f (ExecFloat.Binary.ofNatBits 0xbff0000000000000) = (ninf64, ninf64) ∧
  (∀ x : Binary64, ¬ (Fin64 x ∧ |val x| ≤ 1) →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, Fin64 x → val x = 0 → f x = (x, x))

/-- A binary64 MathriIR interval function together with its `AsinhSpec64In`. -/
structure CertifiedAsinhIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AsinhSpec64In fn.run

/-- A binary64 MathriIR interval function together with its `AcoshSpec64In`. -/
structure CertifiedAcoshIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AcoshSpec64In fn.run

/-- A binary64 MathriIR interval function together with its `AtanhSpec64In`. -/
structure CertifiedAtanhIn where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : AtanhSpec64In fn.run

end Mathri.Asinh
