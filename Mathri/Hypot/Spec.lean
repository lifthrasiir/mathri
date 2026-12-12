/-
The promises of the Euclidean norms `hypotf` and `hypot`.

`hypot x y = √(x² + y²)` is defined for every pair of reals, and is at least `max(|x|, |y|)`, so it
leaves the finite range: for finite inputs whose norm reaches the format's overflow threshold
(`2^128 - 2^103` for binary32, the midpoint between the largest finite value and `2^128`, which
rounds to the even `2^128`), `RN` gives `+∞`, and the correctly rounded functions return it. A
function within `2^p` ulp returns its result finite, or `+∞` where `+∞` is as good: where a value
within `2^p` ulp of the norm lies beyond the largest finite value. The special inputs follow
ISO C: an infinity gives `+∞` whatever the other input is (NaN included), and otherwise a NaN
gives NaN. Two zeros give `+0`, whatever their signs.
-/
import Mathri.F32.Ops
import Mathri.F32.Directed
import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathri.IR

namespace Mathri.Hypot

open Mathri.F32 FloatLib.Floats

/-- The norm of a pair of reals. -/
noncomputable def norm (x y : ℝ) : ℝ := Real.sqrt (x ^ 2 + y ^ 2)

/-- `+∞` in binary32. -/
def inf32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7f800000

/-- `-∞` in binary32. -/
def ninf32 : Binary32 := ExecFloat.Binary.ofNatBits 0xff800000

/-- `+0` in binary32. -/
def zero32 : Binary32 := ExecFloat.Binary.ofNatBits 0

/-- Whether a binary32 value is an infinity. -/
def IsInf32 (x : Binary32) : Prop := x = inf32 ∨ x = ninf32

/-- The binary32 overflow threshold: from it up, `RN` gives `+∞`. -/
irreducible_def ovf32 : ℝ := 2 ^ 128 - 2 ^ 103

/-- The largest finite binary32 value. -/
irreducible_def max32 : ℝ := 2 ^ 128 - 2 ^ 104

/-- The special inputs and the zeros, common to every binary32 promise. -/
def HypotSpecEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, IsInf32 x ∨ IsInf32 y → f x y = inf32) ∧
  (∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ¬(IsInf32 x ∨ IsInf32 y) → ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary32, Fin32 x → Fin32 y → val x = 0 → val y = 0 → f x y = zero32)

/-- Within `2^p` binary32 ulp of `√(x² + y²)` on every pair of finite inputs, or `+∞` where a value
within `2^p` ulp is beyond the largest finite one; and the special inputs. -/
def HypotSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y →
    (Fin32 (f x y) ∧
      |val (f x y) - norm (val x) (val y)| ≤ 2 ^ p * ulp (norm (val x) (val y))) ∨
    (f x y = inf32 ∧ max32 < norm (val x) (val y) + 2 ^ p * ulp (norm (val x) (val y)))) ∧
  HypotSpecEnds32 f

/-- A binary32 MathriIR function together with its `HypotSpec32`. -/
structure CertifiedHypotf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : HypotSpec32 fn.run p

/-- Correct rounding: `RN(√(x² + y²))` on every pair of finite inputs below the overflow threshold,
`+∞` from it up; and the special inputs. -/
def HypotSpec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → norm (val x) (val y) < ovf32 →
    Fin32 (f x y) ∧
      val (f x y) = Formats.BinaryInterchange.Model.roundAt fmt (norm (val x) (val y))) ∧
  (∀ x y : Binary32, Fin32 x → Fin32 y → ovf32 ≤ norm (val x) (val y) → f x y = inf32) ∧
  HypotSpecEnds32 f

/-- A binary32 MathriIR function together with its `HypotSpec32CR`. -/
structure CertifiedHypotfCR where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : HypotSpec32CR fn.run

/-- The interval version: on every pair of finite inputs a strict enclosure of `√(x² + y²)`
(`Mathri.F32.EnclX`: its ends differ only around a value that is no binary32, which the directed
roundings of `mathri_hypotf_cr` rely on); at the special inputs both ends are the result of `HypotSpecEnds32`: `+∞` for
an infinity, NaN for a NaN otherwise, `+0` for two zeros. -/
def HypotSpec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y → EnclX (f x y).1 (f x y).2 (norm (val x) (val y))) ∧
  HypotSpecEnds32 (fun x y => (f x y).1) ∧ HypotSpecEnds32 (fun x y => (f x y).2)

/-- A binary32 MathriIR interval function together with its `HypotSpec32In`. -/
structure CertifiedHypotfIn where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : HypotSpec32In fn.run

/-! ## binary64 -/

/-- `+∞` in binary64. -/
def inf64 : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- `-∞` in binary64. -/
def ninf64 : Binary64 := ExecFloat.Binary.ofNatBits 0xfff0000000000000

/-- `+0` in binary64. -/
def zero64 : Binary64 := ExecFloat.Binary.ofNatBits 0

/-- Whether a binary64 value is an infinity. -/
def IsInf64 (x : Binary64) : Prop := x = inf64 ∨ x = ninf64

/-- The binary64 overflow threshold: from it up, `RN` gives `+∞`. -/
irreducible_def ovf64 : ℝ := 2 ^ 1024 - 2 ^ 970

/-- The largest finite binary64 value. -/
irreducible_def max64 : ℝ := 2 ^ 1024 - 2 ^ 971

/-- The special inputs and the zeros, common to every binary64 promise. -/
def HypotSpecEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, IsInf64 x ∨ IsInf64 y → f x y = inf64) ∧
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ¬(IsInf64 x ∨ IsInf64 y) → ExecFloat.Binary.isNaN (f x y) = true) ∧
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → F64.val x = 0 → F64.val y = 0 → f x y = zero64)

/-- Within `2^p` binary64 ulp of `√(x² + y²)` on every pair of finite inputs, or `+∞` where a value
within `2^p` ulp is beyond the largest finite one; and the special inputs. -/
def HypotSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y →
    (F64.Fin64 (f x y) ∧
      |F64.val (f x y) - norm (F64.val x) (F64.val y)| ≤
        2 ^ p * F64.ulp (norm (F64.val x) (F64.val y))) ∨
    (f x y = inf64 ∧
      max64 < norm (F64.val x) (F64.val y) + 2 ^ p * F64.ulp (norm (F64.val x) (F64.val y)))) ∧
  HypotSpecEnds64 f

/-- A binary64 MathriIR function together with its `HypotSpec64`. -/
structure CertifiedHypot where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : HypotSpec64 fn.run p

/-- Correct rounding: `RN(√(x² + y²))` on every pair of finite inputs below the overflow threshold,
`+∞` from it up; and the special inputs. -/
def HypotSpec64CR (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → norm (F64.val x) (F64.val y) < ovf64 →
    F64.Fin64 (f x y) ∧
      F64.val (f x y) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (norm (F64.val x) (F64.val y))) ∧
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → ovf64 ≤ norm (F64.val x) (F64.val y) →
    f x y = inf64) ∧
  HypotSpecEnds64 f

/-- A binary64 MathriIR function together with its `HypotSpec64CR`. -/
structure CertifiedHypotCR where
  fn : Mathri.IR.Fn2D
  theorem_ : String
  sound : HypotSpec64CR fn.run

/-- The interval version: on every pair of finite inputs an enclosure of `√(x² + y²)`
(`Mathri.F64.Encl`); at the special inputs both ends are the result of `HypotSpecEnds64`. -/
def HypotSpec64In (f : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y → F64.Encl (f x y).1 (f x y).2 (norm (F64.val x) (F64.val y))) ∧
  HypotSpecEnds64 (fun x y => (f x y).1) ∧ HypotSpecEnds64 (fun x y => (f x y).2)

/-- A binary64 MathriIR interval function together with its `HypotSpec64In`. -/
structure CertifiedHypotIn where
  fn : Mathri.IR.Fn2DI
  theorem_ : String
  sound : HypotSpec64In fn.run

end Mathri.Hypot
