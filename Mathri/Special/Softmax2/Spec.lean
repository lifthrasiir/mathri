/-
The promises of `softmax2f` and `softmax2`: `e^x / (e^x + e^y)` (`value`), the first component
of the softmax of two values, defined for every pair of reals and in `(0, 1)`.

The infinite inputs take the limits: with `e^(+∞) = ∞` and `e^(-∞) = 0`, one infinity against a
different value gives `1` or `+0`. Two equal infinities have no limit and give NaN; so does a NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Softmax2

open FloatLib.Floats

/-- `e^x / (e^x + e^y)`. -/
noncomputable def value (x y : ℝ) : ℝ := Real.exp x / (Real.exp x + Real.exp y)

/-! ## binary32 -/

section
open Mathri.F32

/-- `+1` in binary32. -/
def one32 : Binary32 := ExecFloat.Binary.ofNatBits 0x3f800000

/-- The special inputs of `softmax2f`: a NaN, or two equal infinities, give NaN; otherwise an infinite
input gives the limit, `1` or `+0`. -/
def Softmax2Ends32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  ExecFloat.Binary.isNaN (f inf32 inf32) = true ∧
  ExecFloat.Binary.isNaN (f ninf32 ninf32) = true ∧
  (∀ y : Binary32, ExecFloat.Binary.isNaN y = false → y ≠ inf32 →
    f inf32 y = one32 ∧ f y inf32 = zero32) ∧
  (∀ y : Binary32, ExecFloat.Binary.isNaN y = false → y ≠ ninf32 →
    f ninf32 y = zero32 ∧ f y ninf32 = one32)

/-- Within `2^p` binary32 ulp of `e^x / (e^x + e^y)` on every pair of finite inputs; and the special
inputs. -/
def Softmax2Spec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y →
    Fin32 (f x y) ∧
      |val (f x y) - value (val x) (val y)| ≤ 2 ^ p * ulp (value (val x) (val y))) ∧
  Softmax2Ends32 f

/-- Correct rounding on every pair of finite inputs; and the special inputs. -/
def Softmax2Spec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y : Binary32, Fin32 x → Fin32 y →
    Fin32 (f x y) ∧
      val (f x y) = Formats.BinaryInterchange.Model.roundAt fmt (value (val x) (val y))) ∧
  Softmax2Ends32 f

/-- A binary32 MathriIR function together with its `Softmax2Spec32`. -/
structure CertifiedSoftmax2f where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : Softmax2Spec32 fn.run p

end

/-! ## binary64 -/

section
open Mathri.F64

/-- `+1` in binary64. -/
def one64 : Binary64 := ExecFloat.Binary.ofNatBits 0x3ff0000000000000

/-- The special inputs of `softmax2`, as `Softmax2Ends32`. -/
def Softmax2Ends64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, ExecFloat.Binary.isNaN x = true ∨ ExecFloat.Binary.isNaN y = true →
    ExecFloat.Binary.isNaN (f x y) = true) ∧
  ExecFloat.Binary.isNaN (f inf64 inf64) = true ∧
  ExecFloat.Binary.isNaN (f ninf64 ninf64) = true ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → y ≠ inf64 →
    f inf64 y = one64 ∧ f y inf64 = zero64) ∧
  (∀ y : Binary64, ExecFloat.Binary.isNaN y = false → y ≠ ninf64 →
    f ninf64 y = zero64 ∧ f y ninf64 = one64)

/-- Within `2^p` binary64 ulp of `e^x / (e^x + e^y)` on every pair of finite inputs; and the special
inputs. -/
def Softmax2Spec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧
      |val (f x y) - value (val x) (val y)| ≤ 2 ^ p * ulp (value (val x) (val y))) ∧
  Softmax2Ends64 f

/-- Correct rounding on every pair of finite inputs; and the special inputs. -/
def Softmax2Spec64CR (f : Binary64 → Binary64 → Binary64) : Prop :=
  (∀ x y : Binary64, Fin64 x → Fin64 y →
    Fin64 (f x y) ∧
      val (f x y) = Formats.BinaryInterchange.Model.roundAt fmt (value (val x) (val y))) ∧
  Softmax2Ends64 f

/-- A binary64 MathriIR function together with its `Softmax2Spec64`. -/
structure CertifiedSoftmax2 where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : Softmax2Spec64 fn.run p

end

end Mathri.Special.Softmax2
