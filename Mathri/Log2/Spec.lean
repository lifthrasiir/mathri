/-
The promises of the base-2 logarithms.

`log2 x` is defined for `x > 0`, and every finite positive input has a finite result (its magnitude
is at most `149` for binary32 and `1074` for binary64). The functions return it within the stated
ulps, or correctly rounded. The other inputs follow ISO C: `±0` give `-∞`, negative inputs (`-∞`
included) give NaN, `+∞` gives `+∞`, and NaN gives NaN.
-/
import Mathri.F32.Ops
import Mathri.F64.EFT
import Mathri.IR

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats

/-- `+∞` in binary32. -/
def inf32 : Binary32 := ExecFloat.Binary.ofNatBits 0x7f800000

/-- `-∞` in binary32. -/
def ninf32 : Binary32 := ExecFloat.Binary.ofNatBits 0xff800000

/-- The special inputs, common to every binary32 promise. -/
def Log2SpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ ExecFloat.Binary.isNaN (f ninf32) = true

/-- Within `2^p` binary32 ulp of `log2 x` on every finite positive input, and the special inputs. -/
def Log2Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ |val (f x) - Real.logb 2 (val x)| ≤ 2 ^ p * ulp (Real.logb 2 (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log2Spec32`. -/
structure CertifiedLog2f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Log2Spec32 fn.run p

/-- Correct rounding: `RN(log2 x)` on every finite positive input, and the special inputs. -/
def Log2Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (Real.logb 2 (val x))) ∧
  Log2SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log2Spec32CR`. -/
structure CertifiedLog2fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Log2Spec32CR fn.run

/-! ## binary64 -/

/-- `+∞` in binary64. -/
def inf64 : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- `-∞` in binary64. -/
def ninf64 : Binary64 := ExecFloat.Binary.ofNatBits 0xfff0000000000000

/-- The special inputs, common to every binary64 promise. -/
def Log2SpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true

/-- Within `2^p` binary64 ulp of `log2 x` on every finite positive input, and the special inputs. -/
def Log2Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - Real.logb 2 (F64.val x)| ≤ 2 ^ p * F64.ulp (Real.logb 2 (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log2Spec64`. -/
structure CertifiedLog2 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Log2Spec64 fn.run p

/-- Correct rounding: `RN(log2 x)` on every finite positive input, and the special inputs. -/
def Log2Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (Real.logb 2 (F64.val x))) ∧
  Log2SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log2Spec64CR`. -/
structure CertifiedLog2CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Log2Spec64CR fn.run

end Mathri.Log2
