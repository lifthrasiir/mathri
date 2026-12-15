/-
The promises of the base-2 logarithms.

`log2 x` is defined for `x > 0`, and every finite positive input has a finite result (its magnitude
is at most `149` for binary32 and `1074` for binary64). The functions return it within the stated
ulps, or correctly rounded. The other inputs follow ISO C: `±0` give `-∞`, negative inputs (`-∞`
included) give NaN, `+∞` gives `+∞`, and NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
import Mathri.F32.Interval
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Interval
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64)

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

/-- The special inputs of an interval version: both ends are the result. -/
def Log2SpecEnds32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (ninf32, ninf32)) ∧
  (∀ x : Binary32, Fin32 x → val x < 0 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧
  ExecFloat.Binary.isNaN (f ninf32).1 = true ∧ ExecFloat.Binary.isNaN (f ninf32).2 = true

/-- The interval version: on every finite positive input an enclosure of `log2 x`
(`Mathri.F32.Encl`), and the special inputs. -/
def Log2Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → 0 < val x → EnclX (f x).1 (f x).2 (Real.logb 2 (val x))) ∧
  Log2SpecEnds32In f

/-- A binary32 MathriIR interval function together with its `Log2Spec32In`. -/
structure CertifiedLog2fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Log2Spec32In fn.run

/-! ## binary64 -/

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

/-- The special inputs of the binary64 interval version: both ends are the result. -/
def Log2SpecEnds64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (ninf64, ninf64)) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < 0 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧
  ExecFloat.Binary.isNaN (f ninf64).1 = true ∧ ExecFloat.Binary.isNaN (f ninf64).2 = true

/-- The binary64 interval version: on every finite positive input a strict enclosure of `log2 x`
(`Mathri.F64.EnclX`: `[n, n]` at `x = 2^n`, `[+0, +0]` at `x = 1`), and the special inputs. -/
def Log2Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → 0 < F64.val x → F64.EnclX (f x).1 (f x).2 (Real.logb 2 (F64.val x))) ∧
  Log2SpecEnds64In f

/-- A binary64 MathriIR interval function together with its `Log2Spec64In`. -/
structure CertifiedLog2In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Log2Spec64In fn.run

end Mathri.Log2
