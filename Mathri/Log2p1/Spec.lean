/-
The promises of `log2p1 x = log2(1 + x)` (C23).

`log2p1` is defined for `x > -1`; every finite input above `-1` has a finite result (at most `128`
for binary32 and `1024` for binary64 in magnitude). The functions return it within the stated
ulps, or correctly rounded. The other inputs follow ISO C (Annex F): `±0` give `±0`, `-1` gives
`-∞`, inputs below `-1` (`-∞` included) give NaN, `+∞` gives `+∞`, and NaN gives NaN.
-/
module

public import Mathri.F32.Special
public import Mathri.F64.Special
public import Mathri.F32.Word
import Mathri.F32.Interval
public import Mathri.F32.Directed
public import Mathri.F64.EFT
public import Mathri.F64.Interval
public import Mathri.F64.Directed
public import Mathri.IR

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F32 FloatLib.Floats
open Mathri.F64 (inf64 ninf64)

/-- `log2p1 x = log2(1 + x)`. -/
noncomputable def log2p1R (x : ℝ) : ℝ := Real.logb 2 (1 + x)

/-- The special inputs, common to every binary32 promise. -/
def Log2p1SpecEnds32 (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = x) ∧
  (∀ x : Binary32, Fin32 x → val x = -1 → f x = ninf32) ∧
  (∀ x : Binary32, Fin32 x → val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ ExecFloat.Binary.isNaN (f ninf32) = true

/-- Within `2^p` binary32 ulp of `log2(1 + x)` on every finite nonzero `x > -1`, and the special
inputs. -/
def Log2p1Spec32 (f : Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → val x ≠ 0 →
    Fin32 (f x) ∧ |val (f x) - log2p1R (val x)| ≤ 2 ^ p * ulp (log2p1R (val x))) ∧
  Log2p1SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log2p1Spec32`. -/
structure CertifiedLog2p1f where
  fn : Mathri.IR.Fn1
  p : ℤ
  theorem_ : String
  sound : Log2p1Spec32 fn.run p

/-- Correct rounding: `RN(log2(1 + x))` on every finite nonzero `x > -1`, and the special inputs. -/
def Log2p1Spec32CR (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → val x ≠ 0 →
    Fin32 (f x) ∧ val (f x) = Formats.BinaryInterchange.Model.roundAt fmt (log2p1R (val x))) ∧
  Log2p1SpecEnds32 f

/-- A binary32 MathriIR function together with its `Log2p1Spec32CR`. -/
structure CertifiedLog2p1fCR where
  fn : Mathri.IR.Fn1
  theorem_ : String
  sound : Log2p1Spec32CR fn.run

/-- The special inputs of the binary32 interval version: both ends are the result. -/
def Log2p1SpecEnds32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → val x = 0 → f x = (x, x)) ∧
  (∀ x : Binary32, Fin32 x → val x = -1 → f x = (ninf32, ninf32)) ∧
  (∀ x : Binary32, Fin32 x → val x < -1 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf32 = (inf32, inf32) ∧
  ExecFloat.Binary.isNaN (f ninf32).1 = true ∧ ExecFloat.Binary.isNaN (f ninf32).2 = true

/-- The binary32 interval version: on every finite nonzero `x > -1` a strict enclosure of
`log2(1 + x)` (`Mathri.F32.EnclX`), and the special inputs. -/
def Log2p1Spec32In (f : Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → val x ≠ 0 → EnclX (f x).1 (f x).2 (log2p1R (val x))) ∧
  Log2p1SpecEnds32In f

/-- A binary32 MathriIR interval function together with its `Log2p1Spec32In`. -/
structure CertifiedLog2p1fIn where
  fn : Mathri.IR.Fn1I
  theorem_ : String
  sound : Log2p1Spec32In fn.run

/-- The promise of a correctly rounded program in the rounding mode `m`: on every finite nonzero
`x > -1` the rounding of `log2(1 + x)` in `m` (`Mathri.F32.IsRound`), and the special inputs. -/
def Log2p1Spec32RM (m : Mathri.F32.Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, Fin32 x → -1 < val x → val x ≠ 0 → IsRound m (log2p1R (val x)) (f x)) ∧
  Log2p1SpecEnds32 f

/-! ## binary64 -/

/-- The special inputs, common to every binary64 promise. -/
def Log2p1SpecEnds64 (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = x) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = -1 → f x = ninf64) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < -1 → ExecFloat.Binary.isNaN (f x) = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf64 = inf64 ∧ ExecFloat.Binary.isNaN (f ninf64) = true

/-- Within `2^p` binary64 ulp of `log2(1 + x)` on every finite nonzero `x > -1`, and the special
inputs. -/
def Log2p1Spec64 (f : Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧
      |F64.val (f x) - log2p1R (F64.val x)| ≤ 2 ^ p * F64.ulp (log2p1R (F64.val x))) ∧
  Log2p1SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log2p1Spec64`. -/
structure CertifiedLog2p1 where
  fn : Mathri.IR.Fn1D
  p : ℤ
  theorem_ : String
  sound : Log2p1Spec64 fn.run p

/-- Correct rounding: `RN(log2(1 + x))` on every finite nonzero `x > -1`, and the special inputs. -/
def Log2p1Spec64CR (f : Binary64 → Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x → F64.val x ≠ 0 →
    F64.Fin64 (f x) ∧
      F64.val (f x) = Formats.BinaryInterchange.Model.roundAt F64.fmt (log2p1R (F64.val x))) ∧
  Log2p1SpecEnds64 f

/-- A binary64 MathriIR function together with its `Log2p1Spec64CR`. -/
structure CertifiedLog2p1CR where
  fn : Mathri.IR.Fn1D
  theorem_ : String
  sound : Log2p1Spec64CR fn.run

/-- The special inputs of the binary64 interval version: both ends are the result. -/
def Log2p1SpecEnds64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → F64.val x = 0 → f x = (x, x)) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x = -1 → f x = (ninf64, ninf64)) ∧
  (∀ x : Binary64, F64.Fin64 x → F64.val x < -1 →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
    ExecFloat.Binary.isNaN (f x).1 = true ∧ ExecFloat.Binary.isNaN (f x).2 = true) ∧
  f inf64 = (inf64, inf64) ∧
  ExecFloat.Binary.isNaN (f ninf64).1 = true ∧ ExecFloat.Binary.isNaN (f ninf64).2 = true

/-- The binary64 interval version: on every finite nonzero `x > -1` a strict enclosure of
`log2(1 + x)` (`Mathri.F64.EnclX`), and the special inputs. -/
def Log2p1Spec64In (f : Binary64 → Binary64 × Binary64) : Prop :=
  (∀ x : Binary64, F64.Fin64 x → -1 < F64.val x → F64.val x ≠ 0 →
    F64.EnclX (f x).1 (f x).2 (log2p1R (F64.val x))) ∧
  Log2p1SpecEnds64In f

/-- A binary64 MathriIR interval function together with its `Log2p1Spec64In`. -/
structure CertifiedLog2p1In where
  fn : Mathri.IR.Fn1DI
  theorem_ : String
  sound : Log2p1Spec64In fn.run

end Mathri.Log2p1
