/-
The promises of `rootn` (ISO C23 7.12.7.8), in binary32 and binary64.

`rootn(x, n)` is the `n`-th root of `x`, `x^(1/n)`, for any integer `n ≠ 0` (C's `int64_t`): for
`x > 0` Mathlib's real power `x^(1/n)`, and for `x < 0` and an odd `n` the real root `-|x|^(1/n)`;
`x < 0` with an even `n`, and `n = 0`, are domain errors (a NaN).

The results never leave the finite range for `|n| ≥ 2`; for `n = -1` (`1/x`) they do, and a
correctly rounded function returns `±∞` from the overflow threshold up, a function within `2^p`
ulp where a value within `2^p` ulp of the root lies beyond the largest finite value (`Close32`).

The special values follow Annex F (F.10.4.8) (`RootnEnds`), with a NaN for `n = 0`; the sign of a
zero result on a finite input is not stated (none occurs: `|x^(1/n)| ≥ 2^-128`).
-/
module

public import Mathri.Pow.Spec
public import Mathri.IR.IntervalN
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Rootn

open Mathri.F32 FloatLib.Floats Mathri.Pow
open Mathri.F64 (RN64 Close64)

/-! ## The real function -/

/-- `x^(1/n)`, the real `n`-th root: `|x|^(1/n)` with the sign of `x` (an odd root for `x < 0`). -/
noncomputable def rootR (x : ℝ) (n : ℤ) : ℝ :=
  if x < 0 then -((-x) ^ ((1 : ℝ) / n)) else x ^ ((1 : ℝ) / n)

/-- An odd `int64_t`. -/
def OddN (n : BitVec 64) : Prop := n.toInt % 2 = 1

/-! ## The special values, for any binary interchange format -/

section Ends

variable {B : Type} (nan fin : B → Bool) (v : B → ℝ) (bits : B → ℕ) (ofW : ℕ → B) (K : PWords)

open Classical in
/-- `rootn` on the inputs of Annex F, F.10.4.8, `n = 0` and a NaN: `n = 0` and a NaN `x` give a
NaN; `x = ±0` gives `±∞` (odd `n < 0`), `+∞` (even `n < 0`), `+0` (even `n > 0`), `±0` (odd
`n > 0`); `x = -∞` with an even `n` gives a NaN, otherwise `x = ±∞` gives `x` for `n > 0` and the
zero of its sign for `n < 0`; finite `x < 0` with an even `n` gives a NaN. -/
def RootnEnds (f : B → BitVec 64 → B) : Prop :=
  let inf := PInf nan fin
  let zero := PZero fin v
  let sg := PSg bits ofW K
  let neg := PNeg bits K
  (∀ x, nan (f x 0) = true) ∧
  (∀ x n, nan x = true → nan (f x n) = true) ∧
  (∀ x n, zero x → n ≠ 0 →
    f x n = if n.toInt < 0 then (if OddN n then sg x K.inf else ofW K.inf)
      else (if OddN n then x else ofW 0)) ∧
  (∀ x n, inf x → n ≠ 0 → neg x → ¬OddN n → nan (f x n) = true) ∧
  (∀ x n, inf x → n ≠ 0 → (neg x → OddN n) → f x n = if n.toInt < 0 then sg x 0 else x) ∧
  (∀ x n, fin x = true → v x < 0 → n ≠ 0 → ¬OddN n → nan (f x n) = true)

end Ends

/-! ## binary32 -/

/-- `rootn`'s special values in binary32. -/
def RootnEnds32 (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  RootnEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw32 f

/-- The inputs where `rootn` is a real root: finite `x ≠ 0`, `n ≠ 0`, with `x > 0` or `n` odd. -/
def RootnDom32 (x : Binary32) (n : BitVec 64) : Prop :=
  Fin32 x ∧ val x ≠ 0 ∧ n ≠ 0 ∧ (0 < val x ∨ OddN n)

/-- `rootnf` within `2^p` ulp. -/
def RootnSpec32 (f : Binary32 → BitVec 64 → Binary32) (p : ℤ) : Prop :=
  (∀ x n, RootnDom32 x n → Close32 (f x n) (rootR (val x) n.toInt) p) ∧ RootnEnds32 f

/-- `rootnf` correctly rounded. -/
def RootnSpec32CR (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  (∀ x n, RootnDom32 x n → RN32 (f x n) (rootR (val x) n.toInt)) ∧ RootnEnds32 f

/-- A binary32 `rootn` with its `RootnSpec32`. -/
structure CertifiedRootnf where
  fn : Mathri.IR.Fn2N
  p : ℤ
  theorem_ : String
  sound : RootnSpec32 fn.run p

/-- A correctly rounded binary32 `rootn`. -/
structure CertifiedRootnfCR where
  fn : Mathri.IR.Fn2N
  theorem_ : String
  sound : RootnSpec32CR fn.run

/-- The interval version of `rootnf`: on `RootnDom32` a strict enclosure `[lo, hi]` of the root
(`Mathri.F32.EnclX`), and the special values at both ends. -/
def RootnSpec32In (f : Binary32 → BitVec 64 → Binary32 × Binary32) : Prop :=
  (∀ x n, RootnDom32 x n → EnclX (f x n).1 (f x n).2 (rootR (val x) n.toInt)) ∧
    RootnEnds32 (fun x n => (f x n).1) ∧ RootnEnds32 (fun x n => (f x n).2)

/-- An interval binary32 `rootn`. -/
structure CertifiedRootnfIn where
  fn : Mathri.IR.Fn2NI
  theorem_ : String
  sound : RootnSpec32In fn.run

/-! ## binary64 -/

/-- `rootn`'s special values in binary64. -/
def RootnEnds64 (f : Binary64 → BitVec 64 → Binary64) : Prop :=
  RootnEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw64 f

/-- The inputs where `rootn` is a real root, in binary64. -/
def RootnDom64 (x : Binary64) (n : BitVec 64) : Prop :=
  F64.Fin64 x ∧ F64.val x ≠ 0 ∧ n ≠ 0 ∧ (0 < F64.val x ∨ OddN n)

/-- `rootn` within `2^p` ulp. -/
def RootnSpec64 (f : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  (∀ x n, RootnDom64 x n → Close64 (f x n) (rootR (F64.val x) n.toInt) p) ∧ RootnEnds64 f

/-- A binary64 `rootn` that may fail outside `RootnNF64`: within `2^p` ulp where a run does not
fail. -/
def RootnSpec64F (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool)
    (p : ℤ) : Prop :=
  (∀ x n, RootnDom64 x n → fails x n = false → Close64 (f x n) (rootR (F64.val x) n.toInt) p) ∧
    RootnEnds64 f ∧ (∀ x n, -4 ≤ n.toInt → n.toInt ≤ 4 → fails x n = false)

/-- A binary64 `rootn` with its `RootnSpec64`, that never fails. -/
structure CertifiedRootn where
  fn : Mathri.IR.Fn2ND
  p : ℤ
  theorem_ : String
  sound : RootnSpec64 fn.run p
  noFail : ∀ x n, fn.fails x n = false

/-! ### Correctly rounded, and the interval version -/

/-- No run of a binary64 `rootn` with `-4 ≤ n ≤ 4` fails. -/
def RootnNF64 (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  ∀ x n, -4 ≤ n.toInt → n.toInt ≤ 4 → fails x n = false

/-- A correctly rounded binary64 `rootn` that may fail outside `RootnNF64`: correctly rounded where
a run does not fail. -/
def RootnSpec64CR (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool) :
    Prop :=
  (∀ x n, RootnDom64 x n → fails x n = false → RN64 (f x n) (rootR (F64.val x) n.toInt)) ∧
    RootnEnds64 f ∧ RootnNF64 fails

/-- A correctly rounded binary64 `rootn`. It can fail where no search backs a TMD axiom: `sound`
says that a run that does not fail is correctly rounded, and that no run with `-4 ≤ n ≤ 4` fails,
with no axiom. -/
structure CertifiedRootnCR where
  fn : Mathri.IR.Fn2ND
  theorem_ : String
  sound : RootnSpec64CR fn.run fn.fails

/-- The interval version of `rootn`: where a run does not fail, on `RootnDom64` a strict
enclosure of the root, the special values at both ends elsewhere, and no failure for
`-4 ≤ n ≤ 4`. -/
def RootnSpec64In (f : Binary64 → BitVec 64 → Binary64 × Binary64)
    (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  (∀ x n, RootnDom64 x n → fails x n = false →
      F64.EnclX (f x n).1 (f x n).2 (rootR (F64.val x) n.toInt)) ∧
    RootnEnds64 (fun x n => (f x n).1) ∧ RootnEnds64 (fun x n => (f x n).2) ∧ RootnNF64 fails

/-- An interval binary64 `rootn`, as `CertifiedRootnCR`. -/
structure CertifiedRootnIn where
  fn : Mathri.IR.Fn2NDI
  theorem_ : String
  sound : RootnSpec64In fn.run fn.fails

end Mathri.Rootn
