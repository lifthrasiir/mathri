/-
The promises of `compoundn` (ISO C23 7.12.7.2), in binary32 and binary64.

`compoundn(x, n)` is `(1 + x)^n` for an integer `n` (C's `int64_t`), on `x ≥ -1`: for `x > -1`
the integer power of the positive real `1 + x`; `x < -1` is a domain error (a NaN).

The results leave the finite range on both sides (`(1 + x)^n` for large `|n|`); a function within
`2^p` ulp returns `+∞` where a value within `2^p` ulp lies beyond the largest finite value
(`Close32`), and may return `+0` below the least subnormal.

The special values follow Annex F (F.10.4.2) (`CompoundnEnds`), with MPFR's `mpfr_compound_si`:

    n = 0, x ≥ -1 or a NaN             → 1
    n = 0, x < -1 (-∞ too)             → NaN
    x a NaN, n ≠ 0                     → NaN
    x = ±0                             → 1
    x = -1                             → +∞ for n < 0 (a pole), +0 for n > 0
    x = +∞                             → +∞ for n > 0, +0 for n < 0
    x < -1 (-∞ too), n ≠ 0             → NaN
-/
module

public import Mathri.Pow.Spec
public import Mathri.IR.IntervalN
public import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F32 FloatLib.Floats Mathri.Pow

/-! ## The special values, for any binary interchange format -/

section Ends

variable {B : Type} (nan fin : B → Bool) (v : B → ℝ) (bits : B → ℕ) (ofW : ℕ → B) (K : PWords)

/-- `compoundn` on the inputs of Annex F, F.10.4.2, and below `-1`. -/
def CompoundnEnds (f : B → BitVec 64 → B) : Prop :=
  let inf := PInf nan fin
  let zero := PZero fin v
  let neg := PNeg bits K
  -- `x < -1`, `-∞` too, is a domain error, even for `n = 0`
  let below := fun x => (fin x = true ∧ v x < -1) ∨ (inf x ∧ neg x)
  (∀ x, ¬below x → f x 0 = ofW K.one) ∧
  (∀ x n, below x → nan (f x n) = true) ∧
  (∀ x n, nan x = true → n ≠ 0 → nan (f x n) = true) ∧
  (∀ x n, zero x → f x n = ofW K.one) ∧
  (∀ x n, fin x = true → v x = -1 → n ≠ 0 → f x n = if n.toInt < 0 then ofW K.inf else ofW 0) ∧
  (∀ x n, inf x → ¬neg x → n ≠ 0 → f x n = if n.toInt < 0 then ofW 0 else ofW K.inf)

end Ends

/-! ## binary32 -/

/-- `compoundn`'s special values in binary32. -/
def CompoundnEnds32 (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  CompoundnEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw32 f

/-- The inputs where `compoundn` is a real power: finite `x > -1`, `x ≠ 0`, `n ≠ 0`. -/
def CompoundnDom32 (x : Binary32) (n : BitVec 64) : Prop :=
  Fin32 x ∧ -1 < val x ∧ val x ≠ 0 ∧ n ≠ 0

/-- `compoundnf` within `2^p` ulp. -/
def CompoundnSpec32 (f : Binary32 → BitVec 64 → Binary32) (p : ℤ) : Prop :=
  (∀ x n, CompoundnDom32 x n → Close32 (f x n) ((1 + val x) ^ n.toInt) p) ∧ CompoundnEnds32 f

/-- A binary32 `compoundn` with its `CompoundnSpec32`. -/
structure CertifiedCompoundnf where
  fn : Mathri.IR.Fn2N
  p : ℤ
  theorem_ : String
  sound : CompoundnSpec32 fn.run p

/-- `compoundnf` correctly rounded. -/
def CompoundnSpec32CR (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  (∀ x n, CompoundnDom32 x n → RN32 (f x n) ((1 + val x) ^ n.toInt)) ∧ CompoundnEnds32 f

/-- A correctly rounded binary32 `compoundn`. -/
structure CertifiedCompoundnfCR where
  fn : Mathri.IR.Fn2N
  theorem_ : String
  sound : CompoundnSpec32CR fn.run

/-- The interval version of `compoundnf`: on `CompoundnDom32` a strict enclosure `[lo, hi]` of
`(1 + x)^n`, and the special values at both ends. -/
def CompoundnSpec32In (f : Binary32 → BitVec 64 → Binary32 × Binary32) : Prop :=
  (∀ x n, CompoundnDom32 x n → EnclX (f x n).1 (f x n).2 ((1 + val x) ^ n.toInt)) ∧
    CompoundnEnds32 (fun x n => (f x n).1) ∧ CompoundnEnds32 (fun x n => (f x n).2)

/-- An interval binary32 `compoundn`. -/
structure CertifiedCompoundnfIn where
  fn : Mathri.IR.Fn2NI
  theorem_ : String
  sound : CompoundnSpec32In fn.run

/-! ## binary64 -/

/-- `compoundn`'s special values in binary64. -/
def CompoundnEnds64 (f : Binary64 → BitVec 64 → Binary64) : Prop :=
  CompoundnEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw64 f

/-- The inputs where `compoundn` is a real power, in binary64. -/
def CompoundnDom64 (x : Binary64) (n : BitVec 64) : Prop :=
  F64.Fin64 x ∧ -1 < F64.val x ∧ F64.val x ≠ 0 ∧ n ≠ 0

/-- `compoundn` within `2^p` ulp. -/
def CompoundnSpec64 (f : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  (∀ x n, CompoundnDom64 x n → Close64 (f x n) ((1 + F64.val x) ^ n.toInt) p) ∧ CompoundnEnds64 f

/-- A binary64 `compoundn` with its `CompoundnSpec64`, that never fails. -/
structure CertifiedCompoundn where
  fn : Mathri.IR.Fn2ND
  p : ℤ
  theorem_ : String
  sound : CompoundnSpec64 fn.run p
  noFail : ∀ x n, fn.fails x n = false

end Mathri.Compoundn
