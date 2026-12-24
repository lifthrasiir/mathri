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
open Mathri.F64 (RN64 Close64)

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

/-! ### Correctly rounded, and the interval version -/

/-- Where Liouville's bound decides `(1 + x)^n` at `2^-248` (with the side rule). -/
def CnFarN (x : ℝ) (n : ℤ) : Prop :=
  n = -1 ∨ n = 2 ∨
    (n = -2 ∧ ((1 / 2 ^ 43 ≤ |x| ∧ x ≤ 2 ^ 96) ∨ 2 ^ 165 ≤ x ∨ |x| < 1 / 2 ^ 58))

/-- `1 + x` is a binary64. -/
def CnExact (x : Binary64) : Prop := ∃ X : Binary64, F64.Fin64 X ∧ F64.val X = 1 + F64.val x

/-- Where `pow_tmd` extends `compoundn`'s inputs that never fail: `1 + x` a binary64 and
`-180 ≤ n ≤ 13113` (`n ≠ 0` by the domain). -/
def CnTmdN (x : Binary64) (n : ℤ) : Prop := CnExact x ∧ -180 ≤ n ∧ n ≤ 13113

/-- Where no run of a binary64 `compoundn` fails: `n = 1`, Liouville's ranges (`CnFarN`),
`|x| < 2^-126`, and where `pow_tmd` decides (`CnTmdN`). -/
def CompoundnNF64 (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  ∀ x n, (n.toInt = 1 ∨ CnFarN (F64.val x) n.toInt ∨ |F64.val x| < 1 / 2 ^ 126 ∨
    CnTmdN x n.toInt) → fails x n = false

/-- A correctly rounded binary64 `compoundn` that may fail outside `CompoundnNF64`. -/
def CompoundnSpec64CR (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool) :
    Prop :=
  (∀ x n, CompoundnDom64 x n → fails x n = false → RN64 (f x n) ((1 + F64.val x) ^ n.toInt)) ∧
    CompoundnEnds64 f ∧ CompoundnNF64 fails

/-- A binary64 `compoundn` that may fail outside `CompoundnNF64`: within `2^p` ulp where a run
does not fail. -/
def CompoundnSpec64F (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool)
    (p : ℤ) : Prop :=
  (∀ x n, CompoundnDom64 x n → fails x n = false → Close64 (f x n) ((1 + F64.val x) ^ n.toInt) p) ∧
    CompoundnEnds64 f ∧ CompoundnNF64 fails

/-- A correctly rounded binary64 `compoundn`, as `Mathri.Rootn.CertifiedRootnCR`. -/
structure CertifiedCompoundnCR where
  fn : Mathri.IR.Fn2ND
  theorem_ : String
  sound : CompoundnSpec64CR fn.run fn.fails

/-- The interval version of `compoundn`: where a run does not fail, on `CompoundnDom64` a strict
enclosure of `(1 + x)^n`, the special values at both ends elsewhere, and no failure on
`CompoundnNF64`'s inputs. -/
def CompoundnSpec64In (f : Binary64 → BitVec 64 → Binary64 × Binary64)
    (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  (∀ x n, CompoundnDom64 x n → fails x n = false →
      F64.EnclX (f x n).1 (f x n).2 ((1 + F64.val x) ^ n.toInt)) ∧
    CompoundnEnds64 (fun x n => (f x n).1) ∧ CompoundnEnds64 (fun x n => (f x n).2) ∧
    CompoundnNF64 fails

/-- An interval binary64 `compoundn`. -/
structure CertifiedCompoundnIn where
  fn : Mathri.IR.Fn2NDI
  theorem_ : String
  sound : CompoundnSpec64In fn.run fn.fails

end Mathri.Compoundn
