/-
The promises of `pow`, `pown` and `powr` (ISO C23 7.12.7.5–7.12.7.7), in binary32 and binary64.

On finite inputs the exact result is a real power: `pow(x, y) = x^y` for `x > 0`, or for `x < 0`
and an integer `y`, `pown(x, n) = x^n` for `x ≠ 0` and any integer `n` (C's `int64_t`, the
two's-complement word of 64 bits), `powr(x, y) = x^y = e^(y·log x)` for `x > 0`. Mathlib's
`Real.rpow` agrees with all three: for `x < 0` it is `e^(y·log|x|)·cos(πy)`, which is `x^y` at an
integer `y` (`powR_neg_int`).

Like `hypot`, the powers leave the finite range on finite inputs. A correctly rounded function
returns `±∞` from the overflow threshold up (the sign of `x^y`), as `RN` does; a function within
`2^p` ulp returns its result finite, or `±∞` where a value within `2^p` ulp of `x^y` lies beyond
the largest finite value. The results below the range need nothing special: `RN(x^y)` is a
subnormal or zero, and a value within `2^p` ulp of `x^y` is finite.

The special values follow Annex F (F.10.4.5–F.10.4.7) (`PowEnds`, `PownEnds`, `PowrEnds`); the
sign of a zero result on a finite input (`RN(x^y) = 0`) is not stated.
-/
module

public import Mathri.F32.Ops
public import Mathri.F32.Directed
public import Mathri.F64.Directed
public import Mathri.F64.EFT
public import Mathri.IR
public import Mathri.IR.IntervalN
public import Mathri.IR.IntervalFails

@[expose] public section

namespace Mathri.Pow

open Mathri.F32 FloatLib.Floats

/-! ## The real functions -/

/-- `x^y`: Mathlib's real power, `e^(y·log x)` for `x > 0`. -/
noncomputable def powR (x y : ℝ) : ℝ := x ^ y

/-- An integer value. -/
def IsInt (r : ℝ) : Prop := ∃ n : ℤ, r = n

/-- An odd integer value. -/
def IsOddInt (r : ℝ) : Prop := ∃ n : ℤ, r = 2 * n + 1

/-- At an integer exponent, Mathlib's real power is the integer power, for any sign of `x`. -/
theorem powR_int (x : ℝ) (n : ℤ) : powR x n = x ^ n := Real.rpow_intCast x n

/-! ## The special values, for any binary interchange format -/

/-- The words of a format that the special values use: `1`, `+∞` and the sign bit. -/
structure PWords where
  one : ℕ
  inf : ℕ
  sgn : ℕ

def pw32 : PWords := ⟨0x3f800000, 0x7f800000, 0x80000000⟩

def pw64 : PWords := ⟨0x3ff0000000000000, 0x7ff0000000000000, 0x8000000000000000⟩

section Ends

variable {B : Type} (nan fin : B → Bool) (v : B → ℝ) (bits : B → ℕ) (ofW : ℕ → B) (K : PWords)

/-- The sign bit. -/
def PNeg (x : B) : Prop := K.sgn ≤ bits x

/-- An infinity. -/
def PInf (x : B) : Prop := fin x = false ∧ nan x = false

/-- A finite zero. -/
def PZero (x : B) : Prop := fin x = true ∧ v x = 0

open Classical in
/-- The word `w` with the sign of `x`. -/
noncomputable def PSg (x : B) (w : ℕ) : B := ofW (if PNeg bits K x then w + K.sgn else w)

open Classical in
/-- `pow` on the inputs of Annex F, F.10.4.5: `y = ±0`, `x = +1`, a NaN, `x = ±0`, `y = ±∞`,
`x = ±∞` and finite `x < 0` with finite non-integer `y`. -/
def PowEnds (f : B → B → B) : Prop :=
  let neg := PNeg bits K
  let inf := PInf nan fin
  let zero := PZero fin v
  let sg := PSg bits ofW K
  -- `pow(x, ±0) = 1` for any `x`, even a NaN; `pow(+1, y) = 1` for any `y`, even a NaN
  (∀ x y, zero y → f x y = ofW K.one) ∧
  (∀ y, f (ofW K.one) y = ofW K.one) ∧
  -- otherwise a NaN in, a NaN out
  (∀ x y, (nan x = true ∨ nan y = true) → ¬zero y → bits x ≠ K.one → nan (f x y) = true) ∧
  -- `x = ±0`: `±∞` or `+∞` below 0, `±0` or `+0` above, by whether `y` is an odd integer
  (∀ x y, zero x → nan y = false → ¬zero y →
    f x y = if fin y = true ∧ IsOddInt (v y) then (if neg y then sg x K.inf else x)
      else (if neg y then ofW K.inf else ofW 0)) ∧
  -- `y = ±∞` and finite `x ≠ 0`: `1` at `x = -1`, else `+∞` or `+0` by `|x| < 1` and the sign of `y`
  (∀ x y, inf y → fin x = true → v x ≠ 0 →
    f x y = if |v x| = 1 then ofW K.one
      else if (|v x| < 1 ↔ neg y) then ofW K.inf else ofW 0) ∧
  -- `x = ±∞` and `y` neither a NaN nor a zero: `±∞` above 0, `±0` below; the sign of `x` only for
  -- an odd integer `y`
  (∀ x y, inf x → nan y = false → ¬zero y →
    f x y = if neg x ∧ fin y = true ∧ IsOddInt (v y) then (if neg y then ofW K.sgn else ofW (K.inf + K.sgn))
      else (if neg y then ofW 0 else ofW K.inf)) ∧
  -- finite `x < 0` and finite non-integer `y`
  (∀ x y, fin x = true → v x < 0 → fin y = true → ¬IsInt (v y) → nan (f x y) = true)

open Classical in
/-- `pown` on the inputs of Annex F, F.10.4.6: `n = 0`, a NaN, `x = ±0` and `x = ±∞`. -/
def PownEnds (f : B → BitVec 64 → B) : Prop :=
  let inf := PInf nan fin
  let zero := PZero fin v
  let sg := PSg bits ofW K
  let odd (n : BitVec 64) : Prop := n.toInt % 2 = 1
  -- `pown(x, 0) = 1` for any `x`, even a NaN
  (∀ x, f x 0 = ofW K.one) ∧
  (∀ x n, nan x = true → n ≠ 0 → nan (f x n) = true) ∧
  -- `x = ±0`: `±∞` (odd `n < 0`), `+∞` (even `n < 0`), `+0` (even `n > 0`), `±0` (odd `n > 0`)
  (∀ x n, zero x → n ≠ 0 →
    f x n = if n.toInt < 0 then (if odd n then sg x K.inf else ofW K.inf)
      else (if odd n then x else ofW 0)) ∧
  -- `x = ±∞`: as `pown(±0, -n)`
  (∀ x n, inf x → n ≠ 0 →
    f x n = if 0 < n.toInt then (if odd n then x else ofW K.inf)
      else (if odd n then sg x 0 else ofW 0))

open Classical in
/-- `powr` on the inputs of Annex F, F.10.4.7, and NaN: `x < 0` (`-∞` included, `-0` not), the
zeros and `+∞` with `y = ±0`, `+1` with `y = ±∞` and a NaN give a NaN; `y = ±0` gives `1` on finite
`x > 0`; `x = ±0` gives `+∞` or `+0` by the sign of `y`, `x = +∞` the opposite; finite `x > 0`, `≠ 1`,
with `y = ±∞` gives `+∞` or `+0` by `x < 1` and the sign of `y`; `x = +1` gives `1` on finite `y`. -/
def PowrEnds (f : B → B → B) : Prop :=
  let neg := PNeg bits K
  let inf := PInf nan fin
  let zero := PZero fin v
  (∀ x y, (nan x = true ∨ nan y = true) → nan (f x y) = true) ∧
  (∀ x y, nan y = false → ((fin x = true ∧ v x < 0) ∨ (inf x ∧ neg x)) → nan (f x y) = true) ∧
  (∀ x y, (zero x ∨ (inf x ∧ ¬neg x)) → zero y → nan (f x y) = true) ∧
  (∀ x y, fin x = true → 0 < v x → zero y → f x y = ofW K.one) ∧
  (∀ x y, zero x → nan y = false → ¬zero y → f x y = if neg y then ofW K.inf else ofW 0) ∧
  (∀ x y, inf x → ¬neg x → nan y = false → ¬zero y → f x y = if neg y then ofW 0 else ofW K.inf) ∧
  (∀ y, inf y → nan (f (ofW K.one) y) = true) ∧
  (∀ y, fin y = true → f (ofW K.one) y = ofW K.one) ∧
  (∀ x y, inf y → fin x = true → 0 < v x → v x ≠ 1 →
    f x y = if (v x < 1 ↔ neg y) then ofW K.inf else ofW 0)

end Ends

/-! ## binary32 -/

/-- The binary32 overflow threshold: from it up, `RN` gives `+∞`. -/
irreducible_def ovf32 : ℝ := 2 ^ 128 - 2 ^ 103

/-- The largest finite binary32 value. -/
irreducible_def max32 : ℝ := 2 ^ 128 - 2 ^ 104

/-- `±∞` in binary32, with the sign of `r`. -/
noncomputable def infOf32 (r : ℝ) : Binary32 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0xff800000 else 0x7f800000)

/-- Correct rounding of a real result: `RN(r)` below the overflow threshold, `±∞` from it up. -/
def RN32 (z : Binary32) (r : ℝ) : Prop :=
  (|r| < ovf32 → Fin32 z ∧ val z = Formats.BinaryInterchange.Model.roundAt fmt r) ∧
  (ovf32 ≤ |r| → z = infOf32 r)

/-- Within `2^p` ulp of a real result, or `±∞` where a value within `2^p` ulp of it lies beyond
the largest finite value. -/
def Close32 (z : Binary32) (r : ℝ) (p : ℤ) : Prop :=
  (Fin32 z ∧ |val z - r| ≤ 2 ^ p * ulp r) ∨ (z = infOf32 r ∧ max32 < |r| + 2 ^ p * ulp r)

/-- `pow`'s special values in binary32. -/
def PowEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  PowEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw32 f

/-- The inputs where `pow` is a real power: finite `x ≠ 0` and `y`, with `x > 0` or `y` an
integer. -/
def PowDom32 (x y : Binary32) : Prop :=
  Fin32 x ∧ Fin32 y ∧ val x ≠ 0 ∧ (0 < val x ∨ IsInt (val y))

/-- `powf` within `2^p` ulp. -/
def PowSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y, PowDom32 x y → Close32 (f x y) (powR (val x) (val y)) p) ∧ PowEnds32 f

/-- `powf` correctly rounded. -/
def PowSpec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y, PowDom32 x y → RN32 (f x y) (powR (val x) (val y))) ∧ PowEnds32 f

/-- `powr`'s special values in binary32. -/
def PowrEnds32 (f : Binary32 → Binary32 → Binary32) : Prop :=
  PowrEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw32 f

/-- The inputs where `powr` is a real power: finite `x > 0` and `y`. -/
def PowrDom32 (x y : Binary32) : Prop := Fin32 x ∧ Fin32 y ∧ 0 < val x

/-- `powrf` within `2^p` ulp. -/
def PowrSpec32 (f : Binary32 → Binary32 → Binary32) (p : ℤ) : Prop :=
  (∀ x y, PowrDom32 x y → Close32 (f x y) (powR (val x) (val y)) p) ∧ PowrEnds32 f

/-- `powrf` correctly rounded. -/
def PowrSpec32CR (f : Binary32 → Binary32 → Binary32) : Prop :=
  (∀ x y, PowrDom32 x y → RN32 (f x y) (powR (val x) (val y))) ∧ PowrEnds32 f

/-- `pown`'s special values in binary32. -/
def PownEnds32 (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  PownEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw32 f

/-- `pownf` within `2^p` ulp, on finite `x ≠ 0` and every `n`. -/
def PownSpec32 (f : Binary32 → BitVec 64 → Binary32) (p : ℤ) : Prop :=
  (∀ x n, Fin32 x → val x ≠ 0 → Close32 (f x n) (val x ^ n.toInt) p) ∧ PownEnds32 f

/-- `pownf` correctly rounded. -/
def PownSpec32CR (f : Binary32 → BitVec 64 → Binary32) : Prop :=
  (∀ x n, Fin32 x → val x ≠ 0 → RN32 (f x n) (val x ^ n.toInt)) ∧ PownEnds32 f

/-- A binary32 `pow` with its `PowSpec32`. -/
structure CertifiedPowf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : PowSpec32 fn.run p

/-- A correctly rounded binary32 `pow`. -/
structure CertifiedPowfCR where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : PowSpec32CR fn.run

/-- A binary32 `powr` with its `PowrSpec32`. -/
structure CertifiedPowrf where
  fn : Mathri.IR.Fn2
  p : ℤ
  theorem_ : String
  sound : PowrSpec32 fn.run p

/-- A correctly rounded binary32 `powr`. -/
structure CertifiedPowrfCR where
  fn : Mathri.IR.Fn2
  theorem_ : String
  sound : PowrSpec32CR fn.run

/-- A binary32 `pown` with its `PownSpec32`. -/
structure CertifiedPownf where
  fn : Mathri.IR.Fn2N
  p : ℤ
  theorem_ : String
  sound : PownSpec32 fn.run p

/-- A correctly rounded binary32 `pown`. -/
structure CertifiedPownfCR where
  fn : Mathri.IR.Fn2N
  theorem_ : String
  sound : PownSpec32CR fn.run

/-- The interval version of `powf`: on its domain a strict enclosure of `x^y`
(`Mathri.F32.EnclX`; `[largest finite, +∞]` above it, `[+0, 2^-149]` below the least subnormal,
negated and swapped for a negative `x^y`); elsewhere both ends are the special value of Annex F. -/
def PowSpec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, PowDom32 x y → EnclX (f x y).1 (f x y).2 (powR (val x) (val y))) ∧
    PowEnds32 (fun x y => (f x y).1) ∧ PowEnds32 (fun x y => (f x y).2)

/-- The interval version of `powrf`, as `PowSpec32In`. -/
def PowrSpec32In (f : Binary32 → Binary32 → Binary32 × Binary32) : Prop :=
  (∀ x y, PowrDom32 x y → EnclX (f x y).1 (f x y).2 (powR (val x) (val y))) ∧
    PowrEnds32 (fun x y => (f x y).1) ∧ PowrEnds32 (fun x y => (f x y).2)

/-- An interval binary32 `pow`. -/
structure CertifiedPowfIn where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : PowSpec32In fn.run

/-- An interval binary32 `powr`. -/
structure CertifiedPowrfIn where
  fn : Mathri.IR.Fn2I
  theorem_ : String
  sound : PowrSpec32In fn.run

/-- The interval version of `pownf`, as `PowSpec32In`, on finite `x ≠ 0` and every `n`. -/
def PownSpec32In (f : Binary32 → BitVec 64 → Binary32 × Binary32) : Prop :=
  (∀ x n, Fin32 x → val x ≠ 0 → EnclX (f x n).1 (f x n).2 (val x ^ n.toInt)) ∧
    PownEnds32 (fun x n => (f x n).1) ∧ PownEnds32 (fun x n => (f x n).2)

/-- An interval binary32 `pown`. -/
structure CertifiedPownfIn where
  fn : Mathri.IR.Fn2NI
  theorem_ : String
  sound : PownSpec32In fn.run

/-! ## binary64 -/

/-- The binary64 overflow threshold: from it up, `RN` gives `+∞`. -/
irreducible_def ovf64 : ℝ := 2 ^ 1024 - 2 ^ 970

/-- The largest finite binary64 value. -/
irreducible_def max64 : ℝ := 2 ^ 1024 - 2 ^ 971

/-- `±∞` in binary64, with the sign of `r`. -/
noncomputable def infOf64 (r : ℝ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if r < 0 then 0xfff0000000000000 else 0x7ff0000000000000)

/-- Correct rounding of a real result: `RN(r)` below the overflow threshold, `±∞` from it up. -/
def RN64 (z : Binary64) (r : ℝ) : Prop :=
  (|r| < ovf64 → F64.Fin64 z ∧ F64.val z = Formats.BinaryInterchange.Model.roundAt F64.fmt r) ∧
  (ovf64 ≤ |r| → z = infOf64 r)

/-- Within `2^p` ulp of a real result, or `±∞` where a value within `2^p` ulp of it lies beyond
the largest finite value. -/
def Close64 (z : Binary64) (r : ℝ) (p : ℤ) : Prop :=
  (F64.Fin64 z ∧ |F64.val z - r| ≤ 2 ^ p * F64.ulp r) ∨
    (z = infOf64 r ∧ max64 < |r| + 2 ^ p * F64.ulp r)

def PowEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  PowEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw64 f

def PowDom64 (x y : Binary64) : Prop :=
  F64.Fin64 x ∧ F64.Fin64 y ∧ F64.val x ≠ 0 ∧ (0 < F64.val x ∨ IsInt (F64.val y))

def PowSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y, PowDom64 x y → Close64 (f x y) (powR (F64.val x) (F64.val y)) p) ∧ PowEnds64 f

/-- The exponents on which no run of the correctly rounded binary64 `pow`, `powr` and `pown`
fails: the integers from `-180` to `13113`. Searches of the hardest cases cover `x^n` there
(`Mathri.TMD.pow_tmd`), and `-3 ≤ n ≤ 4` by an argument on the grid (`Mathri.Pow.zpow_far54`);
no search covers any other exponent. -/
def PowNFy (r : ℝ) : Prop := ∃ n : ℤ, r = n ∧ -180 ≤ n ∧ n ≤ 13113

/-- No run of a binary64 `pow` or `powr` with `y` an integer from `-180` to `13113` fails. -/
def PowNF64 (fails : Binary64 → Binary64 → Bool) : Prop :=
  ∀ x y, PowNFy (F64.val y) → fails x y = false

/-- A binary64 `pow` that may fail outside `PowNF64`: within `2^p` ulp where a run does not fail. -/
def PowSpec64F (f : Binary64 → Binary64 → Binary64) (fails : Binary64 → Binary64 → Bool)
    (p : ℤ) : Prop :=
  (∀ x y, PowDom64 x y → fails x y = false → Close64 (f x y) (powR (F64.val x) (F64.val y)) p) ∧
    PowEnds64 f ∧ PowNF64 fails

/-- A correctly rounded binary64 `pow` that may fail outside `PowNF64`: correctly rounded where a
run does not fail. -/
def PowSpec64CR (f : Binary64 → Binary64 → Binary64) (fails : Binary64 → Binary64 → Bool) :
    Prop :=
  (∀ x y, PowDom64 x y → fails x y = false → RN64 (f x y) (powR (F64.val x) (F64.val y))) ∧
    PowEnds64 f ∧ PowNF64 fails

def PowrEnds64 (f : Binary64 → Binary64 → Binary64) : Prop :=
  PowrEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw64 f

def PowrDom64 (x y : Binary64) : Prop := F64.Fin64 x ∧ F64.Fin64 y ∧ 0 < F64.val x

def PowrSpec64 (f : Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  (∀ x y, PowrDom64 x y → Close64 (f x y) (powR (F64.val x) (F64.val y)) p) ∧ PowrEnds64 f

/-- A binary64 `powr` that may fail outside `PowNF64`, as `PowSpec64F`. -/
def PowrSpec64F (f : Binary64 → Binary64 → Binary64) (fails : Binary64 → Binary64 → Bool)
    (p : ℤ) : Prop :=
  (∀ x y, PowrDom64 x y → fails x y = false → Close64 (f x y) (powR (F64.val x) (F64.val y)) p) ∧
    PowrEnds64 f ∧ PowNF64 fails

/-- A correctly rounded binary64 `powr` that may fail outside `PowNF64`, as `PowSpec64CR`. -/
def PowrSpec64CR (f : Binary64 → Binary64 → Binary64) (fails : Binary64 → Binary64 → Bool) :
    Prop :=
  (∀ x y, PowrDom64 x y → fails x y = false → RN64 (f x y) (powR (F64.val x) (F64.val y))) ∧
    PowrEnds64 f ∧ PowNF64 fails

def PownEnds64 (f : Binary64 → BitVec 64 → Binary64) : Prop :=
  PownEnds ExecFloat.Binary.isNaN ExecFloat.Binary.isFinite F64.val ExecFloat.Binary.toNatBits
    ExecFloat.Binary.ofNatBits pw64 f

def PownSpec64 (f : Binary64 → BitVec 64 → Binary64) (p : ℤ) : Prop :=
  (∀ x n, F64.Fin64 x → F64.val x ≠ 0 → Close64 (f x n) (F64.val x ^ n.toInt) p) ∧ PownEnds64 f

/-- No run of a binary64 `pown` with `-180 ≤ n ≤ 13113` fails (`PowNFy`). -/
def PownNF64 (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  ∀ x n, -180 ≤ n.toInt → n.toInt ≤ 13113 → fails x n = false

/-- A binary64 `pown` that may fail outside `PownNF64`: within `2^p` ulp where a run does not
fail. -/
def PownSpec64F (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool)
    (p : ℤ) : Prop :=
  (∀ x n, F64.Fin64 x → F64.val x ≠ 0 → fails x n = false → Close64 (f x n) (F64.val x ^ n.toInt) p) ∧
    PownEnds64 f ∧ PownNF64 fails

/-- A correctly rounded binary64 `pown` that may fail outside `PownNF64`: correctly rounded where
a run does not fail. -/
def PownSpec64CR (f : Binary64 → BitVec 64 → Binary64) (fails : Binary64 → BitVec 64 → Bool) :
    Prop :=
  (∀ x n, F64.Fin64 x → F64.val x ≠ 0 → fails x n = false → RN64 (f x n) (F64.val x ^ n.toInt)) ∧
    PownEnds64 f ∧ PownNF64 fails

/-- A binary64 `pow` with its `PowSpec64`, that never fails. -/
structure CertifiedPow where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : PowSpec64 fn.run p
  noFail : ∀ x y, fn.fails x y = false

/-- A correctly rounded binary64 `pow`. It can fail (`Mathri.IR.Exp.fail`) where no search backs a
TMD axiom: `sound` says that a run that does not fail is correctly rounded (with no axiom), and
that no run with `y` an integer from `-180` to `13113` fails (on `Mathri.TMD.pow_tmd`). -/
structure CertifiedPowCR where
  fn : Mathri.IR.Fn2D
  theorem_ : String
  sound : PowSpec64CR fn.run fn.fails

/-- A binary64 `powr` with its `PowrSpec64`, that never fails. -/
structure CertifiedPowr where
  fn : Mathri.IR.Fn2D
  p : ℤ
  theorem_ : String
  sound : PowrSpec64 fn.run p
  noFail : ∀ x y, fn.fails x y = false

/-- A binary64 `pown` with its `PownSpec64`, that never fails. -/
structure CertifiedPown where
  fn : Mathri.IR.Fn2ND
  p : ℤ
  theorem_ : String
  sound : PownSpec64 fn.run p
  noFail : ∀ x n, fn.fails x n = false

/-- A correctly rounded binary64 `pown`. It can fail (`Mathri.IR.Exp.fail`) where no search backs
a TMD axiom: `sound` says that a run that does not fail is correctly rounded (with no axiom), and
that no run with `-180 ≤ n ≤ 13113` fails (on `pow`'s). -/
structure CertifiedPownCR where
  fn : Mathri.IR.Fn2ND
  theorem_ : String
  sound : PownSpec64CR fn.run fn.fails

/-- A correctly rounded binary64 `powr`, as `CertifiedPowCR`. -/
structure CertifiedPowrCR where
  fn : Mathri.IR.Fn2D
  theorem_ : String
  sound : PowrSpec64CR fn.run fn.fails

/-! ## binary64, interval versions -/

/-- The interval version of `pow`: where a run does not fail, on its domain a strict enclosure of
`x^y` (`Mathri.F64.EnclX`; `[largest finite, +∞]` above it, `[+0, 2^-1074]` below the least
subnormal, negated and swapped for a negative `x^y`); elsewhere both ends are the special value of
Annex F. No run with `y` an integer from `-180` to `13113` fails. -/
def PowSpec64In (f : Binary64 → Binary64 → Binary64 × Binary64)
    (fails : Binary64 → Binary64 → Bool) :
    Prop :=
  (∀ x y, PowDom64 x y → fails x y = false →
      F64.EnclX (f x y).1 (f x y).2 (powR (F64.val x) (F64.val y))) ∧
    PowEnds64 (fun x y => (f x y).1) ∧ PowEnds64 (fun x y => (f x y).2) ∧ PowNF64 fails

/-- The interval version of `powr`, as `PowSpec64In`. -/
def PowrSpec64In (f : Binary64 → Binary64 → Binary64 × Binary64)
    (fails : Binary64 → Binary64 → Bool) :
    Prop :=
  (∀ x y, PowrDom64 x y → fails x y = false →
      F64.EnclX (f x y).1 (f x y).2 (powR (F64.val x) (F64.val y))) ∧
    PowrEnds64 (fun x y => (f x y).1) ∧ PowrEnds64 (fun x y => (f x y).2) ∧ PowNF64 fails

/-- The interval version of `pown`, as `PowSpec64In`, on finite `x ≠ 0` where a run does not fail;
no run with `-180 ≤ n ≤ 13113` fails. -/
def PownSpec64In (f : Binary64 → BitVec 64 → Binary64 × Binary64)
    (fails : Binary64 → BitVec 64 → Bool) : Prop :=
  (∀ x n, F64.Fin64 x → F64.val x ≠ 0 → fails x n = false →
      F64.EnclX (f x n).1 (f x n).2 (F64.val x ^ n.toInt)) ∧
    PownEnds64 (fun x n => (f x n).1) ∧ PownEnds64 (fun x n => (f x n).2) ∧ PownNF64 fails

/-- An interval binary64 `pow`. It can fail (`Mathri.IR.Exp.fail`) where no search backs a TMD
axiom: `sound` says that a run that does not fail encloses `x^y` (with no axiom), and that no run
with `y` an integer from `-180` to `13113` fails (on `Mathri.TMD.pow_in_tmd`). -/
structure CertifiedPowIn where
  fn : Mathri.IR.Fn2DI
  theorem_ : String
  sound : PowSpec64In fn.run fn.fails

/-- An interval binary64 `powr`, as `CertifiedPowIn`. -/
structure CertifiedPowrIn where
  fn : Mathri.IR.Fn2DI
  theorem_ : String
  sound : PowrSpec64In fn.run fn.fails

/-- An interval binary64 `pown`, as `CertifiedPowIn`: no run with `-180 ≤ n ≤ 13113` fails. -/
structure CertifiedPownIn where
  fn : Mathri.IR.Fn2NDI
  theorem_ : String
  sound : PownSpec64In fn.run fn.fails

end Mathri.Pow
