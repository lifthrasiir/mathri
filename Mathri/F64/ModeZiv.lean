/-
Ziv's rounding test in any rounding mode, for the binary64 `_cr` fast paths that run in the caller's
mode (`Mathri.AltDir64`):

* `roundAtM_squeeze`: rounding in a mode `m` is monotone, so when the two roundings of `a ≤ v ≤ b`
  agree, they are the rounding of `v`.
* `roundAtM_mul_two_zpow`: rounding in any mode commutes with `2^k` in the normal range (the FLT
  exponent is `mag - 53` on both sides), as `roundAt_mul_two_zpow` for round-to-nearest.
-/
module

import Mathri.F64.Bits
public import Mathri.F64.EFT
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

/-- **Ziv's test in any mode**: `a ≤ v ≤ b` whose roundings agree round like `v`. -/
theorem roundAtM_squeeze (m : Mode) {a b v : ℝ} (hav : a ≤ v) (hvb : v ≤ b)
    (h : Model.roundAt fmt a m = Model.roundAt fmt b m) :
    Model.roundAt fmt v m = Model.roundAt fmt a m :=
  le_antisymm (h ▸ Model.roundAt_mono fmt hvb m) (Model.roundAt_mono fmt hav m)

set_option maxRecDepth 8000 in
private theorem mag_ge' {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    -1021 ≤ magnitude binaryRadix v := by
  have hm := abs_lt_bpow_magnitude binaryRadix v
  rw [bpow_two] at hm
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt hm)
  omega

private theorem cexp_normal' {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    cexp binaryRadix (Model.fexpOf fmt) v = magnitude binaryRadix v - 53 := by
  have := mag_ge' h
  unfold cexp Model.fexpOf fltExp
  rw [fmt_minSub, fmt_frac]
  push_cast
  exact max_eq_left (by omega)

private theorem cexp_mul_two_zpow' {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) :
    cexp binaryRadix (Model.fexpOf fmt) (v * 2 ^ k) =
      cexp binaryRadix (Model.fexpOf fmt) v + k := by
  have hv : v ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith [two_zpow_pos (-1022)]
  rw [cexp_normal' h1, cexp_normal' h2, ← bpow_two, magnitude_mul_bpow _ _ _ hv]
  ring

/-- **Rounding in any mode commutes with `2^k`** in the normal range. -/
theorem roundAtM_mul_two_zpow (m : Mode) {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) :
    Model.roundAt fmt (v * 2 ^ k) m = Model.roundAt fmt v m * 2 ^ k := by
  have hc := cexp_mul_two_zpow' k h1 h2
  rw [Model.roundAt_eq_round, Model.roundAt_eq_round]
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [hc]
  set c := cexp binaryRadix (Model.fexpOf fmt) v
  simp only [bpow_two]
  have e : v * 2 ^ k * (2 : ℝ) ^ (-(c + k)) = v * 2 ^ (-c) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [e, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end Mathri.F64
