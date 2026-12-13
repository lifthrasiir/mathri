/-
Rounding to binary32 commutes with `2^k` when the real and its product are both in the normal range
(the FLT exponent is then `mag - 24` on both): `roundAt_mul_two_zpow`.
-/
module

public import Mathri.F32.EFT

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

set_option maxRecDepth 8000 in
private theorem mag_ge {v : ℝ} (h : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|) : -125 ≤ magnitude binaryRadix v := by
  have hm := abs_lt_bpow_magnitude binaryRadix v
  rw [bpow_two] at hm
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt hm)
  omega

private theorem cexp_normal {v : ℝ} (h : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|) :
    cexp binaryRadix (Model.fexpOf fmt) v = magnitude binaryRadix v - 24 := by
  have := mag_ge h
  unfold cexp Model.fexpOf fltExp
  rw [fmt_minSub, fmt_frac]
  push_cast
  exact max_eq_left (by omega)

private theorem cexp_mul_two_zpow {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v * 2 ^ k|) :
    cexp binaryRadix (Model.fexpOf fmt) (v * 2 ^ k) = cexp binaryRadix (Model.fexpOf fmt) v + k := by
  have hv : v ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-126 : ℤ)]
  rw [cexp_normal h1, cexp_normal h2, ← bpow_two, magnitude_mul_bpow _ _ _ hv]
  ring

/-- **Rounding commutes with `2^k`** in the normal range. -/
theorem roundAt_mul_two_zpow {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ |v * 2 ^ k|) :
    Model.roundAt fmt (v * 2 ^ k) = Model.roundAt fmt v * 2 ^ k := by
  have hc := cexp_mul_two_zpow k h1 h2
  show Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) nearestEven (v * 2 ^ k) =
    Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) nearestEven v * 2 ^ k
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [hc]
  set c := cexp binaryRadix (Model.fexpOf fmt) v
  simp only [bpow_two]
  have e : v * 2 ^ k * (2 : ℝ) ^ (-(c + k)) = v * 2 ^ (-c) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [e, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

end Mathri.F32
