/-
The first approximation of the binary64 `rsqrt_cr`: `r0 = (1/m)·√m` is within `13·2^-54` of
`1/√m`, relatively, in every mode (`r0_err`): three roundings, each within `2u = 2^-52` relatively
(all in the normal range, for `m ∈ [1, 4)`).
-/
module

public import Mathri.Rsqrt.F64.CR.Fn
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Three relative errors `e` on `w = 1/v`, `a = √v` and their product. -/
private theorem three {a w s r y e : ℝ} (ha : 0 < a) (hw : 0 < w)
    (he : 0 ≤ e) (he1 : e ≤ 1 / 2 ^ 52)
    (hs : |s - a| ≤ e * a) (hr : |r - w| ≤ e * w) (hy : |y - r * s| ≤ e * |r * s|) :
    |y - w * a| ≤ 13 / 2 ^ 54 * (w * a) := by
  have hT : 0 < w * a := mul_pos hw ha
  generalize hT' : w * a = T at hT
  have hsr : r * s - T = a * (r - w) + (s - a) * w + (s - a) * (r - w) := by rw [← hT']; ring
  have E1 : |a * (r - w)| ≤ e * T := by
    rw [abs_mul, abs_of_pos ha, ← hT']
    have := mul_le_mul_of_nonneg_left hr ha.le
    linarith only [this]
  have E2 : |(s - a) * w| ≤ e * T := by
    rw [abs_mul, abs_of_pos hw, ← hT']
    have := mul_le_mul_of_nonneg_right hs hw.le
    linarith only [this]
  have E3 : |(s - a) * (r - w)| ≤ e * e * T := by
    rw [abs_mul, ← hT']
    have := mul_le_mul hs hr (abs_nonneg _) (by positivity)
    linarith only [this]
  have D : |r * s - T| ≤ (2 * e + e * e) * T := by
    rw [hsr]
    have h1 := abs_add_le (a * (r - w) + (s - a) * w) ((s - a) * (r - w))
    have h2 := abs_add_le (a * (r - w)) ((s - a) * w)
    linarith only [h1, h2, E1, E2, E3]
  have hsrT : |r * s| ≤ T + |r * s - T| := by
    have := abs_add_le (r * s - T) T
    rw [sub_add_cancel, abs_of_pos hT] at this
    linarith only [this]
  have hyT : |y - T| ≤ |y - r * s| + |r * s - T| := by
    have := abs_add_le (y - r * s) (r * s - T)
    rwa [sub_add_sub_cancel] at this
  have h1 : e * |r * s| ≤ e * (T + (2 * e + e * e) * T) :=
    mul_le_mul_of_nonneg_left (hsrT.trans (by linarith only [D])) he
  have hee : e * e ≤ 1 / 2 ^ 104 := by
    have := mul_le_mul he1 he1 he (by norm_num); norm_num at this ⊢; linarith only [this]
  have heee : e * (e * e) ≤ 1 / 2 ^ 104 := by
    have := mul_le_mul_of_nonneg_left hee he
    have h2 : e * (1 / 2 ^ 104) ≤ 1 / 2 ^ 104 :=
      mul_le_of_le_one_left (by norm_num) (he1.trans (by norm_num))
    linarith only [this, h2]
  have hbound : e + (2 * e + e * e) + e * (2 * e + e * e) ≤ 13 / 2 ^ 54 := by
    have : e + (2 * e + e * e) + e * (2 * e + e * e) = 3 * e + 3 * (e * e) + e * (e * e) := by ring
    rw [this]; norm_num at he1 hee heee ⊢; linarith only [he1, hee, heee]
  have := mul_le_mul_of_nonneg_right hbound hT.le
  have h2 : e * (T + (2 * e + e * e) * T) + (2 * e + e * e) * T =
      (e + (2 * e + e * e) + e * (2 * e + e * e)) * T := by ring
  linarith only [hyT, hy, h1, D, this, h2]

/-- `2u` is `2^-52`. -/
private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

/-- **`r0` is within `13·2^-54` of `1/√m`**, relatively, in every mode. -/
theorem r0_err (m : Mode) {md : Binary64} (hf : Fin64 md) (h1 : 1 ≤ val md) (h2 : val md < 4) :
    Fin64 (rsR0 m md) ∧
      |val (rsR0 m md) - (Real.sqrt (val md))⁻¹| ≤ 13 / 2 ^ 54 * (Real.sqrt (val md))⁻¹ := by
  set v := val md with hv
  have hpos : 0 < v := lt_of_lt_of_le one_pos h1
  set a := Real.sqrt v
  have ha : 0 < a := Real.sqrt_pos.2 hpos
  have ha1 : 1 ≤ a := by rw [Real.le_sqrt (by norm_num) hpos.le]; linarith only [h1]
  have ha2 : a ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith only [h2]
  set w := 1 / v
  have hw : 0 < w := by positivity
  have hw1 : (1 : ℝ) / 4 ≤ w := one_div_le_one_div_of_le hpos h2.le
  have hw2 : w ≤ 1 := by rw [div_le_one hpos]; exact h1
  -- √m
  obtain ⟨fs, hs⟩ := sqrtM_spec m hf hpos.le
  set sq := ExecFloat.Binary.sqrt md m
  have es : |val sq - a| ≤ 1 / 2 ^ 52 * a := by
    have := roundAtM_relErr m (z := a) (by rw [abs_of_pos ha]; refine le_trans ?_ ha1; norm_num)
    rw [abs_of_pos ha, two_u] at this
    rw [hs]; exact this
  -- 1/m
  obtain ⟨fone, hone⟩ := wOne64_spec
  have hr0 : |val (d64 wOne64) / val md| ≤ 2 ^ (1023 : ℤ) := by
    rw [hone, ← hv, abs_of_pos hw]; refine hw2.trans ?_; norm_num
  obtain ⟨fr, hr⟩ := divM_spec m fone hf hpos.ne' hr0
  rw [hone] at hr
  set r := ExecFloat.Binary.div (d64 wOne64) md m
  have er : |val r - w| ≤ 1 / 2 ^ 52 * w := by
    have := roundAtM_relErr m (z := w) (by rw [abs_of_pos hw]; refine le_trans ?_ hw1; norm_num)
    rw [abs_of_pos hw, two_u] at this
    rw [hr]; exact this
  -- the product
  obtain ⟨s1, s2⟩ := abs_le.1 es
  obtain ⟨r1, r2⟩ := abs_le.1 er
  have hsv1 : 1 / 2 ≤ val sq := by linarith only [s1, ha1, ha2]
  have hsv2 : val sq ≤ 4 := by linarith only [s2, ha2]
  have hrv1 : 1 / 8 ≤ val r := by linarith only [r1, hw1, hw2]
  have hrv2 : val r ≤ 2 := by linarith only [r2, hw2]
  have hp1 : (1 : ℝ) / 8 * (1 / 2) ≤ val r * val sq :=
    mul_le_mul hrv1 hsv1 (by norm_num) (by linarith only [hrv1])
  have hp2 : val r * val sq ≤ 2 * 4 :=
    mul_le_mul hrv2 hsv2 (by linarith only [hsv1]) (by norm_num)
  have hp0 : 0 < val r * val sq := lt_of_lt_of_le (by norm_num) hp1
  obtain ⟨fy, hy⟩ := mulM_spec m fr fs (by
    rw [abs_of_pos hp0]; refine hp2.trans ?_; norm_num)
  have ey : |val (rsR0 m md) - val r * val sq| ≤ 1 / 2 ^ 52 * |val r * val sq| := by
    show |val (ExecFloat.Binary.mul r sq m) - _| ≤ _
    have := roundAtM_relErr m (z := val r * val sq)
      (by rw [abs_of_pos hp0]; refine le_trans ?_ hp1; norm_num)
    rw [two_u] at this
    rw [hy]; exact this
  have key := three ha hw (by norm_num) le_rfl es er ey
  have hT : a⁻¹ = w * a := by
    have haa : a * a = v := Real.mul_self_sqrt hpos.le
    rw [show w = 1 / (a * a) by rw [haa], one_div, mul_inv, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]
  refine ⟨fy, ?_⟩
  rw [hT]; exact key

end Mathri.Rsqrt.F64
