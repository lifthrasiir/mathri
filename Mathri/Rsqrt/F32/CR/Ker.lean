/-
The kernel of `rsqrtf_cr`: `y = √d · (1/d)` is within `2^-49` of `1/√x`, relatively, in every
mode (`ker_err`): three roundings, each within `2u = 2^-52` relatively (all in the normal range).
-/
module

public import Mathri.Rsqrt.F32.CR.Fn
public import Mathri.Rsqrt.Spec
import Mathri.F64.ModeSqrt
import Mathri.F64.ModeDiv
import Mathri.F64.Exact
import Mathri.Cbrt.F32.Dec

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Three relative errors `e` on `a = √v`, `w = 1/v` and their product. -/
private theorem three {a w s r y e : ℝ} (ha : 0 < a) (hw : 0 < w)
    (he : 0 ≤ e) (he1 : e ≤ 1 / 2 ^ 52)
    (hs : |s - a| ≤ e * a) (hr : |r - w| ≤ e * w) (hy : |y - s * r| ≤ e * |s * r|) :
    |y - a * w| ≤ 1 / 2 ^ 49 * (a * w) := by
  have hT : 0 < a * w := mul_pos ha hw
  generalize hT' : a * w = T at hT
  have hsr : s * r - T = a * (r - w) + (s - a) * w + (s - a) * (r - w) := by rw [← hT']; ring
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
  have D : |s * r - T| ≤ (2 * e + e * e) * T := by
    rw [hsr]
    have h1 := abs_add_le (a * (r - w) + (s - a) * w) ((s - a) * (r - w))
    have h2 := abs_add_le (a * (r - w)) ((s - a) * w)
    linarith only [h1, h2, E1, E2, E3]
  have hsrT : |s * r| ≤ T + |s * r - T| := by
    have := abs_add_le (s * r - T) T
    rw [sub_add_cancel, abs_of_pos hT] at this
    linarith only [this]
  have hyT : |y - T| ≤ |y - s * r| + |s * r - T| := by
    have := abs_add_le (y - s * r) (s * r - T)
    rwa [sub_add_sub_cancel] at this
  have h1 : e * |s * r| ≤ e * (T + (2 * e + e * e) * T) :=
    mul_le_mul_of_nonneg_left (hsrT.trans (by linarith only [D])) he
  have he1' : e ≤ 1 := he1.trans (by norm_num)
  have hee : e * e ≤ e := mul_le_of_le_one_right he he1'
  have heee : e * (e * e) ≤ e := mul_le_of_le_one_right he (hee.trans he1')
  have hbound : e + (2 * e + e * e) + e * (2 * e + e * e) ≤ 1 / 2 ^ 49 := by
    have : e + (2 * e + e * e) + e * (2 * e + e * e) = 3 * e + 3 * (e * e) + e * (e * e) := by ring
    rw [this]; linarith only [he1, hee, heee]
  have := mul_le_mul_of_nonneg_right hbound hT.le
  nlinarith only [hyT, hy, h1, D, this, hT, he]

/-- `2u` is `2^-52`. -/
private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num [u]

/-- **The kernel** is within `2^-49` of `1/√x`, relatively, in every mode. -/
theorem ker_err (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (hpos : 0 < Mathri.F32.val x) :
    Fin64 (rsY m (extM m x)) ∧
      |val (rsY m (extM m x)) - rsqrtR (Mathri.F32.val x)| ≤
        1 / 2 ^ 49 * rsqrtR (Mathri.F32.val x) := by
  obtain ⟨fd, hvd⟩ := extM_spec m hx
  set v := Mathri.F32.val x
  have hlo : (1 : ℝ) / 2 ^ 149 ≤ v := by
    have := Mathri.Cbrt.F32.abs_ge_149 hx hpos.ne'
    rw [abs_of_pos hpos] at this
    norm_num at this ⊢; exact this
  have hhi : v ≤ 2 ^ 128 := by
    have := Mathri.F32.abs_val_lt x hx
    rw [abs_of_pos hpos] at this
    norm_num at this ⊢; exact this.le
  set a := Real.sqrt v
  have ha : 0 < a := Real.sqrt_pos.2 hpos
  have haa : a * a = v := Real.mul_self_sqrt hpos.le
  have ha1 : (1 : ℝ) / 2 ^ 75 ≤ a := by
    rw [Real.le_sqrt (by positivity) hpos.le]; norm_num at hlo ⊢; linarith only [hlo]
  have ha2 : a ≤ 2 ^ 64 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num at hhi ⊢; linarith only [hhi]
  set w := 1 / v
  have hw : 0 < w := by positivity
  have hw1 : (1 : ℝ) / 2 ^ 128 ≤ w := by
    rw [show (1 : ℝ) / 2 ^ 128 = 1 / 2 ^ 128 from rfl]
    exact one_div_le_one_div_of_le hpos hhi
  have hw2 : w ≤ 2 ^ 149 := by
    have := one_div_le_one_div_of_le (by positivity) hlo
    rwa [one_div_one_div] at this
  -- √d
  obtain ⟨fs, hs⟩ := sqrtM_spec m fd (by rw [hvd]; exact hpos.le)
  rw [hvd] at hs
  set sq := ExecFloat.Binary.sqrt (extM m x) m
  have es : |val sq - a| ≤ 1 / 2 ^ 52 * a := by
    have := roundAtM_relErr m (z := a) (by rw [abs_of_pos ha]; refine le_trans ?_ ha1; norm_num)
    rw [abs_of_pos ha, two_u] at this
    rw [hs]; exact this
  -- 1/d
  obtain ⟨fone, hone⟩ := wOne64_spec
  have hr0 : |val (d64 wOne64) / val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hone, hvd, abs_of_pos hw]; refine hw2.trans ?_; norm_num
  obtain ⟨fr, hr⟩ := divM_spec m fone fd (by rw [hvd]; exact hpos.ne') hr0
  rw [hone, hvd] at hr
  set r := ExecFloat.Binary.div (d64 wOne64) (extM m x) m
  have er : |val r - w| ≤ 1 / 2 ^ 52 * w := by
    have := roundAtM_relErr m (z := w) (by rw [abs_of_pos hw]; refine le_trans ?_ hw1; norm_num)
    rw [abs_of_pos hw, two_u] at this
    rw [hr]; exact this
  -- the product
  obtain ⟨s1, s2⟩ := abs_le.1 es
  obtain ⟨r1, r2⟩ := abs_le.1 er
  have hsv1 : 1 / 2 ^ 76 ≤ val sq := by linarith only [s1, ha1]
  have hsv2 : val sq ≤ 2 ^ 65 := by linarith only [s2, ha2]
  have hrv1 : 1 / 2 ^ 129 ≤ val r := by linarith only [r1, hw1]
  have hrv2 : val r ≤ 2 ^ 150 := by linarith only [r2, hw2]
  have hp1 : (1 : ℝ) / 2 ^ 76 * (1 / 2 ^ 129) ≤ val sq * val r :=
    mul_le_mul hsv1 hrv1 (by positivity) (by linarith only [hsv1])
  have hp2 : val sq * val r ≤ 2 ^ 65 * 2 ^ 150 :=
    mul_le_mul hsv2 hrv2 (by linarith only [hrv1]) (by positivity)
  have hp0 : 0 < val sq * val r := lt_of_lt_of_le (by positivity) hp1
  obtain ⟨fy, hy⟩ := mulM_spec m fs fr (by
    rw [abs_of_pos hp0]; refine hp2.trans ?_; norm_num)
  have ey : |val (rsY m (extM m x)) - val sq * val r| ≤ 1 / 2 ^ 52 * |val sq * val r| := by
    show |val (ExecFloat.Binary.mul sq r m) - _| ≤ _
    have := roundAtM_relErr m (z := val sq * val r)
      (by rw [abs_of_pos hp0]; refine le_trans ?_ hp1; norm_num)
    rw [two_u] at this
    rw [hy]; exact this
  have key := three ha hw (by norm_num) le_rfl es er ey
  have hT : rsqrtR v = a * w := by
    unfold rsqrtR
    rw [show w = 1 / (a * a) by rw [haa], one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha.ne',
      one_mul]
  refine ⟨fy, ?_⟩
  rw [hT]; exact key

end Mathri.Rsqrt.F32
