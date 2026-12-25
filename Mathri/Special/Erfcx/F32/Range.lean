/-
The range of the binary32 `erfcx` beyond the kernel:

* `erfcx_near0`: for `0 < |x| < 2^-26`, `erfcx x` lies in `(1 - 2^-25, 1)` for `x > 0` and in
  `(1, 1 + 2^-24)` for `x < 0`;
* `erfcx_over`: up to `-0x1.2c3cbep+3` (`-9838175/2^20`), `erfcx x ≥ 2^128`;
* `erfcx_under`: from the next binary32 on, `erfcx x` stays below the largest binary32 by more than
  the kernel's error.
-/
module

public import Mathri.F32.Directed
public import FloatLib.Numerics.SpecialFunctions.Erfcx
import Mathri.Real.Erf
import Mathri.Erfc.F32.Range
import FloatLib.Numerics.Enclosure.Elementary.LogAddExp
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Erfcx

open FloatLib.Numerics

/-- `erf a ≥ 11/10·a` for `0 < a ≤ 1/8`. -/
private theorem erf_ge {a : ℝ} (h0 : 0 < a) (ha : a ≤ 1 / 8) : 11 / 10 * a ≤ erf a := by
  have h := Mathri.Real.erf_div_series h0 1
  have e : Mathri.Real.pv (Mathri.Real.erfT 1) (a ^ 2) = 1 := by
    simp [Mathri.Real.erfT, List.range_succ]
  rw [e] at h
  norm_num at h
  set I := (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2)) / a with hI
  have h1 := (abs_le.1 h).1
  have ha2 : a ^ 2 ≤ 1 / 64 := by nlinarith only [h0, ha]
  have hpi0 : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hpi : √Real.pi ≤ 1.7725 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d4; norm_num at this ⊢; linarith only [this]
  have hk : 1.128 ≤ 2 / √Real.pi := by
    rw [le_div_iff₀ hpi0]; norm_num at hpi ⊢; linarith only [hpi]
  have hIa : 99 / 100 ≤ I := by linarith only [h1, ha2]
  have hm : 11 / 10 ≤ 2 / √Real.pi * I := by
    have := mul_le_mul hk hIa (by norm_num) (by positivity)
    norm_num at this ⊢; linarith only [this]
  have e2 : erf a = 2 / √Real.pi * I * a := by
    unfold erf; rw [hI]; field_simp
  rw [e2]
  exact mul_le_mul_of_nonneg_right hm h0.le

/-- `e^t ≤ 1 + 2t` for `0 ≤ t ≤ 1/2`. -/
private theorem exp_le_near {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 2) : Real.exp t ≤ 1 + 2 * t := by
  have h1 := Real.add_one_le_exp (-t)
  rw [Real.exp_neg] at h1
  have hp := Real.exp_pos t
  have h2 : (1 - t) * Real.exp t ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h1 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at this
    linarith only [this]
  nlinarith only [h2, h0, h, hp]

/-- **Near `0`.** -/
theorem erfcx_near0 {x : ℝ} (hx : |x| < 1 / 2 ^ 26) :
    (0 < x → 1 - 1 / 2 ^ 25 < erfcx x ∧ erfcx x < 1) ∧
      (x < 0 → 1 < erfcx x ∧ erfcx x < 1 + 1 / 2 ^ 24) := by
  have hpos : ∀ a : ℝ, 0 < a → a < 1 / 2 ^ 26 → 1 - 1 / 2 ^ 25 < erfcx a ∧ erfcx a < 1 := by
    intro a h0 ha
    have h1 := ((Mathri.Erfc.erfc_near0 (x := a) (by rwa [abs_of_pos h0])).1 h0).1
    have hE : 1 ≤ Real.exp (a ^ 2) := Real.one_le_exp (sq_nonneg a)
    have he0 := erfc_pos a
    constructor
    · have : erfc a ≤ erfcx a := by
        unfold erfcx; exact le_mul_of_one_le_left he0.le hE
      linarith only [this, h1]
    · have hg := erf_ge h0 (by linarith only [ha, show (1 : ℝ) / 2 ^ 26 ≤ 1 / 8 by norm_num])
      have hn := Real.add_one_le_exp (-a ^ 2)
      have hsq : a ^ 2 < 11 / 10 * a := by
        have : a < 1 := ha.trans (by norm_num)
        nlinarith only [h0, this]
      have hlt : erfc a < Real.exp (-a ^ 2) := by
        unfold erfc; linarith only [hg, hn, hsq]
      have := mul_lt_mul_of_pos_left hlt (Real.exp_pos (a ^ 2))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact this
  refine ⟨fun hp => hpos x hp (by rwa [abs_of_pos hp] at hx), fun hn => ?_⟩
  rw [abs_of_neg hn] at hx
  obtain ⟨b1, b2⟩ := hpos (-x) (neg_pos.2 hn) hx
  have e : erfcx x = 2 * Real.exp (x ^ 2) - erfcx (-x) := by
    have := erfcx_neg (-x); rw [neg_neg, neg_sq] at this; exact this
  have hE : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
  have hx2 : x ^ 2 ≤ 1 / 2 ^ 52 := by nlinarith only [hn, hx]
  have hE2 := exp_le_near (sq_nonneg x) (hx2.trans (by norm_num))
  rw [e]
  constructor
  · linarith only [hE, b2]
  · have : (1 : ℝ) / 2 ^ 25 + 4 * (1 / 2 ^ 52) < 1 / 2 ^ 24 := by norm_num
    linarith only [hE2, b1, hx2, this]

private theorem over_enc :
    (Enclosure.expNeg ((9838175 / 1048576) ^ 2) 220).hi * (2 ^ 127 + 1) ≤ 1 := by decide +kernel

private theorem under_enc :
    2 * (1 + 1 / 2 ^ 40) ≤
      (16777215 * 2 ^ 104) * (Enclosure.expNeg ((9838174 / 1048576) ^ 2) 220).lo := by
  decide +kernel

/-- **Overflow.** -/
theorem erfcx_over {x : ℝ} (hx : x ≤ -(9838175 / 1048576)) : 2 ^ 128 ≤ erfcx x := by
  have hc := ((Enclosure.converges_expNeg (sq_nonneg (9838175 / 1048576 : ℚ))).contains 220).2
  have hb := (Rat.cast_le (K := ℝ)).2 over_enc
  push_cast at hc hb
  set c : ℝ := 9838175 / 1048576 with hcd
  have hp := Real.exp_pos (c ^ 2)
  have h1 : Real.exp (-c ^ 2) * (2 ^ 127 + 1) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans hb
  have h2 : 2 ^ 127 + 1 ≤ Real.exp (c ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 hp.le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
    exact this
  have h3 : Real.exp (c ^ 2) ≤ Real.exp (x ^ 2) := by
    apply Real.exp_le_exp.2
    have : 0 < c := by rw [hcd]; norm_num
    nlinarith only [hx, this]
  have e : erfcx x = 2 * Real.exp (x ^ 2) - erfcx (-x) := by
    have := erfcx_neg (-x); rw [neg_neg, neg_sq] at this; exact this
  have hx0 : 0 ≤ -x := by
    have : 0 < c := by rw [hcd]; norm_num
    linarith only [hx, this]
  have h4 := erfcx_le_one hx0
  rw [e]
  linarith only [h2, h3, h4]

/-- **The last results in range.** -/
theorem erfcx_under {x : ℝ} (hx : -(9838174 / 1048576) ≤ x) :
    erfcx x + 1 / 2 ^ 40 * erfcx x ≤ F32.maxR := by
  have hmax : F32.maxR = 16777215 * 2 ^ 104 := by
    rw [F32.maxR, F32.posMax_eq]; norm_cast
  rw [hmax]
  rcases le_total 0 x with h0 | h0
  · have := erfcx_le_one h0
    have hp : (2 : ℝ) ≤ 16777215 * 2 ^ 104 := by norm_num
    linarith only [this, hp]
  · have hc := ((Enclosure.converges_expNeg (sq_nonneg (9838174 / 1048576 : ℚ))).contains 220).1
    have hb := (Rat.cast_le (K := ℝ)).2 under_enc
    push_cast at hc hb
    set c : ℝ := 9838174 / 1048576 with hcd
    have hp := Real.exp_pos (c ^ 2)
    have h1 : 2 * (1 + 1 / 2 ^ 40) ≤ 16777215 * 2 ^ 104 * Real.exp (-c ^ 2) :=
      hb.trans (mul_le_mul_of_nonneg_left hc (by positivity))
    have h2 : 2 * (1 + 1 / 2 ^ 40) * Real.exp (c ^ 2) ≤ 16777215 * 2 ^ 104 := by
      have := mul_le_mul_of_nonneg_right h1 hp.le
      rw [mul_assoc (16777215 * 2 ^ 104 : ℝ), ← Real.exp_add, neg_add_cancel, Real.exp_zero,
        mul_one] at this
      exact this
    have h3 : Real.exp (x ^ 2) ≤ Real.exp (c ^ 2) := by
      apply Real.exp_le_exp.2
      nlinarith only [hx, h0]
    have h4 := (erfcx_lt_two_mul_exp x).le
    have h5 : erfcx x ≤ 2 * Real.exp (c ^ 2) := by linarith only [h3, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 40)
    linarith only [h2, h6]

end Mathri.Special.Erfcx
