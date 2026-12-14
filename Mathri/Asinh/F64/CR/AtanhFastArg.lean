/-
The arguments `(c, X)` of Ziv's test in the binary64 `atanh_cr`'s fast path (`atCRArg_spec`):
`X = q`, `c = RN(ql/q)` from `atanh_p0`'s double-double `q + ql ≈ t = (1 + a)/(1 - a)`
(`Mathri.Asinh.atanhT_spec`); `log X + c` is within `2^-68·log t` of `log t = 2·artanh a`, and
`|c| ≤ 2^-20·log t`, for `2^-26 ≤ a ≤ 1 - 2^-53` (`atCR_mid_real`, as `Mathri.Asinh.as_mid_real`
for any `t ≥ 1` with `log t ≥ 2^-26`).
-/
module

import Mathri.Asinh.F64.CR.FastReal
public import Mathri.Asinh.F64.AtanhRedSpec
import Mathri.Asinh.F64.AtanhCore

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The fast path on real numbers**: `log th + c` against `log T`. -/
private theorem atCR_mid_real {T th tl c E : ℝ} (hT : 1 ≤ T) (hL : 1 / 2 ^ 26 ≤ Real.log T) (h1 : 1 ≤ th)
    (htl : |tl| ≤ th / 2 ^ 48) (ht : |th + tl - T| ≤ T / 2 ^ 98)
    (hc : |c - tl / th| ≤ 1 / 2 ^ 53 * |tl / th| + E) (hE : E ≤ 1 / 2 ^ 1000) :
    |Real.log th + c - Real.log T| ≤ Real.log T / 2 ^ 68 ∧ |c| ≤ Real.log T / 2 ^ 20 := by
  have hth : 0 < th := by linarith only [h1]
  have hT0 : 0 < T := by linarith only [hT]
  set ε := tl / th with hεd
  have hε : |ε| ≤ 1 / 2 ^ 48 := by
    rw [hεd, abs_div, abs_of_pos hth, div_le_iff₀ hth]; linarith only [htl]
  have hε2 : ε ^ 2 ≤ 1 / 2 ^ 96 := by
    have := sq_abs ε ▸ pow_le_pow_left₀ (abs_nonneg ε) hε 2
    norm_num at this ⊢; exact this
  have e1 : th + tl = th * (1 + ε) := by rw [hεd]; field_simp
  have h1ε : 0 < 1 + ε := by linarith only [(abs_le.1 hε).1]
  have hX : 0 < th + tl := by rw [e1]; positivity
  have k1 := log_one_add_near (hε.trans (by norm_num))
  have hlogX : Real.log (th + tl) = Real.log th + Real.log (1 + ε) := by
    rw [e1, Real.log_mul hth.ne' h1ε.ne']
  have k2 : |Real.log (th + tl) - Real.log T| ≤ 2 / 2 ^ 98 := by
    set ρ := (th + tl) / T - 1 with hρd
    have hρ : |ρ| ≤ 1 / 2 ^ 98 := by
      rw [hρd, show (th + tl) / T - 1 = (th + tl - T) / T by field_simp, abs_div, abs_of_pos hT0,
        div_le_iff₀ hT0]
      linarith only [ht]
    have e2 : Real.log (th + tl) - Real.log T = Real.log (1 + ρ) := by
      rw [← Real.log_div hX.ne' hT0.ne', hρd]; ring_nf
    rw [e2]
    have k := log_one_add_near (hρ.trans (by norm_num))
    have h3 := abs_sub_abs_le_abs_sub (Real.log (1 + ρ)) ρ
    have h4 : ρ ^ 2 ≤ 1 / 2 ^ 196 := by
      have := pow_le_pow_left₀ (abs_nonneg ρ) hρ 2
      rw [sq_abs] at this; norm_num at this ⊢; linarith only [this]
    have h5 : (1 : ℝ) / 2 ^ 98 + 1001 / 1000 * (1 / 2 ^ 196) ≤ 2 / 2 ^ 98 := by norm_num
    linarith only [k, h3, hρ, h4, h5]
  have k3 : |c - ε| ≤ 1 / 2 ^ 100 := by
    have : 1 / 2 ^ 53 * |ε| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 48) := mul_le_mul_of_nonneg_left hε (by norm_num)
    have k : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [hc, this, hE, k]
  constructor
  · have e : Real.log th + c - Real.log T =
        (Real.log (th + tl) - Real.log T) - (Real.log (1 + ε) - ε) + (c - ε) := by rw [hlogX]; ring
    rw [e]
    have := abs_add_le ((Real.log (th + tl) - Real.log T) - (Real.log (1 + ε) - ε)) (c - ε)
    have := abs_sub (Real.log (th + tl) - Real.log T) (Real.log (1 + ε) - ε)
    have k : (2 : ℝ) / 2 ^ 98 + 1001 / 1000 * (1 / 2 ^ 96) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 26 / 2 ^ 68 := by
      norm_num
    have k' : 1 / 2 ^ 26 / 2 ^ 68 ≤ Real.log T / 2 ^ 68 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [‹|_ + (c - ε)| ≤ _›, this, k1, k2, k3, hε2, k, k']
  · have h := abs_sub_abs_le_abs_sub c ε
    have k : (1 : ℝ) / 2 ^ 48 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 26 / 2 ^ 20 := by norm_num
    have k' : 1 / 2 ^ 26 / 2 ^ 20 ≤ Real.log T / 2 ^ 20 :=
      div_le_div_of_nonneg_right hL (by norm_num)
    linarith only [h, k3, hε, k, k']

/-- The arguments `(c, X)` of Ziv's test on `log X + c ≈ log((1 + a)/(1 - a))`. -/
def atCRArg (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  ((atanhT nf a).2 / (atanhT nf a).1, (atanhT nf a).1)

set_option maxRecDepth 8000 in
/-- **The arguments of Ziv's test**, for a finite `2^-26 ≤ a ≤ 1 - 2^-53`. -/
theorem atCRArg_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atCRArg nf a).1 ∧ Fin64 (atCRArg nf a).2 ∧ 2 ^ (-1022 : ℤ) ≤ val (atCRArg nf a).2 ∧
      |Real.log (val (atCRArg nf a).2) + val (atCRArg nf a).1 -
          Real.log ((1 + val a) / (1 - val a))| ≤ Real.log ((1 + val a) / (1 - val a)) / 2 ^ 68 ∧
      |val (atCRArg nf a).1| ≤ Real.log ((1 + val a) / (1 - val a)) / 2 ^ 20 := by
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  obtain ⟨fth, ftl, h1, -, htl, ht⟩ := atanhT_spec nf fa ha0 ha1
  set th := (atanhT nf a).1
  set tl := (atanhT nf a).2
  have hth : 0 < val th := by linarith only [h1]
  have hε : |val tl / val th| ≤ 1 := by
    rw [abs_div, abs_of_pos hth, div_le_iff₀ hth]
    have : val th / 2 ^ 48 ≤ val th := div_le_self hth.le (by norm_num)
    linarith only [htl, this]
  have fc : Fin64 (tl / th) := div_fin ftl fth hth.ne' (atr_big (by linarith only [hε]))
  have ec := roundAt_err (val tl / val th)
  rw [← div_val fth fc, hu] at ec
  set A := val a
  have hA0 : 0 ≤ A := le_trans (by norm_num) ha0
  have hD : 0 < 1 - A := by linarith only [ha1]
  have hT1 : 1 ≤ (1 + A) / (1 - A) := by rw [one_le_div hD]; linarith only [hA0]
  have hTL : 1 / 2 ^ 26 ≤ Real.log ((1 + A) / (1 - A)) :=
    ha0.trans (log_atanhT_ge hA0 (by linarith only [ha1]))
  obtain ⟨r1, r2⟩ := atCR_mid_real hT1 hTL h1 htl ht ec hη
  refine ⟨fc, fth, ?_, r1, r2⟩
  have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  exact this.trans h1

end Mathri.Asinh
