/-
The final rounding of the accurate path of the correctly rounded binary64 `sin`.

The accurate path ends with a magnitude `N` in fixed point (`N / 2^224`) and a sign. Its value is
within `2^-126·|sin x|` of `sin x` (`c64Acc_spec`), inside the interval `sin x ± 2^-120·|sin x|`
that the axiom `Mathri.TMD.sin_tmd` says rounds one way: so rounding it to nearest gives
`RN(sin x)`, and the rounding of `N / 2^224` is `Model.roundMantissaToLeadingBitEven N 52`, scaled.
-/
import Mathri.Sin.F64.CR.Acc
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHR
import Mathri.Sin.F64.CR.TMD

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- If `a ± B` round the same way in binary64, so does everything within `B` of `a`. -/
theorem round_eq_of_tmd64 {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt fmt v = Model.roundAt fmt a := by
  have h1 := Model.roundAt_mono fmt (show a - B ≤ v by linarith [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono fmt (show v ≤ a + B by linarith [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono fmt (show a - B ≤ a by linarith)
  have h4 := Model.roundAt_mono fmt (show a ≤ a + B by linarith)
  rw [h] at h1 h3
  linarith

/-- **The accurate path rounds right**: on a finite `x ≥ 2^-26`, `x = m·2^(e-1075)`, rounding the
accurate value to nearest gives `RN(sin x)`. -/
theorem c64Acc_round {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ val x) {e m : ℕ}
    (hm : m < 2 ^ 53) (hX : val x * 128 * 2 ^ (2046 - e) * 2 ^ 280 = m * 2 ^ 1258) :
    Model.roundAt fmt (c64Val (c64Acc e m)) = Model.roundAt fmt (Real.sin (val x)) := by
  have hx0 : 0 ≤ val x := le_trans (by positivity) hlo
  have hsl := d1_sin_lower (onGrid_val hx) (by rwa [abs_of_nonneg hx0]) (abs_val_lt_1024 hx)
  have hacc := c64Acc_spec hm hX hsl
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.sinB; positivity) (Mathri.TMD.sin_tmd x hx hlo) ?_
  refine hacc.trans ?_
  unfold Mathri.TMD.sinB
  have := abs_nonneg (Real.sin (val x))
  gcongr <;> norm_num

/-- The axiom for either sign of `x`: `sin` is odd and rounding to nearest is symmetric. -/
theorem sin_tmd_abs {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    Model.roundAt fmt (Real.sin (val x) - Mathri.TMD.sinB (val x)) =
      Model.roundAt fmt (Real.sin (val x) + Mathri.TMD.sinB (val x)) := by
  rcases le_or_gt 0 (val x) with h0 | h0
  · rw [abs_of_nonneg h0] at hlo; exact Mathri.TMD.sin_tmd x hx hlo
  · have hn := Mathri.TMD.sin_tmd (-x) (neg_fin hx) (by rw [val_neg hx]; rwa [abs_of_neg h0] at hlo)
    unfold Mathri.TMD.sinB at hn ⊢
    rw [val_neg hx, Real.sin_neg, abs_neg] at hn
    rw [show -Real.sin (val x) - |Real.sin (val x)| / 2 ^ 120 =
        -(Real.sin (val x) + |Real.sin (val x)| / 2 ^ 120) by ring,
      show -Real.sin (val x) + |Real.sin (val x)| / 2 ^ 120 =
        -(Real.sin (val x) - |Real.sin (val x)| / 2 ^ 120) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, neg_inj] at hn
    exact hn.symm

/-- **A value near `sin x` rounds right** (axiom `Mathri.TMD.sin_tmd`): on a finite `x` with
`|x| ≥ 2^-26`, every `v` within `2^-126·|sin x|` of `sin x` rounds to `RN(sin x)`. -/
theorem rn_of_near {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) {v : ℝ}
    (hv : |v - Real.sin (val x)| ≤ |Real.sin (val x)| / 2 ^ 126) :
    Model.roundAt fmt v = Model.roundAt fmt (Real.sin (val x)) := by
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.sinB; positivity) (sin_tmd_abs hx hlo) (hv.trans ?_)
  unfold Mathri.TMD.sinB
  have := abs_nonneg (Real.sin (val x))
  gcongr <;> norm_num

/-- **A value near `sin x` rounds faithfully**, with no axiom: every `v` within `2^-126·|sin x|`
of `sin x` rounds to within one ulp of `sin x`. -/
theorem faithful_of_near {s v : ℝ} (hv : |v - s| ≤ |s| / 2 ^ 126) :
    |Model.roundAt fmt v - s| ≤ ulp s := by
  refine faithful (hv.trans ?_)
  have h0 := abs_nonneg s
  have : |s| / 2 ^ 126 ≤ 2 ^ (-53 : ℤ) * |s| / 2 := by
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
    rw [div_le_iff₀ (by norm_num)]; nlinarith [show (0 : ℝ) < 2 ^ 126 by positivity]
  exact this.trans (div_le_div_of_nonneg_right (ulp_ge s) (by norm_num))

/-- Rounding a fixed-point magnitude: `RN(N/2^224) = `roundMantissaToLeadingBitEven N 52 · 2^(log₂N - 276)`. -/
theorem c64_round_fixed (N : ℕ) :
    Model.roundAt fmt ((N : ℝ) / 2 ^ 224) =
      (Model.roundMantissaToLeadingBitEven N 52 : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276) := by
  have h := Model.roundAt_dyadic_normal fmt (FloatLib.Numerics.Dyadic.mk false N (-224)) (by
    change (-1022 : ℤ) ≤ _; simp only; omega)
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at h
  rw [show (N : ℝ) / 2 ^ 224 = (N : ℝ) * (2 : ℝ) ^ (-224 : ℤ) by
    rw [zpow_neg, div_eq_mul_inv]; norm_num]
  rw [h]
  congr 1
  change (2 : ℝ) ^ ((N.log2 : ℤ) + -224 - 52) = _
  congr 1; ring

end Mathri.Sin
