/-
The final rounding of the accurate path of the correctly rounded binary64 `sin`.

The accurate path ends with a magnitude `N` in fixed point (`N / 2^224`) and a sign. Its value is
within `2^-126·|sin x|` of `sin x` (`c64Acc_spec`), inside the interval `sin x ± 2^-120·|sin x|`
that the axiom `Mathri.TMD.sin_tmd` says rounds one way: so rounding it to nearest gives
`RN(sin x)`, and the rounding of `N / 2^224` is `Model.roundMantissaToLeadingBitEven N 52`, scaled.
-/
import Mathri.Sin.C64Acc
import Mathri.Sin.D1Core
import Mathri.Sin.D1PHR
import Mathri.TMD.Sin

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
