/-
The binary64 `log_ndtr` for `x < 0`: `log Φ(-a) = log(erfcx(a/√2)/2) - a²/2`, two terms of one sign.
In units of `2^-52·|log Φ(-a)|`: 9.8 from `H` (`6.75/log 2`), 2 from `log` and 1/2 for each of the two
rounded operations.
-/
module

public import Mathri.Special.LogNdtr.F64.Half
public import Mathri.Log.Spec
public import Mathri.Special.LogNdtr.Spec
import Mathri.Special.LogNdtr.F64.Real
import Mathri.Special.LogNdtr.F32.P0.Const
import Mathri.Special.Erfcx.F64.Rel
import Mathri.F64.Word
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics

-- below 1075, so that `norm_num` leaves `η = 2^-1075` alone
set_option exponentiation.threshold 1074

theorem sq_half (a : ℝ) : (a / √2) ^ 2 = a ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

/-- `Φ(-a)` by `erfcx`. -/
theorem half_erfc (a : ℝ) :
    erfc (a / √2) / 2 = Real.exp (-(a ^ 2 / 2)) * (erfcx (a / √2) / 2) := by
  unfold erfcx
  rw [sq_half, ← mul_div_assoc, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

theorem logNdtrR_neg64 (a : ℝ) :
    logNdtrR (-a) = Real.log (erfcx (a / √2) / 2) - a ^ 2 / 2 := by
  rw [logNdtrR_neg, half_erfc, Real.log_mul (Real.exp_pos _).ne'
    (by have := erfcx_pos (a / √2); positivity), Real.log_exp]
  ring

/-- The first term. -/
theorem log_half_bounds {h : ℝ} (h1 : 1 / 2 ^ 517 ≤ h) (h2 : h ≤ 1 / 2) :
    693 / 1000 ≤ -Real.log h ∧ -Real.log h ≤ 517 := by
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) h1
  have g1 := Real.log_two_gt_d9
  have g2 := Real.log_two_lt_d9
  have k1 := Real.log_le_log h0 h2
  have k2 := Real.log_le_log (by positivity) h1
  rw [one_div, Real.log_inv] at k1
  rw [one_div, Real.log_inv, Real.log_pow] at k2
  norm_num at g1 g2 k2
  constructor <;> linarith only [g1, g2, k1, k2]

/-- **`x < 0`.** -/
theorem negM_spec {X L : Binary64 → Binary64} (hX : Erfcx.RelX X) (hL : Mathri.Log.LogSpec64 L 1)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a)
    (h1 : val a ≤ 6369051672525771 * 2 ^ 460) :
    Fin64 (negM X L a) ∧
      |val (negM X L a) - logNdtrR (-val a)| ≤ 2 ^ (5 : ℤ) * F64.ulp (logNdtrR (-val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  obtain ⟨Hf, He, Hl, Hh⟩ := halfM_spec hX fa h0 (h1.trans (by norm_num))
  rw [logNdtrR_neg64]
  set h := erfcx (val a / √2) / 2
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) Hl
  obtain ⟨l1, l2⟩ := log_half_bounds Hl Hh
  obtain ⟨Hp, Hlog⟩ := log_near hh0 (by norm_num) He
  unfold negM
  set H := halfM X a
  obtain ⟨Lf, Le⟩ := hL.1 H Hf Hp
  -- the logarithm
  have hη : η ≤ 1 / 2 ^ 200 := by
    have := Erfcx.hη1000
    exact this.trans (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hul := ulp_le (Real.log (val H))
  have hLe : |val (L H) - Real.log h| ≤ 59 / 5 / 2 ^ 52 * -Real.log h := by
    have k1 := abs_sub_le (val (L H)) (Real.log (val H)) (Real.log h)
    have k2 := abs_sub_abs_le_abs_sub (Real.log (val H)) (Real.log h)
    rw [abs_of_neg (by linarith only [l1] : Real.log h < 0)] at k2
    rw [zpow_one] at Le
    have hη' := hη
    norm_num at hul Hlog hη' ⊢
    linarith only [k1, k2, Le, hul, Hlog, hη', l1]
  -- the square
  obtain ⟨bf, bv⟩ := half_exact fa (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h0)
  have hz : val a * val (mul64M .nearest a (f64w wHalf)) = val a ^ 2 / 2 := by rw [bv]; ring
  have hz0 : 0 < val a ^ 2 / 2 := by positivity
  have hz1 : val a ^ 2 / 2 ≤ (6369051672525771 * 2 ^ 460) ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ ha0.le h1 2) (by norm_num)
  have hmax : (6369051672525771 * 2 ^ 460) ^ 2 / 2 * (1 + 1 / 2 ^ 53) + 1000 ≤
      (Formats.BinaryInterchange.Model.posMaxFinite F64.fmt).toReal := by
    rw [posMax_eq, show (2 : ℝ) ^ (971 : ℤ) = 2 ^ 971 by norm_cast]; norm_num
  have hmax0 : val a ^ 2 / 2 * (1 + 1 / 2 ^ 53) + 1000 ≤
      (Formats.BinaryInterchange.Model.posMaxFinite F64.fmt).toReal := by
    have := mul_le_mul_of_nonneg_right hz1 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 53)
    linarith only [this, hmax]
  set z := val a ^ 2 / 2
  have hz2 : 0 ≤ z * (1 / 2 ^ 53) := by positivity
  obtain ⟨sf, se⟩ := Erfcx.mulN fa bf (by
    rw [hz, abs_of_pos hz0]; linarith only [hmax0, hz2])
  rw [hz, abs_of_pos hz0, hu] at se
  set s := ExecFloat.Binary.mul a (mul64M .nearest a (f64w wHalf)) .nearest
  -- the difference
  obtain ⟨n1, n2⟩ := abs_le.1 hLe
  obtain ⟨n3, n4⟩ := abs_le.1 se
  have hLb : -600 ≤ val (L H) ∧ val (L H) ≤ 0 := by
    norm_num at n1 n2; constructor <;> linarith only [n1, n2, l1, l2]
  have hs0 : -1 ≤ val s := by
    have : z * (1 / 2 ^ 53) ≤ z := mul_le_of_le_one_right hz0.le (by norm_num)
    norm_num at n3 hη this ⊢; linarith only [n3, hη, this]
  have hdb : |val (L H) - val s| ≤ (Formats.BinaryInterchange.Model.posMaxFinite F64.fmt).toReal := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hLb.1, hLb.2, n4, hs0, hmax0, hz0, hz2, hη, this]
  have hsub : Fin64 (sub64M .nearest (L H) s) ∧
      |val (sub64M .nearest (L H) s) - (val (L H) - val s)| ≤ u * |val (L H) - val s| + η := by
    have h : Fin64 (sub64M .nearest (L H) s) ∧ val (sub64M .nearest (L H) s) =
        Formats.BinaryInterchange.Model.roundAt F64.fmt (val (L H) - val s) .nearest := by
      unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
      rw [ExecFloat.Binary.toModel_sub]
      exact Formats.BinaryInterchange.Model.sub_finite_roundAt fmt_ieee Lf sf hdb
    exact ⟨h.1, by rw [h.2]; exact roundAt_err _⟩
  obtain ⟨yf, ye⟩ := hsub
  refine ⟨yf, ?_⟩
  rw [hu] at ye
  set F := Real.log h - z with hF
  have hFa : |F| = -Real.log h + z := by
    rw [hF, abs_of_neg (by linarith only [l1, hz0])]; ring
  have hd2 : |val (L H) - val s| ≤ 2 * |F| := by
    rw [hFa, abs_le]; norm_num at n1 n2 n3 n4 hη ⊢
    constructor <;> linarith only [n1, n2, n3, n4, l1, hz0, hη]
  have hd3 : |val (L H) - val s| ≤ (1 + 1 / 2 ^ 40) * |F| := by
    rw [hFa, abs_le]; norm_num at n1 n2 n3 n4 hη ⊢
    constructor <;> linarith only [n1, n2, n3, n4, l1, hz0, hη]
  have k1 := abs_sub_le (val (sub64M .nearest (L H) s)) (val (L H) - val s) F
  have k2 : |val (L H) - val s - F| ≤ 59 / 5 / 2 ^ 52 * -Real.log h + (1 / 2 ^ 53 * z + η) := by
    have := abs_sub_le (val (L H) - val s) (Real.log h - val s) F
    rw [show val (L H) - val s - (Real.log h - val s) = val (L H) - Real.log h by ring,
      show Real.log h - val s - F = -(val s - z) by rw [hF]; ring, abs_neg] at this
    linarith only [this, hLe, se]
  have hU := ulp_ge F
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hU
  rw [show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  have hηF : η ≤ 1 / 2 ^ 190 * -Real.log h := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 * (693 / 1000) := by norm_num
    have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 190)
    linarith only [hη, this, ‹(1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 190 * (693 / 1000)›]
  rw [hFa] at hd3 hU
  generalize η = q at *
  norm_num at ye k2 hd3 hU hηF ⊢
  linarith only [ye, k1, k2, hd3, hU, hηF, l1, hz0]

end Mathri.Special.LogNdtr
