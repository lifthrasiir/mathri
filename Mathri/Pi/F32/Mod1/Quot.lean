/-
A binary32 quotient `y1/y2` against `Y1/Y2`, from `y1` within `e1` relative plus `η1` absolute
and `y2` within `e2` relative: within `(e1 + e2)·(1 + 2·e2)·2^24 + 3` ulp when
`η1 ≤ |Y2|·ulp(Y1/Y2)`, the last ulp for `η1` and two for the rounding of the division.
-/
module

public import Mathri.Pi.F32.Spec
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Value

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-- The quotient error before the rounding, with an absolute `η1` in the numerator:
`d·(1 - e2) ≤ (e1 + e2)·|Z| + η1/|Y2|`. -/
private theorem quot_err {x1 x2 Y1 Y2 e1 e2 η1 : ℝ} (h1 : |x1 - Y1| ≤ e1 * |Y1| + η1)
    (h2 : |x2 - Y2| ≤ e2 * |Y2|) (he2' : e2 ≤ 1 / 2) (hY2 : Y2 ≠ 0) :
    x2 ≠ 0 ∧ |x1 / x2 - Y1 / Y2| * (1 - e2) * |Y2| ≤ (e1 + e2) * |Y1 / Y2| * |Y2| + η1 := by
  have hA2 : 0 < |Y2| := abs_pos.2 hY2
  have hx2 : (1 - e2) * |Y2| ≤ |x2| := by
    have := abs_sub_abs_le_abs_sub Y2 x2
    rw [abs_sub_comm] at this
    linarith only [this, h2]
  have hx20 : x2 ≠ 0 := by
    intro h; rw [h, abs_zero] at hx2
    have : 0 < (1 - e2) * |Y2| := mul_pos (by linarith only [he2']) hA2
    linarith only [this, hx2]
  refine ⟨hx20, ?_⟩
  set Z := Y1 / Y2
  set d := |x1 / x2 - Z|
  have hY1 : Y1 = Z * Y2 := by simp only [Z]; field_simp
  have hd0 : 0 ≤ d := abs_nonneg _
  have hA : 0 ≤ |Z| := abs_nonneg _
  have key : d * |x2| ≤ (e1 + e2) * |Z| * |Y2| + η1 := by
    have e : d * |x2| = |(x1 - Y1) - Z * (x2 - Y2)| := by
      simp only [d]; rw [← abs_mul]; congr 1; rw [hY1]; field_simp; ring
    rw [e]
    have hm : |Z * (x2 - Y2)| ≤ |Z| * (e2 * |Y2|) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 hA
    have hY1' : |Y1| = |Z| * |Y2| := by rw [hY1, abs_mul]
    have := abs_sub (x1 - Y1) (Z * (x2 - Y2))
    rw [hY1'] at h1
    nlinarith only [this, hm, h1]
  have k2 : d * ((1 - e2) * |Y2|) ≤ d * |x2| := mul_le_mul_of_nonneg_left hx2 hd0
  nlinarith only [k2, key]

/-- **The quotient**: within `(e1 + e2)·(1 + 2·e2)·2^24 + 3` ulp, when `η1 ≤ |Y2|·ulp(Y1/Y2)`. -/
theorem quot_acc {y1 y2 : Binary32} (hf1 : Fin32 y1) (hf2 : Fin32 y2) {Y1 Y2 e1 e2 η1 : ℝ}
    (h1 : |val y1 - Y1| ≤ e1 * |Y1| + η1) (h2 : |val y2 - Y2| ≤ e2 * |Y2|)
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 2 ^ (-11 : ℤ)) (he2 : 0 ≤ e2) (he2' : e2 ≤ 2 ^ (-11 : ℤ))
    (hη1 : η1 ≤ 1) (hY1 : Y1 ≠ 0) (hY1' : |Y1| ≤ 1)
    (hY2 : (2 : ℝ) ^ (-38 : ℤ) ≤ |Y2|) (hηU : η1 ≤ |Y2| * ulp (Y1 / Y2)) {p : ℤ}
    (hp : (e1 + e2) * (1 + 2 * e2) * 2 ^ 24 + 3 ≤ 2 ^ p) : Acc32 (some p) (y1 / y2) (Y1 / Y2) := by
  rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 by norm_num] at he1' he2'
  rw [show (2 : ℝ) ^ (-38 : ℤ) = 1 / 2 ^ 38 by norm_num] at hY2
  have hA2 : 0 < |Y2| := lt_of_lt_of_le (by norm_num) hY2
  have hY20 : Y2 ≠ 0 := fun h => by rw [h, abs_zero] at hA2; exact lt_irrefl _ hA2
  obtain ⟨hx20, hd⟩ := quot_err h1 h2 (by linarith only [he2']) hY20
  set Z := Y1 / Y2
  set d := |val y1 / val y2 - Z|
  have hZ0 : Z ≠ 0 := div_ne_zero hY1 hY20
  have hAZ : |Z| ≤ 2 ^ 38 := by
    simp only [Z]; rw [abs_div, div_le_iff₀ hA2]
    have := mul_le_mul_of_nonneg_left hY2 (by positivity : (0 : ℝ) ≤ 2 ^ 38)
    norm_num at this ⊢; linarith only [this, hY1']
  have hd0 : 0 ≤ d := abs_nonneg _
  have hZa := abs_nonneg Z
  have hU1 := ulp_ge Z
  have hU2 := ulp_ge_min hZ0
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 2 * η by rw [η_eq]; norm_num] at hU2
  set U := ulp Z
  have hU0 : 0 ≤ U := le_trans (by positivity) hU2
  -- `d·(1 - e2) ≤ A`
  set A := (e1 + e2) * |Z| + U
  have hdA : d * (1 - e2) ≤ A := by
    have : d * (1 - e2) * |Y2| ≤ A * |Y2| := by
      simp only [A]; nlinarith only [hd, hηU]
    exact le_of_mul_le_mul_right this hA2
  have hd2 : d ≤ A * (1 + 2 * e2) := by
    have h3 : d ≤ 2 * A := by nlinarith only [hdA, hd0, he2']
    have h4 : e2 * d ≤ e2 * (2 * A) := mul_le_mul_of_nonneg_left h3 he2
    nlinarith only [hdA, h4]
  -- finiteness, from `d·(1 - e2)·|Y2| ≤ (e1 + e2)|Z||Y2| + η1`
  have hdf : d ≤ 2 ^ 41 := by
    have h5 : d * (1 - e2) * |Y2| ≤ (1 / 1024 * 2 ^ 38) * |Y2| + 1 := by
      have : (e1 + e2) * |Z| ≤ 1 / 1024 * 2 ^ 38 :=
        mul_le_mul (by linarith only [he1', he2']) hAZ hZa (by norm_num)
      nlinarith only [hd, this, hA2, hη1]
    have h6 : d * (1 - e2) ≤ 1 / 1024 * 2 ^ 38 + 2 ^ 38 := by
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc hA2
      nlinarith only [this, h5, hY2]
    nlinarith only [h6, hd0, he2']
  set z := val y1 / val y2
  have hz : |z| ≤ |Z| + d := by
    have := abs_sub_abs_le_abs_sub z Z; linarith only [this]
  have hf : Fin32 (y1 / y2) := div_fin32 hf1 hf2 hx20 (by
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 by norm_num]; linarith only [hz, hAZ, hdf])
  refine ⟨hf, ?_⟩
  have hr := round_err z
  rw [← div_val32 hf2 hf, u_eq] at hr
  -- the sum in ulps
  have k1 : (e1 + e2) * |Z| ≤ (e1 + e2) * 2 ^ 24 * U := by
    have := mul_le_mul_of_nonneg_left hU1 (by linarith only [he1, he2] : (0 : ℝ) ≤ e1 + e2)
    nlinarith only [this]
  have k2 : A * (1 + 2 * e2) ≤ (e1 + e2) * (1 + 2 * e2) * 2 ^ 24 * U + (1 + 2 * e2) * U := by
    have := mul_le_mul_of_nonneg_right k1 (by linarith only [he2] : (0 : ℝ) ≤ 1 + 2 * e2)
    simp only [A]; nlinarith only [this]
  have k3 : (e1 + e2) * (1 + 2 * e2) ≤ 1 / 1000 := by nlinarith only [he1, he1', he2, he2']
  have k4 : 1 / 16777216 * (|Z| + d) ≤ U + 1 / 16777216 * (A * (1 + 2 * e2)) := by
    nlinarith only [hU1, hd2]
  have k5 : 1 / 16777216 * (A * (1 + 2 * e2)) ≤ U / 100 := by
    have : (e1 + e2) * (1 + 2 * e2) * 2 ^ 24 * U ≤ 1 / 1000 * 2 ^ 24 * U :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k3 (by norm_num)) hU0
    nlinarith only [k2, this, hU0, he2', he2]
  have hpU := mul_le_mul_of_nonneg_right hp hU0
  have t := abs_sub_le (val (y1 / y2)) z Z
  have hz' := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 16777216)
  generalize η = Y at *
  nlinarith only [t, hr, hz', hd2, k2, k4, k5, hpU, hU2, hU0, he2', he2]

end Mathri.Pi.Mod1
