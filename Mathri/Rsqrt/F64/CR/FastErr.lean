/-
The fast path of `mathri_rsqrt_cr` in binary64 (`CR/Fast.lean`), on `2^-900 ≤ x ≤ 2^1000`: its
operations meet the hypotheses of `fast_norm` (`fast_err`), and when the word of `tl` passes the
test, `p + tl` is `1/√x` rounded to nearest (`fast_rn`; `rn_of_err` for any `p` and `tl` as near).
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.Spec
public import Mathri.Rsqrt.F64.CR.FastReal
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem wHalf_spec : Fin64 (d64 wHalf) ∧ val (d64 wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wNegOne_spec : Fin64 (d64 wNegOne) ∧ val (d64 wNegOne) = -1 := by
  have := of_decodes (w := wNegOne) (q := -1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- Half of a binary64 from `2^-1002` up. -/
theorem half_onGrid {t : ℝ} (ht : OnGrid t) (h : (2 : ℝ) ^ (-1002 : ℤ) ≤ |t|) :
    OnGrid (1 / 2 * t) := by
  obtain ⟨m, e, rfl, hm, he⟩ := ht
  have he' : -1073 ≤ e := by
    by_contra hc
    have he0 : e = -1074 := by omega
    rw [he0, abs_mul, abs_of_pos (two_zpow_pos _)] at h
    have hm' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    have := mul_lt_mul_of_pos_right hm' (two_zpow_pos (-1074))
    norm_num at h this
    linarith only [h, this]
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub_one₀ (by norm_num)]; ring

/-- `√X` for `2^-900 ≤ X ≤ 2^1000`. -/
private theorem root_range {X : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ X) (h2 : X ≤ 2 ^ (1000 : ℤ)) :
    (2 : ℝ) ^ (-450 : ℤ) ≤ Real.sqrt X ∧ Real.sqrt X ≤ 2 ^ (500 : ℤ) := by
  have h0 : 0 < X := (two_zpow_pos _).trans_le h1
  constructor
  · rw [Real.le_sqrt (two_zpow_pos _).le h0.le, sq, ← zpow_add₀ (by norm_num)]; exact h1
  · rw [Real.sqrt_le_left (two_zpow_pos _).le, sq, ← zpow_add₀ (by norm_num)]; exact h2

/-- **The root, the reciprocal and their product**, with their relative errors: the start of the kernel with FMA
and of the one without. -/
theorem fP_spec {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val x)
    (h2 : val x ≤ 2 ^ (1000 : ℤ)) : ∃ α β γ : ℝ, |α| ≤ U ∧ |β| ≤ U ∧ |γ| ≤ U ∧
      (Fin64 (fS x) ∧ Fin64 (fT x) ∧ Fin64 (fP x)) ∧
      val (fS x) = Real.sqrt (val x) * (1 + α) ∧ val (fT x) = 1 / val x * (1 + β) ∧
      val (fP x) * Real.sqrt (val x) = (1 + α) * (1 + β) * (1 + γ) ∧
      OnGrid (val (fS x) * val (fS x) - val x) ∧ OnGrid (val (fT x) * val x - 1) ∧
      3 / 4 * (1 / Real.sqrt (val x)) ≤ val (fS x) * val (fT x) ∧
      val (fS x) * val (fT x) ≤ 3 / 2 * (1 / Real.sqrt (val x)) ∧
      0 ≤ val (fP x) ∧ val (fP x) ≤ 2 * (1 / Real.sqrt (val x)) := by
  obtain ⟨a1, a2⟩ := root_range h1 h2
  have gX := onGrid_val fx
  set X := val x with hX
  have hX0 : 0 < X := (two_zpow_pos _).trans_le h1
  set a := Real.sqrt X with ha
  have ha0 : 0 < a := (two_zpow_pos _).trans_le a1
  have haX : a * a = X := Real.mul_self_sqrt hX0.le
  have hU1 : U ≤ 1 / 8 := by norm_num [U]
  -- `s`
  have fs : Fin64 (fS x) := sqrt_fin fx hX0.le
  have vs : val (fS x) = Model.roundAt fmt a := sqrt_val fx hX0.le
  obtain ⟨α, hα, bα⟩ := rn_rel (z := a) ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans a1)
  have gs := sqrt_resid gX ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1)
  rw [← ha, ← vs] at gs
  rw [← vs] at hα
  -- `t`
  have r1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / X := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / X ≤ 2 ^ (900 : ℤ) := by
    rw [show (900 : ℤ) = - -900 by norm_num, zpow_neg _ (-900), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) h1
  have hr0 : 0 < 1 / X := by positivity
  obtain ⟨f1, v1⟩ := wOne64_spec
  have ft : Fin64 (fT x) := div_fin f1 fx hX0.ne' (by
    rw [v1, ← hX, abs_of_pos hr0]
    exact r2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vt : val (fT x) = Model.roundAt fmt (1 / X) := by
    have := div_val (a := d64 wOne64) fx ft; rwa [v1] at this
  obtain ⟨β, hβ, bβ⟩ := rn_rel r1
  have gt := div_resid gX hX0 h2
  rw [← vt] at gt hβ
  have hα' := abs_le.1 (bα.trans hU1)
  have hβ' := abs_le.1 (bβ.trans hU1)
  -- `p`
  have hst : val (fS x) * val (fT x) = (1 + α) * (1 + β) / a := by
    rw [hα, hβ, ← haX]; field_simp
  have hk1 : 3 / 4 ≤ (1 + α) * (1 + β) := by nlinarith only [hα'.1, hβ'.1]
  have hk2 : (1 + α) * (1 + β) ≤ 3 / 2 := by nlinarith only [hα'.1, hβ'.1, hα'.2, hβ'.2]
  have y1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / a := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le ha0 a2
  have y2 : 1 / a ≤ 2 ^ (450 : ℤ) := by
    rw [show (450 : ℤ) = - -450 by norm_num, zpow_neg _ (-450), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) a1
  have hy0 : 0 < 1 / a := by positivity
  have hst' : val (fS x) * val (fT x) = (1 + α) * (1 + β) * (1 / a) := by rw [hst]; ring
  have p1 : 3 / 4 * (1 / a) ≤ val (fS x) * val (fT x) := by
    rw [hst']; exact mul_le_mul_of_nonneg_right hk1 hy0.le
  have p2 : val (fS x) * val (fT x) ≤ 3 / 2 * (1 / a) := by
    rw [hst']; exact mul_le_mul_of_nonneg_right hk2 hy0.le
  have big : ∀ {v : ℝ}, |v| ≤ 16 * (1 / a) → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    refine (mul_le_mul_of_nonneg_left y2 (by norm_num)).trans ?_; norm_num)
  have fp : Fin64 (fP x) := mul_fin fs ft (big (by
    rw [abs_of_nonneg (by linarith only [p1, hy0])]; linarith only [p2, hy0]))
  have vp : val (fP x) = Model.roundAt fmt (val (fS x) * val (fT x)) := mul_val fp
  obtain ⟨γ, hγ, bγ⟩ := rn_rel (z := val (fS x) * val (fT x)) (by
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 3 / 4 * 2 ^ (-500 : ℤ) := by norm_num
    exact this.trans ((mul_le_mul_of_nonneg_left y1 (by norm_num)).trans p1))
  rw [← vp] at hγ
  have hγ' := abs_le.1 (bγ.trans hU1)
  have hPa : val (fP x) * a = (1 + α) * (1 + β) * (1 + γ) := by rw [hγ, hst]; field_simp
  have hP0 : 0 ≤ val (fP x) := by
    rw [hγ]; exact mul_nonneg (by linarith only [p1, hy0]) (by linarith only [hγ'.1])
  have hP2 : val (fP x) ≤ 2 * (1 / a) := by
    rw [hγ]
    have := mul_le_mul p2 (show 1 + γ ≤ 9 / 8 by linarith only [hγ'.2]) (by linarith only [hγ'.1])
      (by positivity)
    linarith only [this, hy0]
  exact ⟨α, β, γ, bα, bβ, bγ, ⟨fs, ft, fp⟩, hα, hβ, hPa, gs, gt, p1, p2, hP0, hP2⟩

/-- `s·t - p` is on the grid. -/
private theorem pe_onGrid {x : Binary64} {a α β : ℝ} (fs : Fin64 (fS x)) (ft : Fin64 (fT x)) (ha0 : 0 < a)
    (hr0 : 0 < 1 / (a * a)) (hα : val (fS x) = a * (1 + α)) (hβ : val (fT x) = 1 / (a * a) * (1 + β))
    (bα : |α| ≤ U) (bβ : |β| ≤ U) (y1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / a)
    (vp : val (fP x) = Model.roundAt fmt (val (fS x) * val (fT x))) :
    OnGrid (val (fS x) * val (fT x) - val (fP x)) := by
  have hU1 : U ≤ 1 / 8 := by norm_num [U]
  have hα' := abs_le.1 (bα.trans hU1)
  have hβ' := abs_le.1 (bβ.trans hU1)
  obtain ⟨A, A1, A2⟩ := exists_binade ha0.ne'
  obtain ⟨B, B1, B2⟩ := exists_binade hr0.ne'
  rw [abs_of_pos ha0] at A1 A2
  rw [abs_of_pos hr0] at B1 B2
  have hs1 : (2 : ℝ) ^ (A - 1) ≤ |val (fS x)| := by
    rw [zpow_sub_one₀ (by norm_num), hα, abs_of_nonneg (mul_nonneg ha0.le (by linarith only [hα'.1]))]
    nlinarith only [A1, hα'.1, ha0]
  have ht1 : (2 : ℝ) ^ (B - 1) ≤ |val (fT x)| := by
    rw [zpow_sub_one₀ (by norm_num), hβ, abs_of_nonneg (mul_nonneg hr0.le (by linarith only [hβ'.1]))]
    nlinarith only [B1, hβ'.1, hr0]
  have hAB : -502 < A + B := by
    have h3 : (2 : ℝ) ^ (-500 : ℤ) < 2 ^ (A + 1 + (B + 1)) := by
      rw [zpow_add₀ (by norm_num) (A + 1)]
      refine lt_of_le_of_lt ?_ (mul_lt_mul A2 B2.le hr0 (two_zpow_pos _).le)
      rw [show a * (1 / (a * a)) = 1 / a by field_simp]; exact y1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  have := onGrid_neg (mul_err_onGrid (onGrid_val fs) (onGrid_val ft) hs1 ht1 (by omega))
  rwa [neg_sub, ← vp] at this

/-- **The correction `q`.** -/
private theorem fQ_err {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val x)
    (h2 : val x ≤ 2 ^ (1000 : ℤ)) {α β : ℝ} (bα : |α| ≤ U) (bβ : |β| ≤ U) (fs : Fin64 (fS x))
    (ft : Fin64 (fT x)) (hα : val (fS x) = Real.sqrt (val x) * (1 + α))
    (hβ : val (fT x) = 1 / val x * (1 + β)) (gs : OnGrid (val (fS x) * val (fS x) - val x))
    (gt : OnGrid (val (fT x) * val x - 1)) :
    Fin64 (fQ x) ∧ |val (fQ x)| ≤ 3 ∧
      |val (fQ x) - (α + β + α * β + (1 + β) * (α ^ 2 / 2))| ≤
        1 / 2 ^ 53 * |α + β + α * β + (1 + β) * (α ^ 2 / 2)| + 1 / 2 ^ 200 := by
  set X := val x with hX
  have hX0 : 0 < X := (two_zpow_pos _).trans_le h1
  set a := Real.sqrt X with ha
  have haX : a * a = X := Real.mul_self_sqrt hX0.le
  have hU1 : U ≤ 1 / 8 := by norm_num [U]
  have r1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / X := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / X ≤ 2 ^ (900 : ℤ) := by
    rw [show (900 : ℤ) = - -900 by norm_num, zpow_neg _ (-900), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) h1
  have hr0 : 0 < 1 / X := by positivity
  have hα' := abs_le.1 (bα.trans hU1)
  have hβ' := abs_le.1 (bβ.trans hU1)
  -- `sg`
  have vnx : val (-x) = -X := val_neg fx
  have esg : val (fS x) * val (fS x) + val (-x) = val (fS x) * val (fS x) - X := by rw [vnx]; ring
  have hsgX : val (fS x) * val (fS x) - X = X * (2 * α + α ^ 2) := by rw [hα, ← haX]; ring
  have fsg : Fin64 (fSg x) := fma_fin fs fs (neg_fin fx) (by
    rw [esg, hsgX, abs_mul, abs_of_pos hX0]
    have : |2 * α + α ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith only [hα'.1, hα'.2]
    refine (mul_le_of_le_one_right hX0.le this).trans (h2.trans ?_)
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have vsg : val (fSg x) = X * (2 * α + α ^ 2) := by
    rw [fSg, fma_exact fsg (by rw [esg]; exact gs), esg, hsgX]
  -- `ta`
  obtain ⟨fn, vn⟩ := wNegOne_spec
  have hta : val (fT x) * X - 1 = β := by rw [hβ]; field_simp; ring
  have eta' : val (fT x) * val x + val (d64 wNegOne) = val (fT x) * X - 1 := by rw [vn]; ring
  have fta : Fin64 (fTa x) := fma_fin ft fx fn (by
    rw [eta', hta]; exact le_2_1023 (by linarith only [bβ, hU1]))
  have vta : val (fTa x) = β := by
    rw [fTa, fma_exact fta (by rw [eta']; exact gt), eta', hta]
  -- `t/2`
  obtain ⟨fh, vh⟩ := wHalf_spec
  have ht1 : (2 : ℝ) ^ (-1002 : ℤ) ≤ |val (fT x)| := by
    rw [hβ, abs_of_nonneg (mul_nonneg hr0.le (by linarith only [hβ'.1]))]
    have : (2 : ℝ) ^ (-1002 : ℤ) ≤ 1 / 2 * 2 ^ (-1000 : ℤ) := by norm_num
    nlinarith only [this, r1, hβ'.1, hr0]
  have fht : Fin64 (d64 wHalf * fT x) := mul_fin fh ft (by
    rw [vh, hβ, abs_of_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg hr0.le (by linarith only [hβ'.1])))]
    have : (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    nlinarith only [this, r2, hβ'.2, hr0])
  have vht : val (d64 wHalf * fT x) = 1 / 2 * (1 / X * (1 + β)) := by
    rw [mul_exact fht (by rw [vh]; exact half_onGrid (onGrid_val ft) ht1), vh, hβ]
  -- `q`
  set θ := α + β + α * β + (1 + β) * (α ^ 2 / 2) with hθ
  have eq' : val (fSg x) * val (d64 wHalf * fT x) + val (fTa x) = θ := by
    rw [vsg, vht, vta, hθ]; field_simp; ring
  have hθ1 : |θ| ≤ 1 := by
    have m1 : |α * β| ≤ 1 / 8 * (1 / 8) := pm (bα.trans hU1) (bβ.trans hU1)
    have m1' := abs_le.1 m1
    have m2 : |α * α| ≤ 1 / 8 * (1 / 8) := pm (bα.trans hU1) (bα.trans hU1)
    have m3 : |(1 + β) * (α * α)| ≤ 2 * (1 / 8 * (1 / 8)) :=
      pm (abs_le.2 ⟨by linarith only [hβ'.1], by linarith only [hβ'.2]⟩) m2
    have m3' := abs_le.1 m3
    rw [hθ, abs_le]
    constructor <;> linarith only [hα'.1, hα'.2, hβ'.1, hβ'.2, m1'.1, m1'.2, m3'.1, m3'.2]
  have fq : Fin64 (fQ x) := fma_fin fsg fht fta (by
    rw [eq']; exact le_2_1023 (by linarith only [hθ1]))
  have vq : val (fQ x) = Model.roundAt fmt θ := by rw [fQ, fma_val fq, eq']
  have eq := weaken_η (roundAt_err θ)
  rw [← vq, show (1 : ℝ) / 9007199254740992 = 1 / 2 ^ 53 by norm_num] at eq
  have hq2 : |val (fQ x)| ≤ 3 := by
    have := abs_le_of_sub eq; norm_num at this; linarith only [this, hθ1]
  exact ⟨fq, hq2, eq⟩

/-- **The error of the fast path.** -/
theorem fast_err {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val x)
    (h2 : val x ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (fP x) ∧ Fin64 (fTl x) ∧
      |val (fP x) + val (fTl x) - rsqrtR (val x)| ≤ 1 / 2 ^ 101 * rsqrtR (val x) ∧
      |val (fTl x)| ≤ 32 / 10 / 2 ^ 53 * rsqrtR (val x) ∧
      |val (fP x) - rsqrtR (val x)| ≤ 32 / 10 / 2 ^ 53 * rsqrtR (val x) := by
  obtain ⟨α, β, γ, bα, bβ, bγ, ⟨fs, ft, fp⟩, hα, hβ, hPa, gs, gt, p1, p2, hP0, hP2⟩ := fP_spec fx h1 h2
  obtain ⟨a1, a2⟩ := root_range h1 h2
  have vp : val (fP x) = Model.roundAt fmt (val (fS x) * val (fT x)) := mul_val fp
  unfold rsqrtR
  set X := val x with hX
  have hX0 : 0 < X := (two_zpow_pos _).trans_le h1
  set a := Real.sqrt X with ha
  have ha0 : 0 < a := (two_zpow_pos _).trans_le a1
  have haX : a * a = X := Real.mul_self_sqrt hX0.le
  have hU1 : U ≤ 1 / 8 := by norm_num [U]
  have r1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / X := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  have r2 : 1 / X ≤ 2 ^ (900 : ℤ) := by
    rw [show (900 : ℤ) = - -900 by norm_num, zpow_neg _ (-900), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) h1
  have hr0 : 0 < 1 / X := by positivity
  have hα' := abs_le.1 (bα.trans hU1)
  have hβ' := abs_le.1 (bβ.trans hU1)
  have hst : val (fS x) * val (fT x) = (1 + α) * (1 + β) / a := by
    rw [hα, hβ, ← haX]; field_simp
  have y1 : (2 : ℝ) ^ (-500 : ℤ) ≤ 1 / a := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le ha0 a2
  have y2 : 1 / a ≤ 2 ^ (450 : ℤ) := by
    rw [show (450 : ℤ) = - -450 by norm_num, zpow_neg _ (-450), ← one_div]
    exact one_div_le_one_div_of_le (two_zpow_pos _) a1
  have hy0 : 0 < 1 / a := by positivity
  have big : ∀ {v : ℝ}, |v| ≤ 16 * (1 / a) → |v| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    refine (mul_le_mul_of_nonneg_left y2 (by norm_num)).trans ?_; norm_num)
  -- `pe`
  have vnp : val (-fP x) = -val (fP x) := val_neg fp
  have epe : val (fS x) * val (fT x) + val (-fP x) = val (fS x) * val (fT x) - val (fP x) := by
    rw [vnp]; ring
  have gpe := pe_onGrid fs ft ha0 (by rw [← haX] at hr0; exact hr0) hα (by rw [hβ, haX]) bα bβ y1 vp
  have fpe : Fin64 (fPe x) := fma_fin fs ft (neg_fin fp) (big (by
    rw [epe, abs_le]; constructor <;> linarith only [p1, p2, hP0, hP2, hy0]))
  have vpe : val (fPe x) = val (fS x) * val (fT x) - val (fP x) := by
    rw [fPe, fma_exact fpe (by rw [epe]; exact gpe), epe]
  -- `q`, `tl`
  obtain ⟨fq, hq2, eq⟩ := fQ_err fx h1 h2 bα bβ fs ft hα hβ gs gt
  have hq2' := abs_le.1 hq2
  have ez : val (-fP x) * val (fQ x) + val (fPe x) =
      val (fS x) * val (fT x) - val (fP x) - val (fP x) * val (fQ x) := by rw [vnp, vpe]; ring
  have ftl : Fin64 (fTl x) := fma_fin (neg_fin fp) fq fpe (big (by
    have := pm (abs_le.2 ⟨by linarith only [hP0, hy0], hP2⟩ : |val (fP x)| ≤ 2 * (1 / a)) hq2
    have := abs_le.1 this
    rw [ez, abs_le]; constructor <;> linarith only [this.1, this.2, p1, p2, hP0, hP2, hy0]))
  have vtl : val (fTl x) = Model.roundAt fmt
      (val (fS x) * val (fT x) - val (fP x) - val (fP x) * val (fQ x)) := by
    rw [fTl, fma_val ftl, ez]
  have etl := roundAt_err (val (fS x) * val (fT x) - val (fP x) - val (fP x) * val (fQ x))
  rw [← vtl, u_val] at etl
  have hza : (val (fS x) * val (fT x) - val (fP x) - val (fP x) * val (fQ x)) * a =
      (1 + α) * (1 + β) - val (fP x) * a - val (fP x) * a * val (fQ x) := by
    rw [hst]; field_simp
  have hηa : η * a ≤ 1 / 2 ^ 200 := by
    refine (mul_le_mul_of_nonneg_left a2 (two_zpow_pos _).le).trans ?_; norm_num [η]
  have hT : |val (fTl x) * a - ((1 + α) * (1 + β) - val (fP x) * a - val (fP x) * a * val (fQ x))| ≤
      1 / 2 ^ 53 * |(1 + α) * (1 + β) - val (fP x) * a - val (fP x) * a * val (fQ x)| +
        1 / 2 ^ 200 := by
    rw [← hza, ← sub_mul, abs_mul, abs_mul, abs_of_pos ha0]
    have := mul_le_mul_of_nonneg_right etl ha0.le
    linarith only [this, hηa]
  obtain ⟨n1, n2, n3⟩ := fast_norm bα bβ bγ hPa eq hT
  have hya : a⁻¹ * a = 1 := inv_mul_cancel₀ ha0.ne'
  have conv : ∀ {v c : ℝ}, |v * a| ≤ c → |v| ≤ c * a⁻¹ := fun {v c} h => by
    rw [abs_mul, abs_of_pos ha0] at h
    rwa [← div_eq_mul_inv, le_div_iff₀ ha0]
  exact ⟨fp, ftl, conv (by rwa [sub_mul, add_mul, hya]), conv n2, conv (by rwa [sub_mul, hya])⟩

/-- The cold test is the mantissa test. -/
theorem mantOk_of_not_cold {t : Binary64} (h : ¬ fCold t) : mantOk t := by
  unfold fCold at h
  unfold mantOk
  rw [show (0x1ffffffffffff#64) = BitVec.ofNat 64 (2 ^ 49 - 1) by decide, BitVec.toNat_and,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by norm_num : 2 ^ 49 - 1 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod] at h
  omega

/-- **A sum `p + tl` rounds correctly to nearest** when the test passes on `tl`, given the error of `fast_err`. -/
theorem rn_of_err {p tl : Binary64} {y : ℝ} (fp : Fin64 p) (ft : Fin64 tl)
    (y1 : (2 : ℝ) ^ (-500 : ℤ) ≤ y) (y2 : y ≤ 2 ^ (450 : ℤ))
    (e1 : |val p + val tl - y| ≤ 1 / 2 ^ 101 * y) (e2 : |val tl| ≤ 32 / 10 / 2 ^ 53 * y)
    (e3 : |val p - y| ≤ 32 / 10 / 2 ^ 53 * y) (hc : ¬ fCold tl) :
    Fin64 (p + tl) ∧ val (p + tl) = Model.roundAt fmt y := by
  have hy0 : 0 < y := (two_zpow_pos _).trans_le y1
  have e1' := abs_le.1 e1
  have e3' := abs_le.1 e3
  have hyp : y ≤ 1001 / 1000 * val p := by linarith only [e3'.1, hy0]
  have hp0 : 0 < val p := by linarith only [hyp, hy0]
  obtain ⟨E, E1, E2⟩ := exists_binade hp0.ne'
  rw [abs_of_pos hp0] at E1 E2
  have hE : -900 ≤ E := by
    have h3 : (2 : ℝ) ^ (-501 : ℤ) < 2 ^ (E + 1) := by
      have : (2 : ℝ) ^ (-501 : ℤ) = 1 / 2 * 2 ^ (-500 : ℤ) := by norm_num
      rw [this]
      generalize (2 : ℝ) ^ (-500 : ℤ) = q at y1
      linarith only [y1, hyp, E2, hp0]
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  have g0 := two_zpow_pos (E - 97)
  have g1 : (2 : ℝ) ^ (E + 1) = 2 ^ 98 * 2 ^ (E - 97) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g2 : (2 : ℝ) ^ (E - 50) = 2 ^ 47 * 2 ^ (E - 97) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hs := mant_round hE (onGrid_val fp) E1 ft
    (by rw [g2]; rw [g1] at E2; norm_num at E2 e2 ⊢; linarith only [e2, hyp, E2, g0])
    (by rw [g1] at E2; norm_num at E2 e1 ⊢; linarith only [e1, hyp, E2, g0]) (mantOk_of_not_cold hc)
  have ff : Fin64 (p + tl) := add_fin fp ft (by
    have : (4 : ℝ) * 2 ^ (450 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    rw [abs_le]; constructor <;> linarith only [e1'.1, e1'.2, hy0, y2, this])
  exact ⟨ff, by rw [add_val ff, hs]⟩

/-- **The fast path rounds correctly to nearest** when its test passes. -/
theorem fast_rn {x : Binary64} (fx : Fin64 x) (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ val x)
    (h2 : val x ≤ 2 ^ (1000 : ℤ)) (hc : ¬ fCold (fTl x)) :
    Fin64 (fP x + fTl x) ∧
      val (fP x + fTl x) = Model.roundAt fmt (rsqrtR (val x)) := by
  obtain ⟨fp, ft, e1, e2, e3⟩ := fast_err fx h1 h2
  obtain ⟨a1, a2⟩ := root_range h1 h2
  have ha0 : 0 < Real.sqrt (val x) := (two_zpow_pos _).trans_le a1
  refine rn_of_err fp ft ?_ ?_ e1 e2 e3 hc
  · rw [rsqrtR, zpow_neg]; exact inv_anti₀ ha0 a2
  · rw [rsqrtR, show (450 : ℤ) = - -450 by norm_num, zpow_neg _ (-450)]
    exact inv_anti₀ (two_zpow_pos _) a1

end Mathri.Rsqrt.F64
