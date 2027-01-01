/-
`arsinh` and `arcosh` of large arguments against `log 2x`:

    arsinh x = log 2x + C(1/x²),  arcosh x = log 2x + C(-1/x²),  C(τ) = log((1 + √(1 + τ))/2)

and `C` against its Taylor polynomial of degree 6 for `|τ| ≤ 1/64` (`corr_near`). With `d = (√(1 + τ) - 1)/2`,
`C = log(1 + d)` and `τ = 4d(1 + d)`, so both are polynomials in `d` up to the remainder of `log(1 + d)`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mathri.Asinh.Tab

/-- `C(τ)`. -/
noncomputable def corrR (t : ℝ) : ℝ := Real.log ((1 + √(1 + t)) / 2)

/-- Its Taylor polynomial, without the constant term 0. -/
noncomputable def corrP (t : ℝ) : ℝ :=
  t * (1 / 4 - 3 / 32 * t + t ^ 2 * (5 / 96 - 35 / 1024 * t + t ^ 2 * (63 / 2560 - 77 / 4096 * t)))

theorem corr_near {t : ℝ} (ht : |t| ≤ 1 / 64) : |corrR t - corrP t| ≤ 1 / 2 ^ 44 := by
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have h1 : 0 ≤ 1 + t := by linarith only [t1]
  set s := √(1 + t) with hs
  have hss : s * s = 1 + t := Real.mul_self_sqrt h1
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set d := (s - 1) / 2 with hd
  have hs' : s = 1 + 2 * d := by rw [hd]; ring
  have htd : t = 4 * d * (1 + d) := by
    have : t = s * s - 1 := by rw [hss]; ring
    rw [this, hs']; ring
  -- `|d| ≤ 1/250`
  have hdb : |d| ≤ 1 / 250 := by
    have e : (s - 1) * (s + 1) = t := by linarith only [hss]
    have b : |s - 1| ≤ |t| := by
      rw [← e, abs_mul]
      have : 1 ≤ |s + 1| := by rw [abs_of_nonneg (by linarith only [hs0])]; linarith only [hs0]
      exact le_mul_of_one_le_right (abs_nonneg _) this
    have b' := b.trans ht
    obtain ⟨b1, b2⟩ := abs_le.1 b'
    have c : |s - 1| * (63 / 32) ≤ |t| := by
      rw [← e, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (by linarith only [hs0])]; linarith only [b1]
    rw [hd, abs_div, abs_two]
    linarith only [c, ht]
  obtain ⟨d1, d2⟩ := abs_le.1 hdb
  have hC : corrR t = Real.log (1 + d) := by
    unfold corrR; rw [← hs, hs']; congr 1; ring
  have hl := Real.abs_log_sub_add_sum_range_le (x := -d) (by rw [abs_neg]; linarith only [hdb]) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at hl
  have d7 : |d| ^ 7 ≤ (1 / 250) ^ 7 := pow_le_pow_left₀ (abs_nonneg _) hdb 7
  have hl' : |d| ^ (6 + 1) / (1 - |d|) ≤ 1 / 2 ^ 50 := by
    rw [div_le_iff₀ (by linarith only [hdb])]
    have : |d| ^ (6 + 1) = |d| ^ 7 := rfl
    rw [this]
    have : (1 : ℝ) / 2 ^ 50 * (249 / 250) ≤ 1 / 2 ^ 50 * (1 - |d|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hdb]) (by positivity)
    refine (d7.trans ?_).trans this
    norm_num
  have hl2 := hl.trans hl'
  -- the two polynomials in `d` agree up to the sixth power
  have key : corrP t = d - d ^ 2 / 2 + d ^ 3 / 3 - d ^ 4 / 4 + d ^ 5 / 5 - d ^ 6 / 6 -
      d ^ 7 * (245 + d * (3647 / 4 + d * (1414 + d * (5649 / 5 + d * (462 + d * 77))))) := by
    rw [htd]; unfold corrP; ring
  have hq : |245 + d * (3647 / 4 + d * (1414 + d * (5649 / 5 + d * (462 + d * 77))))| ≤ 300 := by
    have st : ∀ {c x B : ℝ}, 0 ≤ c → |x| ≤ B → |c + d * x| ≤ c + B / 250 := fun {c x B} hc hx => by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hc, abs_mul]
      have := mul_le_mul hdb hx (abs_nonneg x) (by norm_num)
      linarith only [this]
    have a1 : |462 + d * 77| ≤ 463 := (st (by norm_num) (abs_of_pos (by norm_num)).le).trans (by norm_num)
    have a2 := st (c := 5649 / 5) (by norm_num) a1
    have a3 := st (c := 1414) (by norm_num) a2
    have a4 := st (c := 3647 / 4) (by norm_num) a3
    exact (st (c := 245) (by norm_num) a4).trans (by norm_num)
  have hr : |d ^ 7 * (245 + d * (3647 / 4 + d * (1414 + d * (5649 / 5 + d * (462 + d * 77)))))| ≤
      1 / 2 ^ 46 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul d7 hq (abs_nonneg _) (by positivity)).trans (by norm_num)
  rw [hC, key]
  rw [abs_le] at hl2 hr ⊢
  constructor <;> (ring_nf at hl2 hr ⊢; linarith only [hl2.1, hl2.2, hr.1, hr.2])

/-- `0 ≤ C(τ) ≤ τ` for `τ ≥ 0`. -/
theorem corrR_le {t : ℝ} (ht : 0 ≤ t) : 0 ≤ corrR t ∧ corrR t ≤ t := by
  have h1 : 1 ≤ √(1 + t) := Real.one_le_sqrt.2 (by linarith only [ht])
  have h2 : √(1 + t) ≤ 1 + t :=
    (Real.sqrt_le_sqrt (by nlinarith only [ht])).trans (Real.sqrt_sq (by linarith only [ht])).le
  unfold corrR
  refine ⟨Real.log_nonneg (by linarith only [h1]), ?_⟩
  refine (Real.log_le_sub_one_of_pos (by linarith only [h1])).trans (by linarith only [h2, ht])

/-- `arsinh` of a positive number. -/
theorem arsinh_large {x : ℝ} (hx : 0 < x) :
    Real.arsinh x = Real.log x + (Real.log 2 + corrR (1 / (x * x))) := by
  have e : √(1 + x ^ 2) = x * √(1 + 1 / (x * x)) := by
    rw [show 1 + x ^ 2 = x ^ 2 * (1 + 1 / (x * x)) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hx.le]
  have hs := Real.sqrt_nonneg (1 + 1 / (x * x))
  unfold Real.arsinh corrR
  rw [e, ← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul hx.ne' (by positivity)]
  congr 1; ring

/-- `arcosh` from 1 up. -/
theorem arcosh_large {x : ℝ} (hx : 1 ≤ x) :
    Real.arcosh x = Real.log x + (Real.log 2 + corrR (-(1 / (x * x)))) := by
  have h0 : 0 < x := by linarith only [hx]
  have hi : 0 ≤ 1 + -(1 / (x * x)) := by
    have : 1 / (x * x) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := mul_le_mul hx hx (by norm_num) h0.le
      linarith only [this]
    linarith only [this]
  have e : √(x ^ 2 - 1) = x * √(1 + -(1 / (x * x))) := by
    rw [show x ^ 2 - 1 = x ^ 2 * (1 + -(1 / (x * x))) by field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
  have hs := Real.sqrt_nonneg (1 + -(1 / (x * x)))
  unfold Real.arcosh corrR
  rw [e, ← Real.log_mul (by norm_num) (by positivity), ← Real.log_mul h0.ne' (by positivity)]
  congr 1; ring

end Mathri.Asinh.Tab
