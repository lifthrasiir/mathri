/-
The arithmetic-geometric mean on nonnegative reals (`agmR`, Mathlib's `NNReal.agm`) and how the
rounded iteration follows it: it is monotone and homogeneous, so moving both arguments by a relative
`δ` moves it by at most `δ` (`agmR_perturb`), one step leaves it (`agmR_step`), and the ratio of
the arguments falls from `R` to `(1 + R)/(2√R)` in a step (`ratio_step`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean

@[expose] public section

namespace Mathri.Real

open NNReal

/-- The arithmetic-geometric mean of `x, y ≥ 0`. -/
noncomputable def agmR (x y : ℝ) : ℝ := (NNReal.agm x.toNNReal y.toNNReal : ℝ)

private theorem seq_mono {x y x' y' : ℝ≥0} (hx : x ≤ x') (hy : y ≤ y') (n : ℕ) :
    (agmSequences x y n).1 ≤ (agmSequences x' y' n).1 ∧
      (agmSequences x y n).2 ≤ (agmSequences x' y' n).2 := by
  induction n with
  | zero =>
    simp only [agmSequences_zero]
    exact ⟨NNReal.sqrt_le_sqrt.2 (mul_le_mul' hx hy), by gcongr⟩
  | succ n ih =>
    simp only [agmSequences_succ']
    exact ⟨NNReal.sqrt_le_sqrt.2 (mul_le_mul' ih.1 ih.2), by have := ih.1; have := ih.2; gcongr⟩

theorem agmR_mono {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') : agmR x y ≤ agmR x' y' := by
  unfold agmR
  rw [NNReal.coe_le_coe]
  exact le_of_tendsto_of_tendsto' tendsto_agmSequences_snd_agm tendsto_agmSequences_snd_agm
    fun n => (seq_mono (Real.toNNReal_le_toNNReal hx) (Real.toNNReal_le_toNNReal hy) n).2

theorem agmR_mul {k x y : ℝ} (hk : 0 ≤ k) : agmR (k * x) (k * y) = k * agmR x y := by
  unfold agmR
  rw [Real.toNNReal_mul hk, Real.toNNReal_mul hk, agm_mul_distrib, NNReal.coe_mul,
    Real.coe_toNNReal k hk]

theorem agmR_comm (x y : ℝ) : agmR x y = agmR y x := by unfold agmR; rw [agm_comm]

theorem agmR_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    agmR ((x + y) / 2) (Real.sqrt (x * y)) = agmR x y := by
  unfold agmR
  rw [agm_eq_agm_gm_am (x := x.toNNReal), agm_comm]
  congr 2
  · apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_sqrt, NNReal.coe_mul,
      Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]
  · apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, NNReal.coe_add,
      Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]; norm_num

theorem min_le_agmR {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y ≤ agmR x y := by
  have h : min x.toNNReal y.toNNReal ≤ agm x.toNNReal y.toNNReal := min_le_agm
  rw [← NNReal.coe_le_coe, NNReal.coe_min, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy] at h
  exact h

theorem agmR_le_max {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : agmR x y ≤ max x y := by
  have h : agm x.toNNReal y.toNNReal ≤ max x.toNNReal y.toNNReal := agm_le_max
  rw [← NNReal.coe_le_coe, NNReal.coe_max, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy] at h
  exact h

/-- **A relative change `δ` of both arguments** changes the mean by at most `δ`. -/
theorem agmR_perturb {x y x' y' δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h1 : |x' - x| ≤ δ * x) (h2 : |y' - y| ≤ δ * y) : |agmR x' y' - agmR x y| ≤ δ * agmR x y := by
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨a3, a4⟩ := abs_le.1 h2
  have u := agmR_mono (show x' ≤ (1 + δ) * x by linarith only [a2])
    (show y' ≤ (1 + δ) * y by linarith only [a4])
  have l := agmR_mono (show (1 - δ) * x ≤ x' by linarith only [a1])
    (show (1 - δ) * y ≤ y' by linarith only [a3])
  rw [agmR_mul (by linarith only [hδ])] at u
  rw [agmR_mul (by linarith only [hδ1])] at l
  rw [abs_le]; constructor <;> linarith only [u, l]

/-- **The ratio after a step**, with a relative error `δ` of each mean. -/
theorem ratio_step {a b a' b' R R' δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 1 ≤ R)
    (h1 : a ≤ R * b) (h2 : b ≤ R * a) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hA : |a' - (a + b) / 2| ≤ δ * ((a + b) / 2)) (hB : |b' - Real.sqrt (a * b)| ≤ δ * Real.sqrt (a * b))
    (hR0 : 1 ≤ R') (hR' : (1 + R) ^ 2 * (1 + 4 * δ) ^ 2 ≤ 4 * R * R' ^ 2) (hR1 : 1 + 4 * δ ≤ R') :
    a' ≤ R' * b' ∧ b' ≤ R' * a' := by
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨a3, a4⟩ := abs_le.1 hB
  set g := Real.sqrt (a * b)
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos ha hb)
  have hg2 : g ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
  set m := (a + b) / 2 with hm
  have hmp : 0 < m := by positivity
  have hgm : g ≤ m := by
    refine Real.sqrt_le_iff.2 ⟨hmp.le, ?_⟩
    have := sq_nonneg (a - b)
    rw [hm]; linarith only [this]
  have hf : (1 + δ) ≤ (1 - δ) * (1 + 4 * δ) := by
    have : δ * δ ≤ δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ1 hδ
    linarith only [this, hδ]
  have hd1 : 0 < 1 - δ := by linarith only [hδ1]
  constructor
  · -- `m(1 + 4δ) ≤ R'·g`
    have key : m * (1 + 4 * δ) ≤ R' * g := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have k0 : 0 ≤ (R * b - a) * (R * a - b) :=
        mul_nonneg (by linarith only [h1]) (by linarith only [h2])
      have k1 : 4 * R * m ^ 2 ≤ (1 + R) ^ 2 * g ^ 2 := by
        rw [hg2, hm]; linarith only [k0]
      have hRp : 0 < 4 * R := by linarith only [hR]
      refine le_of_mul_le_mul_left ?_ hRp
      calc 4 * R * (m * (1 + 4 * δ)) ^ 2 = 4 * R * m ^ 2 * (1 + 4 * δ) ^ 2 := by ring
        _ ≤ (1 + R) ^ 2 * g ^ 2 * (1 + 4 * δ) ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
        _ = (1 + R) ^ 2 * (1 + 4 * δ) ^ 2 * g ^ 2 := by ring
        _ ≤ 4 * R * R' ^ 2 * g ^ 2 := mul_le_mul_of_nonneg_right hR' (sq_nonneg _)
        _ = 4 * R * (R' * g) ^ 2 := by ring
    have k2 := mul_le_mul_of_nonneg_left hf hmp.le
    have k3 := mul_le_mul_of_nonneg_left key hd1.le
    have k4 := mul_le_mul_of_nonneg_left (show (1 - δ) * g ≤ b' by linarith only [a3])
      (by linarith only [hR0] : 0 ≤ R')
    linarith only [a2, k2, k3, k4]
  · have k2 := mul_le_mul_of_nonneg_left hf hg.le
    have k3 := mul_le_mul_of_nonneg_left hR1 (mul_pos hd1 hmp).le
    have k4 := mul_le_mul_of_nonneg_left (show (1 - δ) * m ≤ a' by linarith only [a1])
      (by linarith only [hR0] : 0 ≤ R')
    have k5 := mul_le_mul_of_nonneg_right hgm (mul_nonneg hd1.le (by linarith only [hδ] : 0 ≤ 1 + 4 * δ))
    linarith only [a4, k2, k3, k4, k5]
where
  le_of_sq_le_sq {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := le_of_sq_le_sq' h hy
  le_of_sq_le_sq' {x y : ℝ} (h : x ^ 2 ≤ y ^ 2) (hy : 0 ≤ y) : x ≤ y := by
    nlinarith only [h, hy, abs_le_of_sq_le_sq h hy, le_abs_self x]

end Mathri.Real
