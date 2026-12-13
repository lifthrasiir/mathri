/-
The series of the binary64 `atan`/`asin`/`acos` accurate path: `S(v) = Σ_{n<11} (-v)^n/(2n+1)`,
`|arctan ρ - ρ·S(ρ²)| ≤ 2ρ^23` for `0 ≤ ρ ≤ 1/2`, and `S` is `1`-Lipschitz on `[0, 1/1000]`.
-/
module

public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

/-- `Σ_{n<m} (-v)^n/(2(k+n)+1)`: the tail from `k` of the series of `arctan √v/√v`. -/
noncomputable def serS (v : ℝ) (k m : ℕ) : ℝ :=
  ∑ n ∈ Finset.range m, (-v) ^ n / (2 * (k + n) + 1)

theorem serS_succ (v : ℝ) (k m : ℕ) :
    serS v k (m + 1) = 1 / (2 * k + 1) + (-v) * serS v (k + 1) m := by
  unfold serS
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring

/-- The truncation of the series of `arctan`. -/
theorem arctan_trunc {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    |Real.arctan ρ - ρ * serS (ρ ^ 2) 0 11| ≤ 2 * ρ ^ 23 := by
  have hs := Real.hasSum_arctan (x := ρ) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; linarith)
  have ht := (hasSum_nat_add_iff' 11).mpr hs
  have he : ρ * serS (ρ ^ 2) 0 11 =
      ∑ i ∈ Finset.range 11, (-1) ^ i * ρ ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    unfold serS
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    rw [neg_pow, ← pow_mul]
    ring
  rw [he]
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg ρ) hρ2).mul_left (ρ ^ 23)
  have hb : ∀ n : ℕ, |(-1) ^ (n + 11) * ρ ^ (2 * (n + 11) + 1) / ((2 * (n + 11) + 1 : ℕ) : ℝ)| ≤
      ρ ^ 23 * (ρ ^ 2) ^ n := by
    intro n
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
      Nat.abs_cast]
    have e : ρ ^ (2 * (n + 11) + 1) = ρ ^ 23 * (ρ ^ 2) ^ n := by ring
    rw [e]
    exact div_le_self (by positivity) (by norm_cast; omega)
  have hi : (1 - ρ ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; nlinarith
  have hp : ρ ^ 23 * (1 - ρ ^ 2)⁻¹ ≤ 2 * ρ ^ 23 := by
    rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_le]
  constructor
  · have := hasSum_le (fun n => neg_le_of_abs_le (hb n)) hg.neg ht
    linarith
  · have := hasSum_le (fun n => le_of_abs_le (hb n)) ht hg
    linarith

/-- `S` is `1`-Lipschitz on `[0, 1/1000]`. -/
theorem serS_lip {v w : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 1000) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 1000) :
    |serS v 0 11 - serS w 0 11| ≤ |v - w| := by
  unfold serS
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hM : max |-v| |-w| ≤ 1 / 1000 := by
    rw [abs_neg, abs_neg, abs_of_nonneg hv0, abs_of_nonneg hw0]; exact max_le hv hw
  calc ∑ n ∈ Finset.range 11, |(-v) ^ n / (2 * ((0 : ℕ) + n : ℝ) + 1) -
          (-w) ^ n / (2 * ((0 : ℕ) + n : ℝ) + 1)|
      ≤ ∑ n ∈ Finset.range 11, |v - w| * (n * (1 / 1000) ^ (n - 1) / (2 * n + 1)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [← sub_div, abs_div, Nat.cast_zero, zero_add,
          abs_of_pos (show (0 : ℝ) < 2 * n + 1 by positivity), mul_div_assoc']
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine (abs_pow_sub_pow_le (-v) (-w) n).trans ?_
        rw [show -v - -w = -(v - w) by ring, abs_neg, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hM _)
          (Nat.cast_nonneg _)
    _ = |v - w| * ∑ n ∈ Finset.range 11, (n * (1 / 1000 : ℝ) ^ (n - 1) / (2 * n + 1)) := by
        rw [Finset.mul_sum]
    _ ≤ |v - w| := by
        apply mul_le_of_le_one_right (abs_nonneg _)
        norm_num [Finset.sum_range_succ]

theorem serS_zero : serS 0 0 11 = 1 := by
  norm_num [serS, Finset.sum_range_succ]

end Mathri.Atan
