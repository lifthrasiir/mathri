/-
Phase 0.5, Layer 1 for the f32 T2 kernel (mod π, degree 7): relative approximation error

  ∀ x, |x| ≤ π/2 → |P(x) - sin x| ≤ 1.054e-6 · |x|          (≈ 2^-19.86)

Same route as `Sin13Approx`: Taylor through x^14 (remainder |x|^15/15!) plus one SOS certificate
per side for the degree-6 residual polynomial in t = x² on [0, 1.5708²].
-/
import FloatLib.Tactic.Interval
import MathriSpike.SinTaylor

namespace MathriSpike.SinT2

open Finset

/-- Exact values of the binary32 words `BE2AA889 3C083899 B9426DE7` (c3, c5, c7). -/
def C : List ℚ := [
    -11184265/67108864,
    8927385/1073741824,
    -12742119/68719476736]

/-- The ideal (real-arithmetic) kernel polynomial. -/
noncomputable def P (x : ℝ) : ℝ := x * (1 + ∑ k ∈ range 3, (C.getD k 0 : ℝ) * (x ^ 2) ^ (k + 1))

/-- `(P(x) - T₁₃(x)) / x` as a polynomial in `t = x²` (`tools/sin_residual.py`). -/
def q : List ℚ := [
    0,
    1637/201326592,
    -306953/16106127360,
    281199811/21646635171840,
    -1/362880,
    1/39916800,
    -1/6227020800]

theorem q_bound : ∀ t ∈ Set.Icc (0 : ℝ) 2.46741264,
    |∑ k ∈ range 7, (q.getD k 0 : ℝ) * t ^ k| ≤ 1.0535e-6 := by
  interval (lower := "certs/sinT2_q_lower.txt") (upper := "certs/sinT2_q_upper.txt")

theorem taylor_eq (x : ℝ) :
    ∑ i ∈ range 15, iteratedDeriv i Real.sin 0 * x ^ i / (i.factorial : ℝ) =
      x * ∑ j ∈ range 7, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j := by
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient]
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial]
  ring

theorem P_sub_taylor (x : ℝ) :
    P x - x * ∑ j ∈ range 7, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j =
      x * ∑ k ∈ range 7, (q.getD k 0 : ℝ) * (x ^ 2) ^ k := by
  simp [P, C, q, Finset.sum_range_succ, Nat.factorial]
  ring

theorem approx_error (x : ℝ) (hx : |x| ≤ Real.pi / 2) :
    |P x - Real.sin x| ≤ 1.054e-6 * |x| := by
  have hB : |x| ≤ 1.5708 := by linarith [Real.pi_lt_d4]
  have ht : x ^ 2 ∈ Set.Icc (0 : ℝ) 2.46741264 :=
    ⟨sq_nonneg x, by nlinarith [sq_abs x, abs_nonneg x]⟩
  have hq := q_bound _ ht
  have hT := MathriSpike.abs_sin_sub_taylor_le x 14
  rw [taylor_eq] at hT
  have hrem : |x| ^ 15 / ((15 : ℕ).factorial : ℝ) ≤ 4.3e-10 * |x| := by
    have h14 : |x| ^ 14 ≤ 1.5708 ^ 14 := pow_le_pow_left₀ (abs_nonneg x) hB 14
    rw [div_le_iff₀ (by positivity), pow_succ]
    norm_num [Nat.factorial]
    nlinarith [abs_nonneg x, pow_nonneg (abs_nonneg x) 14]
  have key : P x - Real.sin x =
      x * ∑ k ∈ range 7, (q.getD k 0 : ℝ) * (x ^ 2) ^ k +
        (x * ∑ j ∈ range 7, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j -
          Real.sin x) := by
    rw [← P_sub_taylor]; ring
  rw [key]
  calc _ ≤ |x * ∑ k ∈ range 7, (q.getD k 0 : ℝ) * (x ^ 2) ^ k| +
        |x * ∑ j ∈ range 7, ((-1 : ℝ) ^ j / ((2 * j + 1).factorial : ℝ)) * (x ^ 2) ^ j -
          Real.sin x| := abs_add_le _ _
    _ ≤ |x| * 1.0535e-6 + 4.3e-10 * |x| := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hq (abs_nonneg x))
          (by rw [abs_sub_comm]; exact hT.trans hrem)
    _ ≤ 1.054e-6 * |x| := by nlinarith [abs_nonneg x]

end MathriSpike.SinT2

#print axioms MathriSpike.SinT2.approx_error
