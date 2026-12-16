/-
Taylor bounds for the binary32 `sinhf_p2`, `coshf_p2` and `tanhf_p3`: `e^r` within
`2·|r|^10/10!` of its Taylor polynomial of degree 9 (`exp_t10`), and `sinh x` within `2·|x|^15/15!`
of its Taylor polynomial of degree 13 (`sinh_t15`), from Mathlib's `Complex.exp_bound'`, which
holds on `|x| ≤ 8` (`Real.exp_bound` needs `|x| ≤ 1`, short of the `1.25` of `sinhf_p2`'s
polynomial).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Mathri.Sinh

open Finset

/-- `e^x` to degree 9. -/
noncomputable def eP10 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040 +
    x ^ 8 / 40320 + x ^ 9 / 362880

/-- `sinh x` to degree 13. -/
noncomputable def sP15 (x : ℝ) : ℝ :=
  x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880 + x ^ 11 / 39916800 +
    x ^ 13 / 6227020800

private theorem exp_bound_real {x : ℝ} {n : ℕ} (hx : |x| / n.succ ≤ 1 / 2) :
    |Real.exp x - ∑ m ∈ range n, x ^ m / m.factorial| ≤ |x| ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := n) (by rw [Complex.norm_real]; simpa using hx)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  have e : Complex.exp (x : ℂ) - ∑ m ∈ range n, (x : ℂ) ^ m / m.factorial =
      ((Real.exp x - ∑ m ∈ range n, x ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

/-- **`e^x` to degree 9**, on `|x| ≤ 1`. -/
theorem exp_t10 {x : ℝ} (hx : |x| ≤ 1) : |Real.exp x - eP10 x| ≤ |x| ^ 10 / 1814400 := by
  have h := exp_bound_real (x := x) (n := 10) (by
    have : |x| / ((Nat.succ 10 : ℕ) : ℝ) ≤ 1 / 11 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; push_cast; linarith only [hx]
    exact this.trans (by norm_num))
  have e : ∑ m ∈ range 10, x ^ m / (m.factorial : ℝ) = eP10 x := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, eP10]; push_cast; ring
  rw [e] at h
  have e2 : |x| ^ 10 / ((Nat.factorial 10 : ℕ) : ℝ) * 2 = |x| ^ 10 / 1814400 := by
    simp only [Nat.factorial]; push_cast; ring
  rwa [e2] at h

/-- **`sinh x` to degree 13**, on `|x| ≤ 2`. -/
theorem sinh_t15 {x : ℝ} (hx : |x| ≤ 2) : |Real.sinh x - sP15 x| ≤ |x| ^ 15 / 653837184000 := by
  have hb : ∀ y : ℝ, |y| ≤ 2 → |Real.exp y - ∑ m ∈ range 15, y ^ m / (m.factorial : ℝ)| ≤
      |y| ^ 15 / ((Nat.factorial 15 : ℕ) : ℝ) * 2 := fun y hy =>
    exp_bound_real (by
      have : |y| / ((Nat.succ 15 : ℕ) : ℝ) ≤ 2 / 16 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; push_cast; linarith only [hy]
      exact this.trans (by norm_num))
  have e1 := hb x hx
  have e2 := hb (-x) (by rw [abs_neg]; exact hx)
  rw [abs_neg] at e2
  have s : ∀ y : ℝ, ∑ m ∈ range 15, y ^ m / (m.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
        y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 +
        y ^ 12 / 479001600 + y ^ 13 / 6227020800 + y ^ 14 / 87178291200 := fun y => by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at e1 e2
  have ef : ((Nat.factorial 15 : ℕ) : ℝ) = 1307674368000 := by
    simp only [Nat.factorial]; push_cast; ring
  rw [ef] at e1 e2
  have hp : 0 ≤ |x| ^ 15 := by positivity
  rw [Real.sinh_eq, sP15]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]
  constructor
  · nlinarith only [l1, r2, hp]
  · nlinarith only [r1, l2, hp]

end Mathri.Sinh
