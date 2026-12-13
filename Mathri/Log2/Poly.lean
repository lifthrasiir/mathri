/-
Polynomials against the series of `log (1 + w)/w`, shared by the `log2` and `log` kernels: Horner's
scheme over the reals (`hornR`), the series' coefficients over `L` (`logCoefs`, `log b` for base `b`),
and their Horner sum, the partial sum of `log(1 + w)/L` (`hornR_logCoefs`).
-/
module

public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2

/-- Horner's scheme over the reals: `c₀ + w·(c₁ + w·(…))`. -/
def hornR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => c + w * hornR cs w

/-- The `m` coefficients `(-1)^(n+i)/((n+i+1)·L)` of the series of `log2(1 + w)/w` from the
`n`-th on. -/
noncomputable def logCoefs (L : ℝ) (n : ℕ) : ℕ → List ℝ
  | 0 => []
  | m + 1 => ((-1) ^ n / ((n + 1) * L)) :: logCoefs L (n + 1) m

/-- The series' coefficients evaluated by Horner: the partial sum of `log2(1 + w)`. -/
theorem hornR_logCoefs (L w : ℝ) : ∀ (m n : ℕ),
    w ^ (n + 1) * hornR (logCoefs L n m) w =
      ∑ i ∈ Finset.range m, (-1) ^ (n + i) * w ^ (n + i + 1) / ((n + i + 1) * L)
  | 0, n => by simp [logCoefs, hornR]
  | m + 1, n => by
      rw [Finset.sum_range_succ', logCoefs, hornR, mul_add]
      have ih := hornR_logCoefs L w m (n + 1)
      have e : w ^ (n + 1) * (w * hornR (logCoefs L (n + 1) m) w) =
          w ^ (n + 1 + 1) * hornR (logCoefs L (n + 1) m) w := by ring
      rw [e, ih, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring_nf
      · ring

end Mathri.Log2
