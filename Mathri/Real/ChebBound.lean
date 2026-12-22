/-
Certificates of polynomial bounds by Chebyshev coefficients. A polynomial `F` (a list of rational
coefficients, constant term first) with `F = Σ φ_j·T_j`, the `T_j` the Chebyshev polynomials, is
bounded by `Σ|φ_j|` on `[-1, 1]` (`cheb_bound`), as `|T_j| ≤ 1` there. The check of `F = Σ φ_j·T_j`
is a computation on lists of rationals (`decide +kernel`), and the polynomial `F` itself is
computed from smaller ones by `pmul`, `padd`, `psub`, whose values are the products and sums of
the values (`evalP_pmul`, …). A smooth `F` that is small on the interval has small `φ_j`: no
subdivision, and no cancellation as in monomials.
-/
module

public import Mathri.Real.ListPoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Mathri.Real.Cheb

/-- The difference of two polynomials. -/
def psub (p q : List ℚ) : List ℚ := padd p (psmul (-1) q)

/-- `p(δ·t)` as a polynomial in `t`: the coefficient `a_i` becomes `a_i·δ^i·pw`. -/
def pdil (δ : ℚ) : ℚ → List ℚ → List ℚ
  | _, [] => []
  | pw, a :: p => (a * pw) :: pdil δ (pw * δ) p

theorem pv_psub (p q : List ℚ) (x : ℝ) : pv (psub p q) x = pv p x - pv q x := by
  simp only [psub, pv_padd, pv_psmul]; push_cast; ring

theorem pv_pdil (δ : ℚ) (p : List ℚ) :
    ∀ (pw : ℚ) (t : ℝ), pv (pdil δ pw p) t = pw * pv p (δ * t) := by
  induction p with
  | nil => intro pw t; simp [pdil]
  | cons a p ih =>
    intro pw t
    simp only [pdil, pv_cons, ih]; push_cast; ring

/-- The sum of the absolute values of the coefficients. -/
def sabs : List ℚ → ℚ
  | [] => 0
  | c :: cs => |c| + sabs cs

/-! ## Chebyshev polynomials -/

/-- `Σ φ_j·T_j`, from `a = T_n` and `b = T_(n+1)`. -/
def chebSum : List ℚ → List ℚ → List ℚ → List ℚ
  | [], _, _ => []
  | c :: cs, a, b => padd (psmul c a) (chebSum cs b (psub (psmul 2 (0 :: b)) a))

private theorem chebSum_bound (θ : ℝ) :
    ∀ (φ a b : List ℚ) (n : ℕ), pv a (Real.cos θ) = Real.cos (n * θ) →
      pv b (Real.cos θ) = Real.cos ((n + 1) * θ) →
      |pv (chebSum φ a b) (Real.cos θ)| ≤ (sabs φ : ℝ)
  | [], _, _, _, _, _ => by simp [chebSum, sabs]
  | c :: cs, a, b, n, ha, hb => by
    have hn : pv (psub (psmul 2 (0 :: b)) a) (Real.cos θ) = Real.cos ((n + 2) * θ) := by
      rw [pv_psub, pv_psmul]
      simp only [pv, hb, ha]
      have h1 : Real.cos ((n + 2 : ℝ) * θ) = Real.cos ((n + 1) * θ + θ) := by ring_nf
      have h2 : Real.cos (n * θ) = Real.cos ((n + 1) * θ - θ) := by ring_nf
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      push_cast; ring
    have hb' : pv b (Real.cos θ) = Real.cos
        (((n + 1 : ℕ) : ℝ) * θ) := by rw [hb]; push_cast; ring_nf
    have ih := chebSum_bound θ cs b _ (n + 1) hb' (by rw [hn]; push_cast; ring_nf)
    simp only [chebSum, pv_padd, pv_psmul]
    simp only [sabs]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul, ha]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **A polynomial in Chebyshev form is bounded by the sum of its coefficients**, on `[-1, 1]`. -/
theorem cheb_bound (F φ : List ℚ) (h : chebSum φ [1] [0, 1] = F) {t : ℝ} (ht : |t| ≤ 1) :
    |pv F t| ≤ (sabs φ : ℝ) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, t = Real.cos θ := ⟨Real.arccos t, (Real.cos_arccos (abs_le.1 ht).1
      (abs_le.1 ht).2).symm⟩
  subst h
  exact chebSum_bound θ φ [1] [0, 1] 0 (by simp [pv]) (by simp [pv])

end Mathri.Real.Cheb
