/-
`log P(a, x e^t)` and `log Q(a, x e^t)` with their derivatives in `t` (`flow`), and what a value `v` of `P` or `Q` is there (`flow_root`).
-/
module

public import Mathri.Special.GammaIncInv.Series
public import Mathri.Special.GammaIncInv.Exist
public import Mathri.Special.GammaInc.Cmp
import Mathri.Special.GammaInc.Top
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.Special.GammaInc FloatLib.Numerics

/-- The derivative of `log P` (`c = false`) or `log Q` (`c = true`) in `log x`. -/
noncomputable def slp (c : Bool) (a x : ℝ) : ℝ := (if c then -1 else 1) * (x * dens a x) / pqR c a x

theorem pqR_pos (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < pqR c a x := by
  cases c
  · exact igamma_pos ha hx
  · exact igammac_pos ha hx.le

theorem pqR_deriv (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : HasDerivAt (pqR c a) ((if c then -1 else 1) * dens a x) x := by
  have h := hasDerivAt_igamma_right ha hx
  cases c
  · exact h.congr_deriv (by simp [dens])
  · exact (h.const_sub 1).congr_deriv (by simp [dens])

/-- **The flow.** -/
theorem flow (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : LFlow a x (fun t => Real.log (pqR c a (x * Real.exp t))) fun t => slp c a (x * Real.exp t) := by
  have X : ∀ t, 0 < x * Real.exp t := fun t => mul_pos hx (Real.exp_pos t)
  have dX : ∀ t, HasDerivAt (fun t => x * Real.exp t) (x * Real.exp t) t := fun t => (Real.hasDerivAt_exp t).const_mul x
  refine ⟨hx, fun t => ?_, fun t => ?_, ?_⟩
  · have h := HasDerivAt.log ((pqR_deriv c ha (X t)).comp t (dX t)) (by exact (pqR_pos c ha (X t)).ne')
    refine h.congr_deriv ?_
    simp only [Function.comp]
    unfold slp; ring
  · have h1 := (hasDerivAt_xdens (a := a) (X t)).comp t (dX t)
    have h2 := (pqR_deriv c ha (X t)).comp t (dX t)
    have P := (pqR_pos c ha (X t)).ne'
    have h := (h1.const_mul (if c = true then (-1 : ℝ) else 1)).div h2 P
    refine h.congr_deriv ?_
    simp only [Function.comp]
    unfold slp
    generalize x * Real.exp t = y at *
    field_simp
  · cases c
    · exact .inl fun t => div_pos (by simpa using mul_pos (X t) (dens_pos ha (X t))) (pqR_pos _ ha (X t))
    · exact .inr fun t => div_neg_of_neg_of_pos (by simpa using mul_pos (X t) (dens_pos ha (X t))) (pqR_pos _ ha (X t))

theorem slp_ne (c : Bool) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : slp c a x ≠ 0 := by
  have := (flow c ha hx).sg
  rcases this with h | h <;> have := h 0 <;> simp only [Real.exp_zero, mul_one] at this
  exacts [this.ne', this.ne]

/-- The point `X` where `P` or `Q` is `v`, from `x`. -/
theorem flow_root (c : Bool) {a x X v : ℝ} (ha : 0 < a) (hx : 0 < x) (hX : 0 < X) (h : pqR c a X = v) :
    Real.log (pqR c a (x * Real.exp (Real.log (X / x)))) = Real.log (pqR c a (x * Real.exp 0)) + Real.log (v / pqR c a x) ∧ x * Real.exp (Real.log (X / x)) = X := by
  have e : x * Real.exp (Real.log (X / x)) = X := by rw [Real.exp_log (div_pos hX hx)]; field_simp
  refine ⟨?_, e⟩
  rw [e, h, Real.exp_zero, mul_one, Real.log_div (by rw [← h]; exact (pqR_pos c ha hX).ne') (pqR_pos c ha hx).ne']; ring

end Mathri.Special.GammaIncInv
