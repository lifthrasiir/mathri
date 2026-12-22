/-
The fit of the polynomial `P` of the magic-constant cube roots: `|P(d)^3·(mid + d)^2 - 1| ≤ ψ` on
`|d| ≤ 621/10000` from Chebyshev coefficients (`Mathri.Real.Cheb`), and from there
`|P(d)·∛(mid + d)^2 - 1| ≤ ψ` (`fit_cbrt`): `z = P·∛(mid + d)^2` has `z³ = 1 + F`.
-/
module

public import Mathri.Real.ChebBound
public import Mathri.Cbrt.Tab
public import Mathri.Real.Cbrt

@[expose] public section

namespace Mathri.Cbrt.Magic

open Mathri.Real Mathri.Real.Cheb Mathri.Cbrt

/-- The binary64 `0.7283`, exactly. -/
def midQ : ℚ := 819992902153483 / 1125899906842624

/-- The half-width of the range of `d = u - mid`. -/
def deltaQ : ℚ := 621 / 10000

/-- The values of the words of the coefficients (`0` for a word that is not finite). -/
def qsOf (ws : List ℕ) : List ℚ := ws.map fun w => (cbQ w).getD 0

/-- `F(δ·t) = P(δ·t)^3·(mid + δ·t)^2 - 1`, as a polynomial in `t`. -/
def fpoly (cs : List ℚ) : List ℚ :=
  psub (pmul (pmul (pdil deltaQ 1 cs) (pmul (pdil deltaQ 1 cs) (pdil deltaQ 1 cs)))
    (pmul [midQ, deltaQ] [midQ, deltaQ])) [1]

/-- The check of a tier: finite coefficient words, `F` in Chebyshev form `φ`, `Σ|φ_j| ≤ ψ`. -/
def certOK (ws : List ℕ) (phi : List ℚ) (psi : ℚ) : Bool :=
  ws.all (fun w => (cbQ w).isSome) && decide (chebSum phi [1] [0, 1] = fpoly (qsOf ws)) &&
    decide (sabs phi ≤ psi)

theorem pv_fpoly (cs : List ℚ) (t : ℝ) :
    pv (fpoly cs) t = pv cs (deltaQ * t) ^ 3 * (midQ + deltaQ * t) ^ 2 - 1 := by
  simp only [fpoly, Cheb.pv_psub, pv_pmul, Cheb.pv_pdil, pv]
  push_cast; ring

/-- **The fit**: `|P(d)^3·(mid + d)^2 - 1| ≤ ψ` for `|d| ≤ 621/10000`. -/
theorem fit_of_certOK {ws : List ℕ} {phi : List ℚ} {psi : ℚ} (h : certOK ws phi psi = true)
    {d : ℝ} (hd : |d| ≤ 621 / 10000) :
    |pv (qsOf ws) d ^ 3 * (midQ + d) ^ 2 - 1| ≤ (psi : ℝ) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hc⟩, hs⟩ := h
  have hδ : (0 : ℝ) < deltaQ := by norm_num [deltaQ]
  have ht : |d / deltaQ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδ, div_le_one hδ]; simpa [deltaQ] using hd
  have := cheb_bound _ _ hc ht
  rw [pv_fpoly, mul_div_cancel₀ _ hδ.ne'] at this
  refine this.trans ?_
  exact_mod_cast hs

/-- **The fit, for the cube root**: `|P(d)·∛(mid + d)^2 - 1| ≤ ψ`. -/
theorem fit_cbrt {ws : List ℕ} {phi : List ℚ} {psi : ℚ} (h : certOK ws phi psi = true)
    {d : ℝ} (hd : |d| ≤ 621 / 10000) (hpsi : (psi : ℝ) ≤ 1 / 100) :
    |pv (qsOf ws) d * Real.cbrt (midQ + d) ^ 2 - 1| ≤ (psi : ℝ) * (34 / 100) := by
  have hF := fit_of_certOK h hd
  have hpos : 0 < (midQ : ℝ) + d := by
    have := (abs_le.1 hd).1
    norm_num [midQ] at this ⊢; linarith only [this]
  have hz : (pv (qsOf ws) d * Real.cbrt (midQ + d) ^ 2) ^ 3 =
      pv (qsOf ws) d ^ 3 * (midQ + d) ^ 2 := by
    have := Real.cbrt_pow3 (midQ + d)
    calc (pv (qsOf ws) d * Real.cbrt (midQ + d) ^ 2) ^ 3
        = pv (qsOf ws) d ^ 3 * (Real.cbrt (midQ + d) ^ 3) ^ 2 := by ring
      _ = _ := by rw [this]
  set z := pv (qsOf ws) d * Real.cbrt (midQ + d) ^ 2 with hzdef
  have hps := hpsi
  have hz3 : z ^ 3 = 1 + (pv (qsOf ws) d ^ 3 * (midQ + d) ^ 2 - 1) := by rw [hz]; ring
  have hz0 : 0 < z := by
    have h3 : 0 < z ^ 3 := by
      rw [hz3]; have := (abs_le.1 hF).1; linarith only [this, hps]
    by_contra hneg
    push Not at hneg
    have : z ^ 3 ≤ 0 := by nlinarith only [hneg, sq_nonneg z]
    linarith only [this, h3]
  have hz1 : 99 / 100 ≤ z := by
    by_contra hlt
    push Not at hlt
    have h3 : 99 / 100 ≤ z ^ 3 := by
      rw [hz3]; have := (abs_le.1 hF).1; linarith only [this, hps]
    have : z ^ 3 < 99 / 100 := by nlinarith only [hlt, hz0, sq_nonneg z]
    linarith only [this, h3]
  have hfac : z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
  have hge : 297 / 100 ≤ z ^ 2 + z + 1 := by nlinarith only [hz1]
  have h1 : |z - 1| * (297 / 100) ≤ |z ^ 3 - 1| := by
    rw [hfac, abs_mul, abs_of_pos (by linarith only [hge] : (0 : ℝ) < z ^ 2 + z + 1)]
    exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have h2 : |z ^ 3 - 1| ≤ (psi : ℝ) := by
    rw [hz3]; simpa using hF
  linarith only [h1, h2, abs_nonneg (z - 1)]

end Mathri.Cbrt.Magic
