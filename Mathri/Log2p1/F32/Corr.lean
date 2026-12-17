/-
The error of the main arm of the binary32 `log2p1` programs, on real numbers.

`log2 (1 + x) = log2 vh + log2 (1 + γ)` with `γ = (1 + x - vh)/vh`. The program adds to the kernel
`K ≈ log2 vh` the correction `q = c·(t1 + c·t2)`, `c ≈ γ`, `t1 ≈ 1/log 2`, `t2 ≈ -1/(2 log 2)`,
every operation rounded in some mode (within `2u·|z| + 2η`, `Mathri.F64.roundAtM_err`):

* `corr_err`: `q` against `log2 (1 + γ)`, for `|γ| ≤ Γ ≤ 2^-22` and `|c - γ| ≤ δ`;
* `assemble`: the rounded sum `y ≈ K + q` against `log2 (1 + x)`, relative to it, when the
  kernel is within `eK·|log2 vh| + 16η` of `log2 vh` and the correction is small.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err
import Mathri.Log2p1.Real

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num

private theorem η_nn : 0 ≤ η := by positivity

/-- **The correction** `q = rnd(c·rnd(t1 + rnd(c·t2)))` against `log2 (1 + γ)`. -/
theorem corr_err {γ c t1 t2 r1 r2 q Γ δ : ℝ}
    (hΓ : |γ| ≤ Γ) (hΓ1 : Γ ≤ 1 / 2 ^ 22) (hδ : |c - γ| ≤ δ) (hδ1 : δ ≤ 1 / 2 ^ 51)
    (ht1 : |t1 - 1 / Real.log 2| ≤ 1 / 2 ^ 53) (ht2 : |t2 + 1 / Real.log 2 / 2| ≤ 1 / 2 ^ 54)
    (hr1 : |r1 - c * t2| ≤ 2 * u * |c * t2| + 2 * η)
    (hr2 : |r2 - (t1 + r1)| ≤ 2 * u * |t1 + r1| + 2 * η)
    (hq : |q - c * r2| ≤ 2 * u * |c * r2| + 2 * η) :
    |q - Real.logb 2 (1 + γ)| ≤
      7 / 2 * Γ / 2 ^ 52 + 3 / 2 * δ + Γ ^ 3 / 2 + 2 * Γ ^ 4 + 8 * η := by
  obtain ⟨hl1, hl2⟩ := lam_bounds
  set lm := 1 / Real.log 2 with hlm
  rw [two_u] at hr1 hr2 hq
  have hη0 := η_nn
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hΓ0 : 0 ≤ Γ := (abs_nonneg _).trans hΓ
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hc : |c| ≤ Γ + δ := by have := abs_sub_abs_le_abs_sub c γ; linarith only [this, hΓ, hδ]
  have ht2b : |t2| ≤ 0.7214 := by
    obtain ⟨a, b⟩ := abs_le.1 ht2
    rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  have ht1b : |t1| ≤ 1.4428 := by
    obtain ⟨a, b⟩ := abs_le.1 ht1
    rw [abs_le]; constructor <;> linarith only [a, b, hl1, hl2]
  -- `r1 ≈ c·t2`
  have hct2 : |c * t2| ≤ (Γ + δ) * 0.7214 := pm hc ht2b
  have hE1 : |r1 - c * t2| ≤ 1 / 2 ^ 52 * ((Γ + δ) * 0.7214) + 2 * η := by
    have := mul_le_mul_of_nonneg_left hct2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hr1, this]
  have hr1b : |r1| ≤ 1 / 2 ^ 20 := by
    have := abs_le_of_sub hE1
    linarith only [this, hct2, hΓ1, hδ1, hη1, hΓ0, hδ0]
  -- `r2 ≈ t1 + c·t2`
  have ht1r1 : |t1 + r1| ≤ 1.4428 + 1 / 2 ^ 20 := (abs_add_le _ _).trans (add_le_add ht1b hr1b)
  have hE2 : |r2 - (t1 + c * t2)| ≤ 1 / 2 ^ 52 * 1.4429 + 4 * η := by
    have e : r2 - (t1 + c * t2) = (r2 - (t1 + r1)) + (r1 - c * t2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := mul_le_mul_of_nonneg_left ht1r1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hr2, this, hE1, hΓ1, hδ1, hΓ0, hδ0]
  have ht1ct2 : |t1 + c * t2| ≤ 1.4428 + 1 / 2 ^ 20 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [ht1b, hct2, hΓ1, hδ1, hΓ0, hδ0]
  have hr2b : |r2| ≤ 1.4431 := by
    have := abs_le_of_sub hE2
    linarith only [this, ht1ct2, hη1]
  -- `q ≈ c·r2`
  have hcr2 : |c * r2| ≤ (Γ + δ) * 1.4431 := pm hc hr2b
  have hE3 : |q - c * r2| ≤ 1 / 2 ^ 52 * ((Γ + δ) * 1.4431) + 2 * η := by
    have := mul_le_mul_of_nonneg_left hcr2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [hq, this]
  -- `c·r2 ≈ γ·(t1 + γ·t2)`
  have hP : |c * r2 - γ * (t1 + γ * t2)| ≤
      δ * 1.4431 + Γ * (1 / 2 ^ 52 * 1.4429 + 4 * η) + Γ * δ * 0.7214 := by
    have e : c * r2 - γ * (t1 + γ * t2) =
        (c - γ) * r2 + γ * (r2 - (t1 + c * t2)) + γ * (c - γ) * t2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · exact pm hδ hr2b
    · exact pm hΓ hE2
    · exact pm (pm hΓ hδ) ht2b
  -- `γ·(t1 + γ·t2) ≈ lm·(γ - γ²/2)`
  have hT : |γ * (t1 + γ * t2) - lm * (γ - γ ^ 2 / 2)| ≤ Γ * (1 / 2 ^ 53) + Γ ^ 2 * (1 / 2 ^ 54) := by
    have e : γ * (t1 + γ * t2) - lm * (γ - γ ^ 2 / 2) = γ * (t1 - lm) + γ ^ 2 * (t2 + lm / 2) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (pm hΓ ht1) (pm ?_ ht2))
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hΓ 2
  -- the series
  have hΓl : |γ| < 1 := by linarith only [hΓ, hΓ1]
  have hS := log_one_add_taylor2 hΓl
  have h3 : |γ| ^ 3 ≤ Γ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hΓ 3
  have h4 : |γ| ^ 4 / (1 - |γ|) ≤ Γ ^ 4 * (1 + 1 / 2 ^ 21) := by
    have h4' : |γ| ^ 4 ≤ Γ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hΓ 4
    have hd : 1 - 1 / 2 ^ 22 ≤ 1 - |γ| := by linarith only [hΓ, hΓ1]
    rw [div_le_iff₀ (by linarith only [hd])]
    have hΓ4 : 0 ≤ Γ ^ 4 := by positivity
    nlinarith only [h4', hd, hΓ4]
  have hL : |Real.logb 2 (1 + γ) - lm * (γ - γ ^ 2 / 2)| ≤ 1.4428 * (Γ ^ 3 / 3 + Γ ^ 4 * (1 + 1 / 2 ^ 21)) := by
    have e : Real.logb 2 (1 + γ) - lm * (γ - γ ^ 2 / 2) =
        lm * (Real.log (1 + γ) - (γ - γ ^ 2 / 2)) := by
      rw [hlm, Real.logb]; ring
    rw [e, abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < lm)]
    have hpos : 0 ≤ |Real.log (1 + γ) - (γ - γ ^ 2 / 2)| := abs_nonneg _
    have hb : |Real.log (1 + γ) - (γ - γ ^ 2 / 2)| ≤ Γ ^ 3 / 3 + Γ ^ 4 * (1 + 1 / 2 ^ 21) := by
      linarith only [hS, h3, h4]
    exact mul_le_mul (hl2.trans (by norm_num)) hb hpos (by norm_num)
  -- the sum
  have hΓ2 : Γ ^ 2 * (1 / 2 ^ 54) ≤ Γ * (1 / 2 ^ 76) := by
    have : Γ ^ 2 ≤ Γ * (1 / 2 ^ 22) := by rw [sq]; exact mul_le_mul_of_nonneg_left hΓ1 hΓ0
    nlinarith only [this]
  have hΓη : Γ * (4 * η) ≤ 4 * η := by nlinarith only [hΓ1, hΓ0, hη0]
  have hΓδ : Γ * δ * 0.7214 ≤ δ * (1 / 2 ^ 22) := by nlinarith only [hΓ1, hδ0, hΓ0]
  have e : q - Real.logb 2 (1 + γ) = (q - c * r2) + (c * r2 - γ * (t1 + γ * t2)) +
      (γ * (t1 + γ * t2) - lm * (γ - γ ^ 2 / 2)) - (Real.logb 2 (1 + γ) - lm * (γ - γ ^ 2 / 2)) := by
    ring
  rw [e]
  have habs := abs_add4 (q - c * r2) (c * r2 - γ * (t1 + γ * t2))
    (γ * (t1 + γ * t2) - lm * (γ - γ ^ 2 / 2)) (-(Real.logb 2 (1 + γ) - lm * (γ - γ ^ 2 / 2)))
  rw [abs_neg, ← sub_eq_add_neg] at habs
  refine habs.trans ?_
  have hΓ4 : 0 ≤ Γ ^ 4 := by positivity
  have hΓ3 : 0 ≤ Γ ^ 3 := by positivity
  linarith only [hE3, hP, hT, hL, hΓ2, hΓη, hΓδ, hΓ0, hδ0, hη0, hΓ4, hΓ3, hδ1]

/-- **The main arm**: the kernel within `eK·|log2 vh| + 16η` of `Lh = log2 vh`, the correction
within `Eq` of `g = log2 (1 + γ)`, and the last addition rounded, relative to `L = Lh + g`. -/
theorem assemble {L Lh g K q y eK Eq : ℝ} (hL : L = Lh + g)
    (hK : |K - Lh| ≤ eK * |Lh| + 16 * η) (heK : 0 ≤ eK) (heK1 : eK ≤ 1 / 2 ^ 20)
    (hq : |q - g| ≤ Eq) (hEq : Eq ≤ |L| / 2 ^ 55) (hg : |g| ≤ |L| / 2 ^ 9)
    (hη : η ≤ |L| / 2 ^ 900) (hy : |y - (K + q)| ≤ 2 * u * |K + q| + 2 * η) :
    |y - L| ≤ (eK * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) * |L| := by
  rw [two_u] at hy
  have hA := abs_nonneg L
  have hLh : |Lh| ≤ |L| * (1 + 1 / 2 ^ 9) := by
    have : Lh = L - g := by rw [hL]; ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith only [hg]
  have hP : eK * |Lh| ≤ eK * (|L| * (1 + 1 / 2 ^ 9)) := mul_le_mul_of_nonneg_left hLh heK
  have hP1 : eK * |L| ≤ |L| / 2 ^ 20 := by nlinarith only [heK1, hA]
  have hD : |K + q - L| ≤ eK * (|L| * (1 + 1 / 2 ^ 9)) + 16 * η + Eq := by
    have e : K + q - L = (K - Lh) + (q - g) := by rw [hL]; ring
    rw [e]
    have := add_le_add hK hq
    exact (abs_add_le _ _).trans (this.trans (by gcongr))
  have hKq : |K + q| ≤ |L| + (eK * (|L| * (1 + 1 / 2 ^ 9)) + 16 * η + Eq) := by
    have := abs_le_of_sub hD; linarith only [this]
  have e : y - L = (y - (K + q)) + (K + q - L) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hKq (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  have e2 : eK * (|L| * (1 + 1 / 2 ^ 9)) = eK * |L| * (1 + 1 / 2 ^ 9) := by ring
  rw [e2] at h1 hD
  have e3 : (eK * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) * |L| =
      eK * |L| * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52 * |L| := by ring
  rw [e3]
  linarith only [hy, h1, hD, hP1, hEq, hη, hA]

end Mathri.Log2p1
