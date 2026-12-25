/-
The fast path of `mathri_rsqrt_cr` on reals (`CR/Fast.lean`). With `a = √X`, `s = a(1 + α)`,
`t = (1 + β)/X`, `p = s·t·(1 + γ)`, all three errors below `U ≈ 2^-53`:

    θ = (s² - X)·t/2 + (t·X - 1) = α + β + αβ + (1 + β)α²/2
    s·t - s·t·θ = (1/a)·(1 - (1 + β)α²/2 - …)

so `p + tl`, `tl = (s·t - p) - p·q`, `q ≈ θ`, is within `13·U²` of `1/a`, relatively (`fast_norm`), and
`tl` is below `3.2·U`. `sqrt_resid` and `div_resid`: the residuals `s² - X` and `t·X - 1` of a
rounded root and a rounded reciprocal are binary64 values.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The error, relative to the result -/

/-- The bound of one relative error: `2^-53`, with room for the subnormal term. -/
noncomputable def U : ℝ := 1001 / 1000 / 2 ^ 53

/-- One rounding of `z ≥ 2^-1000`, as a relative error. -/
theorem rn_rel {z : ℝ} (hz : (2 : ℝ) ^ (-1000 : ℤ) ≤ z) :
    ∃ δ, Model.roundAt fmt z = z * (1 + δ) ∧ |δ| ≤ U := by
  have hz0 : 0 < z := (two_zpow_pos _).trans_le hz
  refine ⟨(Model.roundAt fmt z - z) / z, by field_simp; ring, ?_⟩
  rw [abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
  have h := roundAt_err z
  rw [abs_of_pos hz0, u_val] at h
  have h1 : η ≤ 1 / 2 ^ 70 * 2 ^ (-1000 : ℤ) := by norm_num [η]
  have h2 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 70)
  have h3 : (1 / 2 ^ 53 + 1 / 2 ^ 70 : ℝ) ≤ U := by norm_num [U]
  have h4 := mul_le_mul_of_nonneg_right h3 hz0.le
  linarith only [h, h1, h2, h4]

/-- **The corrected product.** `P`, `q`, `T` are `p·a`, `q`, `tl·a`. -/
theorem fast_norm {α β γ q P T : ℝ} (hα : |α| ≤ U) (hβ : |β| ≤ U) (hγ : |γ| ≤ U)
    (hP : P = (1 + α) * (1 + β) * (1 + γ))
    (hq : |q - (α + β + α * β + (1 + β) * (α ^ 2 / 2))| ≤
      1 / 2 ^ 53 * |α + β + α * β + (1 + β) * (α ^ 2 / 2)| + 1 / 2 ^ 200)
    (hT : |T - ((1 + α) * (1 + β) - P - P * q)| ≤
      1 / 2 ^ 53 * |(1 + α) * (1 + β) - P - P * q| + 1 / 2 ^ 200) :
    |P + T - 1| ≤ 1 / 2 ^ 101 ∧ |T| ≤ 32 / 10 / 2 ^ 53 ∧ |P - 1| ≤ 32 / 10 / 2 ^ 53 := by
  have hU : (0 : ℝ) ≤ U := by norm_num [U]
  have m1 : |α * β| ≤ U * U := by rw [abs_mul]; exact mul_le_mul hα hβ (abs_nonneg _) hU
  have m2 : |α ^ 2| ≤ U * U := by
    rw [sq, abs_mul]; exact mul_le_mul hα hα (abs_nonneg _) hU
  have m3 : |(1 + β) * (α ^ 2 / 2)| ≤ U * U := by
    rw [abs_mul, abs_div, abs_two]
    have : |1 + β| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_one]
      have : U ≤ 1 := by norm_num [U]
      linarith only [hβ, this]
    have := mul_le_mul this (div_le_div_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by norm_num)
    linarith only [this]
  -- `P = 1 + α + β + γ + …`
  obtain ⟨σ, hσ, hσb⟩ : ∃ σ, (1 + α) * (1 + β) = 1 + σ ∧ |σ| ≤ 2001 / 1000 * U := by
    refine ⟨α + β + α * β, by ring, ?_⟩
    refine (abs_add_three _ _ _).trans ?_
    have : U * U ≤ 1 / 1000 * U := by norm_num [U]
    linarith only [hα, hβ, m1, this]
  have hPs : P - 1 = σ + γ + σ * γ := by rw [hP, hσ]; ring
  have m4 : |σ * γ| ≤ 1 / 1000 * U := by
    rw [abs_mul]
    refine (mul_le_mul hσb hγ (abs_nonneg _) (by positivity)).trans ?_
    norm_num [U]
  have hP1 : |P - 1| ≤ 3002 / 1000 * U := by
    rw [hPs]; refine (abs_add_three _ _ _).trans ?_; linarith only [hσb, hγ, m4]
  have hP2 : |P| ≤ 2 := by
    have := abs_add_le (P - 1) 1
    rw [sub_add_cancel, abs_one] at this
    have h1 : 3002 / 1000 * U ≤ 1 := by norm_num [U]
    linarith only [this, hP1, h1]
  -- `θ`
  set θ := α + β + α * β + (1 + β) * (α ^ 2 / 2) with hθ
  have hθb : |θ| ≤ 2002 / 1000 * U := by
    have e : θ = σ + (1 + β) * (α ^ 2 / 2) := by linear_combination hσ
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : U * U ≤ 1 / 1000 * U := by norm_num [U]
    linarith only [hσb, m3, this]
  have hqb : |q| ≤ 2003 / 1000 * U := by
    have := abs_sub_abs_le_abs_sub q θ
    have h2 : 1 / 2 ^ 53 * (2002 / 1000 * U) + 1 / 2 ^ 200 ≤ 1 / 1000 * U := by norm_num [U]
    have h3 := mul_le_mul_of_nonneg_left hθb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, hq, h2, h3, hθb]
  have m5 : |(P - 1) * q| ≤ 3002 / 1000 * U * (2003 / 1000 * U) := by
    rw [abs_mul]; exact mul_le_mul hP1 hqb (abs_nonneg _) (by positivity)
  -- the argument of the last rounding
  have hz : |(1 + α) * (1 + β) - P - P * q| ≤ 31 / 10 * U := by
    have e : (1 + α) * (1 + β) - P - P * q = -γ - σ * γ - (P - 1) * q - q := by
      rw [hσ]; linear_combination -hPs
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_))
    rw [abs_neg]
    have : 3002 / 1000 * U * (2003 / 1000 * U) ≤ 1 / 1000 * U := by norm_num [U]
    linarith only [hγ, m4, m5, hqb, this, hU]
  have hr : 1 / 2 ^ 53 * |(1 + α) * (1 + β) - P - P * q| + 1 / 2 ^ 200 ≤ 32 / 10 * (U * U) := by
    have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h2 : 1 / 2 ^ 53 * (31 / 10 * U) + 1 / 2 ^ 200 ≤ 32 / 10 * (U * U) := by norm_num [U]
    linarith only [this, h2]
  refine ⟨?_, ?_, hP1.trans (by norm_num [U])⟩
  · have e : P + T - 1 = (T - ((1 + α) * (1 + β) - P - P * q)) - (q - θ) - (P - 1) * q -
        (1 + β) * (α ^ 2 / 2) := by rw [hθ]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_))
    have h3 := mul_le_mul_of_nonneg_left hθb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have h4 : 32 / 10 * (U * U) + (1 / 2 ^ 53 * (2002 / 1000 * U) + 1 / 2 ^ 200) +
        3002 / 1000 * U * (2003 / 1000 * U) + U * U ≤ 1 / 2 ^ 101 := by norm_num [U]
    linarith only [hT, hr, hq, h3, m5, m3, h4]
  · have := abs_sub_abs_le_abs_sub T ((1 + α) * (1 + β) - P - P * q)
    have h2 : 31 / 10 * U + 32 / 10 * (U * U) ≤ 32 / 10 / 2 ^ 53 := by norm_num [U]
    linarith only [this, hT, hr, hz, h2]

/-- **The corrected reciprocal**, without FMA: with `s·a⁻¹ = 1 + α` and `P = p·a`, the residuals
`G ≈ (s² - X)·t/2` and `D ≈ s·p - 1` give `T ≈ P·(G - D)`; `g`, `d`, `z`, `T` are the computed values. -/
theorem resid_norm {α β γ P g d z T : ℝ} (hα : |α| ≤ U) (hβ : |β| ≤ U) (hγ : |γ| ≤ U)
    (hP : P = (1 + α) * (1 + β) * (1 + γ))
    (hg : |g - (α + α ^ 2 / 2) * (1 + β)| ≤ 21 / 10 * (U * U))
    (hd : |d - ((1 + α) * P - 1)| ≤ 41 / 10 * (U * U))
    (hz : |z - (g - d)| ≤ 1 / 2 ^ 53 * |g - d| + 1 / 2 ^ 200)
    (hT : |T - P * z| ≤ 1 / 2 ^ 53 * |P * z| + 1 / 2 ^ 200) :
    |P + T - 1| ≤ 1 / 2 ^ 101 ∧ |T| ≤ 32 / 10 / 2 ^ 53 ∧ |P - 1| ≤ 32 / 10 / 2 ^ 53 := by
  have hU : (0 : ℝ) ≤ U := by norm_num [U]
  have u1 : U * U ≤ 1 / 1000 * U := by norm_num [U]
  have pm' : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  -- `P = 1 + π`
  obtain ⟨π, hπ⟩ : ∃ π, P = 1 + π := ⟨P - 1, by ring⟩
  have mαβ := pm' hα hβ
  have hs : |α + β + α * β| ≤ 2001 / 1000 * U :=
    (abs_add_three _ _ _).trans (by linarith only [hα, hβ, mαβ, u1, hU])
  have hπb : |π| ≤ 3004 / 1000 * U := by
    have e : π = (α + β + α * β) + γ + (α + β + α * β) * γ := by linear_combination hP - hπ
    rw [e]
    have := pm' hs hγ
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hs, hγ, this, u1, hU]
  have mαα := pm' hα hα
  have mαπ := pm' hα hπb
  have mππ := pm' hπb hπb
  -- `κ = α²/2 + β(α + α²/2) - απ`
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = α * α / 2 + β * (α + α * α / 2) - α * π := ⟨_, rfl⟩
  have hκb : |κ| ≤ 46 / 10 * (U * U) := by
    have h1 : |α + α * α / 2| ≤ 1001 / 1000 * U := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two]; linarith only [hα, mαα, u1, hU]
    have h2 := pm' hβ h1
    rw [hκ]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_div, abs_two]
    have := mul_nonneg hU hU
    linarith only [mαα, h2, mαπ, this, hU]
  have e1 : (α + α ^ 2 / 2) * (1 + β) - ((1 + α) * P - 1) = -π + κ := by rw [hκ, hπ]; ring
  -- `g - d` and `z`
  have h1 : |(g - d) - (-π + κ)| ≤ 62 / 10 * (U * U) := by
    rw [← e1, show g - d - ((α + α ^ 2 / 2) * (1 + β) - ((1 + α) * P - 1)) =
      (g - (α + α ^ 2 / 2) * (1 + β)) - (d - ((1 + α) * P - 1)) by ring]
    refine (abs_sub _ _).trans ?_; linarith only [hg, hd, hU]
  have h2 : |g - d| ≤ 302 / 100 * U := by
    have a := abs_add_le (g - d - (-π + κ)) (-π + κ)
    rw [sub_add_cancel] at a
    have b := abs_add_le (-π) κ
    rw [abs_neg] at b
    have := mul_nonneg hU hU
    linarith only [a, b, h1, hκb, hπb, u1, hU]
  have hzz : |z - (-π + κ)| ≤ 93 / 10 * (U * U) := by
    have a := abs_sub_le z (g - d) (-π + κ)
    have b := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have c : 1 / 2 ^ 53 * (302 / 100 * U) + 1 / 2 ^ 200 ≤ 31 / 10 * (U * U) := by norm_num [U]
    linarith only [a, b, c, hz, h1, hU]
  have hzb : |z| ≤ 303 / 100 * U := by
    have a := abs_add_le (z - (-π + κ)) (-π + κ)
    rw [sub_add_cancel] at a
    have b := abs_add_le (-π) κ
    rw [abs_neg] at b
    have := mul_nonneg hU hU
    linarith only [a, b, hzz, hκb, hπb, u1, hU]
  -- `P·z` and `T`
  have mπz := pm' hπb hzb
  have hPz : |P * z| ≤ 304 / 100 * U := by
    rw [hπ, show (1 + π) * z = z + π * z by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hzb, mπz, u1, mul_nonneg hU hU, hU]
  have hr : 1 / 2 ^ 53 * |P * z| + 1 / 2 ^ 200 ≤ 31 / 10 * (U * U) := by
    have b := mul_le_mul_of_nonneg_left hPz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have c : 1 / 2 ^ 53 * (304 / 100 * U) + 1 / 2 ^ 200 ≤ 31 / 10 * (U * U) := by norm_num [U]
    linarith only [b, c, hU]
  refine ⟨?_, ?_, ?_⟩
  · have e : P + T - 1 = (T - P * z) + (z - (-π + κ)) + κ + π * z := by rw [hπ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add_left ((abs_add_three _ _ _)) _).trans ?_)
    have c : (31 / 10 + 93 / 10 + 46 / 10 + 911 / 100) * (U * U) ≤ 1 / 2 ^ 101 := by norm_num [U]
    linarith only [hT, hr, hzz, hκb, mπz, c, mul_nonneg hU hU, hU]
  · have a := abs_add_le (T - P * z) (P * z)
    rw [sub_add_cancel] at a
    have c : 304 / 100 * U + 31 / 10 * (U * U) ≤ 32 / 10 / 2 ^ 53 := by norm_num [U]
    linarith only [a, hT, hr, hPz, c, hU]
  · rw [hπ, add_sub_cancel_left]
    exact hπb.trans (by norm_num [U])

/-! ## Exact residuals -/

/-- **The residual of a rounded root** `s = RN(√X)`: `s² - X` is a binary64 value. -/
theorem sqrt_resid {X : ℝ} (hX : OnGrid X) (h1 : (2 : ℝ) ^ (-960 : ℤ) ≤ X) :
    OnGrid (Model.roundAt fmt (Real.sqrt X) * Model.roundAt fmt (Real.sqrt X) - X) := by
  have hX0 : 0 < X := (two_zpow_pos _).trans_le h1
  have ha0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  have haX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
  have ha1 : (2 : ℝ) ^ (-480 : ℤ) ≤ Real.sqrt X := by
    rw [Real.le_sqrt (two_zpow_pos _).le hX0.le, sq, ← zpow_add₀ (by norm_num)]; exact h1
  generalize Real.sqrt X = a at ha0 haX ha1
  obtain ⟨E, e1, e2⟩ := exists_binade ha0.ne'
  rw [abs_of_pos ha0] at e1 e2
  have hE : -481 < E := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (ha1.trans_lt e2); omega
  obtain ⟨hd, n, hn⟩ := round_near a E (by omega) (by rwa [abs_of_pos ha0]) (by rwa [abs_of_pos ha0])
  generalize Model.roundAt fmt a = s at hd hn
  have hg := two_zpow_pos (E - 52)
  have g1 : (2 : ℝ) ^ (E - 53) = 2 ^ (E - 52) / 2 := by
    rw [show E - 52 = E - 53 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have g2 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have g3 : (2 : ℝ) ^ (2 * E - 104) = 2 ^ (E - 52) * 2 ^ (E - 52) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  obtain ⟨k, hk⟩ := exists_int_of_le hX (2 * E) (by
    rw [abs_of_pos hX0, ← haX, show 2 * E = E + E by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul e1 e1 (two_zpow_pos _).le ha0.le)
  have hk' : X = ((k * 2 ^ 52 : ℤ) : ℝ) * 2 ^ (2 * E - 104) := by
    rw [hk, show 2 * E - 52 = 52 + (2 * E - 104) by ring, zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring
  have hM : s * s - X = ((n * n - k * 2 ^ 52 : ℤ) : ℝ) * 2 ^ (2 * E - 104) := by
    rw [Int.cast_sub, sub_mul, ← hk', g3, hn]; push_cast; ring
  rw [hM]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  -- `|s² - a²| ≤ (g/2)(2a + g/2) < (2^53 + 1/4)·g²`
  have hd' := abs_le.1 hd
  have hb : |s * s - X| ≤ (2 ^ 53 + 1 / 4) * 2 ^ (2 * E - 104) := by
    rw [← haX, show s * s - a * a = (s - a) * (s + a) by ring, abs_mul, g3]
    rw [g1] at hd hd'
    rw [g2] at e2
    have h5 : |s + a| ≤ (2 ^ 54 + 1 / 2) * 2 ^ (E - 52) := by
      rw [abs_le]; constructor <;> linarith only [hd'.1, hd'.2, e2, ha0, hg]
    refine (mul_le_mul hd h5 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  rw [hM, abs_mul, abs_of_pos (two_zpow_pos _)] at hb
  have h6 := le_of_mul_le_mul_right hb (two_zpow_pos _)
  have h7 : |((n * n - k * 2 ^ 52 : ℤ) : ℝ)| < ((2 ^ 53 + 1 : ℤ) : ℝ) := by
    push_cast at h6 ⊢; linarith only [h6]
  rw [← Int.cast_abs] at h7
  have h8 : |n * n - k * 2 ^ 52| < 2 ^ 53 + 1 := by exact_mod_cast h7
  omega

/-- **The residual of a rounded reciprocal** `t = RN(1/X)`: `t·X - 1` is a binary64 value. -/
theorem div_resid {X : ℝ} (hX : OnGrid X) (hX0 : 0 < X) (h2 : X ≤ 2 ^ (1000 : ℤ)) :
    OnGrid (Model.roundAt fmt (1 / X) * X - 1) := by
  have hv0 : 0 < 1 / X := by positivity
  have hvX : 1 / X * X = 1 := by field_simp
  have hv1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / X := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  obtain ⟨F, f1, f2⟩ := exists_binade hX0.ne'
  rw [abs_of_pos hX0] at f1 f2
  generalize 1 / X = v at hv0 hvX hv1
  obtain ⟨G, g1, g2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at g1 g2
  have hG : -1001 < G := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hv1.trans_lt g2); omega
  obtain ⟨hd, n, hn⟩ := round_near v G (by omega) (by rwa [abs_of_pos hv0]) (by rwa [abs_of_pos hv0])
  generalize Model.roundAt fmt v = t at hd hn
  obtain ⟨k, hk⟩ := exists_int_of_le hX F (by rwa [abs_of_pos hX0])
  have hFG : G + F ≤ 0 := by
    have : (2 : ℝ) ^ (G + F) ≤ 2 ^ (0 : ℤ) := by
      rw [zpow_add₀ (by norm_num), zpow_zero, ← hvX]
      exact mul_le_mul g1 f1 (two_zpow_pos _).le hv0.le
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  have hFG2 : -2 < G + F := by
    have : (2 : ℝ) ^ (0 : ℤ) < 2 ^ (G + 1 + (F + 1)) := by
      rw [zpow_add₀ (by norm_num) (G + 1), zpow_zero, ← hvX]
      exact mul_lt_mul g2 f2.le hX0 (two_zpow_pos _).le
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have h1 : (1 : ℝ) = ((2 ^ (104 - (G + F)).toNat : ℤ) : ℝ) * 2 ^ (G + F - 104) := by
    push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
    rw [show 104 - (G + F) + (G + F - 104) = 0 by ring, zpow_zero]
  have hM : t * X - 1 = ((n * k - 2 ^ (104 - (G + F)).toNat : ℤ) : ℝ) * 2 ^ (G + F - 104) := by
    rw [Int.cast_sub, sub_mul, ← h1, hn, hk]; push_cast
    rw [show G + F - 104 = (G - 52) + (F - 52) by ring, zpow_add₀ (by norm_num)]; ring
  have hb : |t * X - 1| ≤ 2 ^ 52 * 2 ^ (G + F - 104) := by
    rw [← hvX, ← sub_mul, abs_mul, abs_of_pos hX0]
    refine (mul_le_mul hd f2.le hX0.le (two_zpow_pos _).le).trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rw [hM]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  rw [hM, abs_mul, abs_of_pos (two_zpow_pos _)] at hb
  have h6 := le_of_mul_le_mul_right hb (two_zpow_pos _)
  rw [← Int.cast_abs] at h6
  have h7 : |n * k - 2 ^ (104 - (G + F)).toNat| ≤ 2 ^ 52 := by exact_mod_cast h6
  omega

end Mathri.Rsqrt.F64
