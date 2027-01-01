/-
The fast path of `mathri_rsqrt_cr` on reals in any rounding mode, as `CR/FastReal.lean` in round-to-nearest: every
relative error is up to `V = 2^-52`, and the residual `s² - X` of the root, which need not be a binary64, is
rounded once (`fast_normM`); `wide_norm` is the same for the kernel of the SPMD versions. `div_residM`: the residual `t·X - 1` of the reciprocal still is one.
-/
module

public import Mathri.F64.Mode
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeNear

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The bound of one relative error in any mode. -/
noncomputable def V : ℝ := 1 / 2 ^ 52

/-- One rounding of `z ≥ 2^-1022`, as a relative error. -/
theorem rm_rel (m : Mode) {z : ℝ} (hz : (2 : ℝ) ^ (-1022 : ℤ) ≤ z) :
    ∃ δ, Model.roundAt fmt z m = z * (1 + δ) ∧ |δ| ≤ V := by
  have hz0 : 0 < z := (two_zpow_pos _).trans_le hz
  refine ⟨(Model.roundAt fmt z m - z) / z, by field_simp; ring, ?_⟩
  rw [abs_div, abs_of_pos hz0, div_le_iff₀ hz0]
  have h := roundAtM_relErr m (z := z) (by rwa [abs_of_pos hz0])
  rwa [abs_of_pos hz0, show 2 * u = V by norm_num [u, V]] at h

/-- **The corrected product.** `P`, `q`, `T` are `p·a`, `q`, `tl·a`. -/
theorem fast_normM {α β γ q P T : ℝ} (hα : |α| ≤ V) (hβ : |β| ≤ V) (hγ : |γ| ≤ V)
    (hP : P = (1 + α) * (1 + β) * (1 + γ))
    (hq : |q - (α + β + α * β + (1 + β) * (α ^ 2 / 2))| ≤ 304 / 100 * (V * V))
    (hT : |T - ((1 + α) * (1 + β) - P - P * q)| ≤
      V * |(1 + α) * (1 + β) - P - P * q| + 1 / 2 ^ 200) :
    |P + T - 1| ≤ 1 / 2 ^ 100 ∧ |T| ≤ 32 / 10 / 2 ^ 52 ∧ |P - 1| ≤ 32 / 10 / 2 ^ 52 := by
  have hU : (0 : ℝ) ≤ V := by norm_num [V]
  have small : V * V ≤ 1 / 100000 * V := by norm_num [V]
  have VV := mul_nonneg hU hU
  have m1 : |α * β| ≤ V * V := by rw [abs_mul]; exact mul_le_mul hα hβ (abs_nonneg _) hU
  have m2 : |α ^ 2| ≤ V * V := by
    rw [sq, abs_mul]; exact mul_le_mul hα hα (abs_nonneg _) hU
  have m3 : |(1 + β) * (α ^ 2 / 2)| ≤ V * V := by
    rw [abs_mul, abs_div, abs_two]
    have : |1 + β| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_one]
      have : V ≤ 1 := by norm_num [V]
      linarith only [hβ, this]
    have := mul_le_mul this (div_le_div_of_nonneg_right m2 (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by norm_num)
    linarith only [this]
  -- `P = 1 + α + β + γ + …`
  obtain ⟨σ, hσ, hσb⟩ : ∃ σ, (1 + α) * (1 + β) = 1 + σ ∧ |σ| ≤ 2001 / 1000 * V := by
    refine ⟨α + β + α * β, by ring, ?_⟩
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hα, hβ, m1, small, hU]
  have hPs : P - 1 = σ + γ + σ * γ := by rw [hP, hσ]; ring
  have m4 : |σ * γ| ≤ 1 / 1000 * V := by
    rw [abs_mul]
    refine (mul_le_mul hσb hγ (abs_nonneg _) (by positivity)).trans ?_
    norm_num [V]
  have hP1 : |P - 1| ≤ 3002 / 1000 * V := by
    rw [hPs]; refine (abs_add_three _ _ _).trans ?_; linarith only [hσb, hγ, m4]
  -- `θ`
  set θ := α + β + α * β + (1 + β) * (α ^ 2 / 2) with hθ
  have hθb : |θ| ≤ 2002 / 1000 * V := by
    have e : θ = σ + (1 + β) * (α ^ 2 / 2) := by linear_combination hσ
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [hσb, m3, small, hU]
  have hqb : |q| ≤ 2003 / 1000 * V := by
    have := abs_sub_abs_le_abs_sub q θ
    linarith only [this, hq, small, hθb, hU]
  have m5 : |(P - 1) * q| ≤ 3002 / 1000 * V * (2003 / 1000 * V) := by
    rw [abs_mul]; exact mul_le_mul hP1 hqb (abs_nonneg _) (by positivity)
  -- the argument of the last rounding
  have hz : |(1 + α) * (1 + β) - P - P * q| ≤ 31 / 10 * V := by
    have e : (1 + α) * (1 + β) - P - P * q = -γ - σ * γ - (P - 1) * q - q := by
      rw [hσ]; linear_combination -hPs
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_))
    rw [abs_neg]
    linarith only [hγ, m4, m5, hqb, small, hU]
  have hr : V * |(1 + α) * (1 + β) - P - P * q| + 1 / 2 ^ 200 ≤ 32 / 10 * (V * V) := by
    have := mul_le_mul_of_nonneg_left hz hU
    have h2 : V * (31 / 10 * V) + 1 / 2 ^ 200 ≤ 32 / 10 * (V * V) := by norm_num [V]
    linarith only [this, h2]
  refine ⟨?_, ?_, hP1.trans (by norm_num [V])⟩
  · have e : P + T - 1 = (T - ((1 + α) * (1 + β) - P - P * q)) - (q - θ) - (P - 1) * q -
        (1 + β) * (α ^ 2 / 2) := by rw [hθ]; ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans
      ((add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_))
    have h4 : 32 / 10 * (V * V) + 304 / 100 * (V * V) +
        3002 / 1000 * V * (2003 / 1000 * V) + V * V ≤ 1 / 2 ^ 100 := by norm_num [V]
    linarith only [hT, hr, hq, m5, m3, h4]
  · have := abs_sub_abs_le_abs_sub T ((1 + α) * (1 + β) - P - P * q)
    have h2 : 31 / 10 * V + 32 / 10 * (V * V) ≤ 32 / 10 / 2 ^ 52 := by norm_num [V]
    linarith only [this, hT, hr, hz, h2]

/-- **The corrected product** of the kernel of the SPMD versions: with `P = p·a`, `d` the rounded `s·p - 1`, `e` the
rounded `d + (t·X - 1)` and `T = tl·a` for `tl = pe - p·e`, `P + T/2` is near `1`. -/
theorem wide_norm {α β γ P d e T : ℝ} (hα : |α| ≤ V) (hβ : |β| ≤ V) (hγ : |γ| ≤ V)
    (hP : P = (1 + α) * (1 + β) * (1 + γ))
    (hd : |d - ((1 + α) * P - 1)| ≤ V * |(1 + α) * P - 1| + 1 / 2 ^ 200)
    (he : |e - (d + β)| ≤ V * |d + β| + 1 / 2 ^ 200)
    (hT : |T - ((1 + α) * (1 + β) - P - P * e)| ≤
      V * |(1 + α) * (1 + β) - P - P * e| + 1 / 2 ^ 200) :
    |P + T / 2 - 1| ≤ 18 / 2 ^ 104 ∧ |T / 2| ≤ 32 / 10 / 2 ^ 52 ∧ |P - 1| ≤ 32 / 10 / 2 ^ 52 := by
  have hU : (0 : ℝ) ≤ V := by norm_num [V]
  have small : V * V ≤ 1 / 100000 * V := by norm_num [V]
  have tiny : 1 / 2 ^ 200 ≤ 1 / 1000 * (V * V) := by norm_num [V]
  have VV := mul_nonneg hU hU
  have pm' : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have mαβ := pm' hα hβ
  have hs : |α + β + α * β| ≤ 2001 / 1000 * V :=
    (abs_add_three _ _ _).trans (by linarith only [hα, hβ, mαβ, small, hU])
  -- `P = 1 + π`
  obtain ⟨π, hπ⟩ : ∃ π, P = 1 + π := ⟨P - 1, by ring⟩
  have hπb : |π| ≤ 3002 / 1000 * V := by
    have e : π = (α + β + α * β) + γ + (α + β + α * β) * γ := by linear_combination hP - hπ
    rw [e]
    have := pm' hs hγ
    refine (abs_add_three _ _ _).trans ?_
    linarith only [hs, hγ, this, small, hU]
  have mαπ := pm' hα hπb
  have mππ := pm' hπb hπb
  have mπβ := pm' hπb hβ
  have mαππ := pm' hα mππ
  -- `d`, `e`
  have hD : |(1 + α) * P - 1| ≤ 4003 / 1000 * V := by
    rw [hπ, show (1 + α) * (1 + π) - 1 = α + π + α * π by ring]
    exact (abs_add_three _ _ _).trans (by linarith only [hα, hπb, mαπ, small, hU])
  have hd' : |d - ((1 + α) * P - 1)| ≤ 4004 / 1000 * (V * V) := by
    have := mul_le_mul_of_nonneg_left hD hU
    linarith only [hd, this, tiny]
  have hdβ : |d + β| ≤ 5004 / 1000 * V := by
    have a := abs_add_le (d - ((1 + α) * P - 1)) ((1 + α) * P - 1)
    rw [sub_add_cancel] at a
    linarith only [abs_add_le d β, a, hd', hD, hβ, small, hU]
  have he' : |e - ((1 + α) * P - 1 + β)| ≤ 901 / 100 * (V * V) := by
    have := mul_le_mul_of_nonneg_left hdβ hU
    have a := abs_add_le (e - (d + β)) (d - ((1 + α) * P - 1))
    rw [show e - (d + β) + (d - ((1 + α) * P - 1)) = e - ((1 + α) * P - 1 + β) by ring] at a
    linarith only [a, this, he, hd', tiny, VV]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = e - ((1 + α) * P - 1 + β) := ⟨_, rfl⟩
  rw [← hδ] at he'
  have mπδ := pm' hπb he'
  have u3 : 3002 / 1000 * V * (901 / 100 * (V * V)) ≤ 1 / 1000 * (V * V) := by norm_num [V]
  have u4 : V * (3002 / 1000 * V * (3002 / 1000 * V)) ≤ 1 / 1000 * (V * V) := by norm_num [V]
  -- the argument of the last rounding
  have hR : (1 + α) * (1 + β) - P - P * e =
      -2 * π + (α * β - 2 * (α * π) - π * π - α * (π * π) - π * β) - δ - π * δ := by
    rw [show e = (1 + α) * P - 1 + β + δ by rw [hδ]; ring, hπ]; ring
  have hκ : |α * β - 2 * (α * π) - π * π - α * (π * π) - π * β| ≤ 1903 / 100 * (V * V) := by
    have a := abs_le.1 mαβ
    have b := abs_le.1 mαπ
    have c := abs_le.1 mππ
    have d := abs_le.1 mαππ
    have f := abs_le.1 mπβ
    rw [abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, f.1, f.2, u4, VV]
  have hz : |(1 + α) * (1 + β) - P - P * e| ≤ 6005 / 1000 * V := by
    have a := abs_le.1 hπb
    have b := abs_le.1 hκ
    have c := abs_le.1 he'
    have d := abs_le.1 mπδ
    rw [hR, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, u3, small, VV]
  have hT' : |T - ((1 + α) * (1 + β) - P - P * e)| ≤ 6006 / 1000 * (V * V) := by
    have := mul_le_mul_of_nonneg_left hz hU
    linarith only [hT, this, tiny]
  have hV2 : (18 : ℝ) / 2 ^ 104 = 18 * (V * V) := by norm_num [V]
  have hV1 : (32 : ℝ) / 10 / 2 ^ 52 = 32 / 10 * V := by norm_num [V]
  have t := abs_le.1 hT'
  rw [hV2, hV1]
  refine ⟨?_, ?_, ?_⟩
  · have b := abs_le.1 hκ
    have c := abs_le.1 he'
    have d := abs_le.1 mπδ
    rw [hR] at t
    rw [hπ, abs_le]
    constructor <;> linarith only [t.1, t.2, b.1, b.2, c.1, c.2, d.1, d.2, u3, VV]
  · have z := abs_le.1 hz
    rw [abs_le]
    constructor <;> linarith only [t.1, t.2, z.1, z.2, small, hU, VV]
  · rw [hπ, add_sub_cancel_left]; linarith only [hπb, hU]

/-- **The residual of a reciprocal rounded in any mode**, `t = RM(1/X)`: `t·X - 1` is a binary64 value. -/
theorem div_residM (m : Mode) {X : ℝ} (hX : OnGrid X) (hX0 : 0 < X) (h2 : X ≤ 2 ^ (1020 : ℤ)) :
    OnGrid (Model.roundAt fmt (1 / X) m * X - 1) := by
  have hv0 : 0 < 1 / X := by positivity
  have hvX : 1 / X * X = 1 := by field_simp
  have hv1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ 1 / X := by
    rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le hX0 h2
  obtain ⟨F, f1, f2⟩ := exists_binade hX0.ne'
  rw [abs_of_pos hX0] at f1 f2
  generalize 1 / X = v at hv0 hvX hv1
  obtain ⟨G, g1, g2⟩ := exists_binade hv0.ne'
  rw [abs_of_pos hv0] at g1 g2
  have hG : -1021 < G := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (hv1.trans_lt g2); omega
  obtain ⟨hd, n, hn⟩ := round_nearM m v G (by omega) (by rwa [abs_of_pos hv0]) (by rwa [abs_of_pos hv0])
  generalize Model.roundAt fmt v m = t at hd hn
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
  have hb : |t * X - 1| ≤ 2 ^ 53 * 2 ^ (G + F - 104) := by
    rw [← hvX, ← sub_mul, abs_mul, abs_of_pos hX0]
    refine (mul_le_mul hd f2.le hX0.le (two_zpow_pos _).le).trans (le_of_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rw [hM]
  refine onGrid_of_int_le _ _ ?_ (by omega)
  rw [hM, abs_mul, abs_of_pos (two_zpow_pos _)] at hb
  have h6 := le_of_mul_le_mul_right hb (two_zpow_pos _)
  rw [← Int.cast_abs] at h6
  exact_mod_cast h6

end Mathri.Rsqrt.F64
