/-
The paths of the CellPoly `expm1f` besides the polynomial, in any rounding mode `m`:

* `crNegY_err`: for a negative `x`, `-em/(em + 1)` against `-E/(E + 1) = e^x - 1` (with
  `E = e^|x| - 1`), within `(ρ + 2.1·2^-52)·E/(E + 1)` when `em` is within `ρ·E` of `E` (the
  `tanh` step of `Mathri.Sinh.hcpTanhY_err`, with `E + 1` for `E + 2`);
* `crTiny`: `0 < |x| < 2^-25`, `x·(1 ± 2^-28)` (exact) lies in the cell of `|e^x - 1|` next to
  `|x|`, above it for `x > 0` and below for `x < 0`;
* `crBigNeg`: `x ≤ -18`, `-(1 - 2^-27)` and `e^x - 1` in the cell `(1 - 2^-25, 1)` of the
  magnitude.
-/
module

public import Mathri.Expm1.F32.CR.Fn
public import Mathri.F32.Directed
import Mathri.Expm1.Real
import Mathri.Sinh.F32.CR.CellPoly.Finish
import Mathri.Sinh.F32.CR.CellPoly.Tiny
import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Grid
import Mathri.F64.Mode
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Sinh FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem h1023 : (2 : ℝ) ^ 140 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 140 = 2 ^ (140 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `x/d` against `x/D` when `d` is `D ≥ 1` rounded once (as in `Mathri.Sinh`). -/
private theorem div_dev {x d D : ℝ} (hx : 0 ≤ x) (hD : 1 ≤ D)
    (hd : |d - D| ≤ 1 / 2 ^ 52 * D + 1 / 2 ^ 1074) :
    0 < d ∧ |x / d - x / D| ≤ (1 / 2 ^ 52 + 4 / 2 ^ 104) * (x / D) := by
  have hd1 := (abs_le.1 hd).1
  have hd0 : 0 < d := by linarith only [hd1, hD]
  refine ⟨hd0, ?_⟩
  have hD0 : 0 < D := by linarith only [hD]
  rw [show x / d - x / D = x / D * ((D - d) / d) by field_simp, abs_mul,
    abs_of_nonneg (div_nonneg hx hD0.le), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hx hD0.le)
  rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0, abs_sub_comm]
  linarith only [hd, hd1, hD]

/-- **The negative finish**: `-em/(em + 1)` against `-E/(E + 1)`. -/
theorem crNegY_err (m : Mode) {em : Binary64} (hem : Fin64 em) {E ρ : ℝ}
    (hE0 : 1 / 2 ^ 13 ≤ E) (hE1 : E ≤ 2 ^ 130) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2 ^ 45)
    (h : |val em - E| ≤ ρ * E) :
    Fin64 (div64M m (-em) (add64M m em (f64w wH1))) ∧
      |val (div64M m (-em) (add64M m em (f64w wH1))) - -(E / (E + 1))| ≤
        (ρ + 21 / 10 / 2 ^ 52) * (E / (E + 1)) := by
  obtain ⟨f1, v1⟩ := hcpW1
  have hn : Fin64 (-em) := neg_fin hem
  have hnv : val (-em) = -val em := val_neg hem
  set X := val em with hXdef
  have hX := abs_le.1 h
  have hρE : ρ * E ≤ E / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hE0] : (0 : ℝ) ≤ E); linarith only [this]
  have hX0 : 0 ≤ X := by linarith only [hX.1, hρE, hE0]
  have hX1 : X ≤ 2 ^ 131 := by linarith only [hX.2, hρE, hE1]
  have hr1 : |X + val (f64w wH1)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, abs_of_nonneg (by linarith only [hX0])]; exact le_trans (by linarith only [hX1]) h1023
  obtain ⟨fd, ed⟩ := addM_err m hem f1 hr1
  rw [show 2 * η = 1 / 2 ^ 1074 by norm_num, show 2 * u = 1 / 2 ^ 52 by norm_num, v1, ← hXdef,
    abs_of_nonneg (show (0 : ℝ) ≤ X + 1 by linarith only [hX0])] at ed
  set d := add64M m em (f64w wH1)
  obtain ⟨hd0, hdd⟩ := div_dev hX0 (by linarith only [hX0] : (1 : ℝ) ≤ X + 1) ed
  set V := X / (X + 1)
  have hV0 : 0 ≤ V := div_nonneg hX0 (by linarith only [hX0])
  have hXX : V ≤ 1 := (div_le_one (by linarith only [hX0])).2 (by linarith only)
  have hnd : |val (-em) / val d| = X / val d := by
    rw [hnv, abs_div, abs_neg, abs_of_nonneg hX0, abs_of_pos hd0]
  have hXd : X / val d ≤ 2 := by
    have := abs_le.1 hdd
    have h2 : (1 / 2 ^ 52 + 4 / 2 ^ 104) * V ≤ V := mul_le_of_le_one_left hV0 (by norm_num)
    linarith only [this.2, h2, hXX]
  have hr2 : |val (-em) / val d| ≤ 2 ^ (1023 : ℤ) := by
    rw [hnd]; exact le_trans (by linarith only [hXd]) h1023
  obtain ⟨fy, ey⟩ := divM_err m hn fd hd0.ne' hr2
  rw [show 2 * η = 1 / 2 ^ 1074 by norm_num, show 2 * u = 1 / 2 ^ 52 by norm_num, hnd] at ey
  refine ⟨fy, ?_⟩
  have hE0' : 0 < E := by linarith only [hE0]
  have hφ : |V - E / (E + 1)| ≤ ρ * (E / (E + 1)) := by
    have e1 : V - E / (E + 1) = (X - E) * (1 / ((X + 1) * (E + 1))) := by
      simp only [V]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((X + 1) * (E + 1)))]
    have h6 : 1 / ((X + 1) * (E + 1)) ≤ 1 / (E + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hX0, hE0']
    calc |X - E| * (1 / ((X + 1) * (E + 1))) ≤ (ρ * E) * (1 / (E + 1)) :=
          mul_le_mul h h6 (by positivity) (by positivity)
      _ = ρ * (E / (E + 1)) := by ring
  have hyq : val (-em) / val d = -(X / val d) := by rw [hnv]; ring
  have e3 : val (div64M m (-em) d) - -(E / (E + 1)) =
      (val (div64M m (-em) d) - val (-em) / val d) - ((X / val d - V) + (V - E / (E + 1))) := by
    rw [hyq]; ring
  have h7 : |val (div64M m (-em) d) - -(E / (E + 1))| ≤
      |val (div64M m (-em) d) - val (-em) / val d| + (|X / val d - V| + |V - E / (E + 1)|) := by
    rw [e3]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  have h8 : 1 / 2 ^ 52 * (X / val d) ≤ 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) := by
    have := abs_le.1 hdd
    exact mul_le_mul_of_nonneg_left (by linarith only [this.2]) (by norm_num)
  have h9 : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) ≤ (1 / 2 ^ 52 + 2 / 2 ^ 104) * V := by
    have : 1 / 2 ^ 52 * (V + (1 / 2 ^ 52 + 4 / 2 ^ 104) * V) =
      (1 / 2 ^ 52 + 1 / 2 ^ 104 + 4 / 2 ^ 156) * V := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) hV0
  have hVE : V ≤ E / (E + 1) + ρ * (E / (E + 1)) := by have := abs_le.1 hφ; linarith only [this.2]
  have hφ0 : 1 / 2 ^ 16 ≤ E / (E + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [hE0, hE1]
  have hρφ : ρ * (E / (E + 1)) ≤ E / (E + 1) / 2 ^ 45 := by
    have := mul_le_mul_of_nonneg_right hρ (by linarith only [hφ0] : (0 : ℝ) ≤ E / (E + 1))
    linarith only [this]
  have h10 : (2 / 2 ^ 52 + 6 / 2 ^ 104) * (ρ * (E / (E + 1))) ≤
      (2 / 2 ^ 52 + 6 / 2 ^ 104) * (E / (E + 1) / 2 ^ 45) :=
    mul_le_mul_of_nonneg_left hρφ (by norm_num)
  linarith only [h7, ey, hdd, hφ, h8, h9, hVE, hφ0, h10]

/-! ## The tiny inputs -/

/-- `x·(1 ± 2^-28)` is exact. -/
private theorem mul_exact (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {c : Binary64} {C : ℤ}
    (hc : Fin64 c) (hcv : val c = (C : ℝ) * 2 ^ (-28 : ℤ)) (hC : |C| ≤ 2 ^ 28 + 1)
    (hsmall : |F32.val x| < 1) :
    Fin64 (mul64M m (extM m x) c) ∧ val (mul64M m (extM m x) c) = F32.val x * val c := by
  obtain ⟨hef, hev⟩ := extM_spec m hx
  rw [← hev]
  refine mulM_exact m hef hc ?_ ?_
  · rw [hev, hcv, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
    have h1 : |(C : ℝ)| ≤ 2 ^ 28 + 1 := by exact_mod_cast hC
    have h2 : (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num
    rw [h2]
    have : |F32.val x| * (|(C : ℝ)| * (1 / 2 ^ 28)) ≤ 1 * ((2 ^ 28 + 1) * (1 / 2 ^ 28)) :=
      mul_le_mul hsmall.le (mul_le_mul_of_nonneg_right h1 (by norm_num)) (by positivity)
        (by norm_num)
    exact this.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num)
  · obtain ⟨M, e, hMe, hM, he⟩ := F32.onGrid_val hx
    rw [hev, hcv, hMe]
    refine ⟨M * C, e - 28, ?_, ?_, by omega⟩
    · push_cast; rw [zpow_sub₀ (by norm_num)]; rw [zpow_neg]; ring
    · rw [abs_mul]
      calc |M| * |C| ≤ (2 ^ 24 - 1) * (2 ^ 28 + 1) :=
            mul_le_mul (by omega) hC (abs_nonneg _) (by norm_num)
        _ < 2 ^ 53 := by norm_num

private theorem maxR_ge : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **The tiny inputs**, `0 < |x| < 2^-25`: `x·(1 + 2^-28)` for `x > 0`, `x·(1 - 2^-28)` for
`x < 0`. -/
theorem crTiny (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (h1 : |F32.val x| < 1 / 2 ^ 25) (neg : Bool) (hneg : neg = true ↔ F32.val x < 0) :
    F32.IsRound m (Real.exp (F32.val x) - 1)
      (rndM m (mul64M m (extM m x) (if neg then f64w wHDn else f64w wHUp))) := by
  set X := F32.val x
  have ha : 0 < |X| := abs_pos.2 h0
  have hXa : |X| ≤ 1 := h1.le.trans (by norm_num)
  have hL := expm1_lin hXa
  have hX2 : X ^ 2 = |X| * |X| := by rw [← sq_abs]; ring
  have hXX : |X| * |X| < |X| * (1 / 2 ^ 25) := mul_lt_mul_of_pos_left h1 ha
  have hsg : Real.exp X - 1 < 0 ↔ X < 0 := expm1_neg_iff
  -- `e^X - 1 > X`
  have hgt : X < Real.exp X - 1 := by have := Real.add_one_lt_exp h0; linarith only [this]
  cases neg
  · have hX0 : 0 < X := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact absurd (hneg.2 h) (by decide)
      · exact h
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨cf, cv⟩ := hcpWUp
    obtain ⟨yf, yv⟩ := mul_exact m hx cf (C := 2 ^ 28 + 1) (by rw [cv]; norm_num) (by norm_num)
      (by linarith only [h1])
    obtain ⟨n, g1, g2⟩ := hcp_cell_up hx h0
    have hy : |val (mul64M m (extM m x) (f64w wHUp))| = |X| * (1 + 1 / 2 ^ 28) := by
      rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 + 1 / 2 ^ 28)]
    have hF : |Real.exp X - 1| = Real.exp X - 1 := abs_of_pos (by linarith only [hgt, hX0])
    rw [abs_of_pos hX0] at hy g1 g2 hXX
    refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [yv, cv]; exact mul_ne_zero h0 (by norm_num)
    · rw [yv, cv]
      constructor
      · intro h; nlinarith only [h, hX0]
      · intro h; linarith only [h, hgt, hX0]
    · rw [hy]; nlinarith only [h1, hX0, maxR_ge, abs_of_pos hX0]
    · rw [hy, g1]; nlinarith only [hX0]
    · rw [hy]; nlinarith only [hX0, g2]
    · rw [hF, g1]; exact hgt
    · rw [hF]
      have := abs_le.1 hL
      rw [hX2, abs_of_pos hX0] at this
      linarith only [this.2, hXX, g2]
  · have hX0 : X < 0 := hneg.1 rfl
    simp only [ite_true]
    obtain ⟨cf, cv⟩ := hcpWDn
    obtain ⟨yf, yv⟩ := mul_exact m hx cf (C := 2 ^ 28 - 1) (by rw [cv]; norm_num) (by norm_num)
      (by linarith only [h1])
    obtain ⟨n, g1, g2⟩ := hcp_cell_down hx h0
    have hy : |val (mul64M m (extM m x) (f64w wHDn))| = |X| * (1 - 1 / 2 ^ 28) := by
      rw [yv, cv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 28)]
    have hFn : Real.exp X - 1 < 0 := hsg.2 hX0
    have hF : |Real.exp X - 1| = -(Real.exp X - 1) := abs_of_neg hFn
    rw [abs_of_neg hX0] at hy g1 g2 hXX
    refine F32.isRound_of_cell_signed m n yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [yv, cv]; exact mul_ne_zero h0 (by norm_num)
    · rw [yv, cv]
      constructor
      · intro _; exact hFn
      · intro _; nlinarith only [hX0]
    · rw [hy]; nlinarith only [h1, hX0, maxR_ge, abs_of_neg hX0]
    · rw [hy]; nlinarith only [hX0, g1]
    · rw [hy, g2]; nlinarith only [hX0]
    · rw [hF]
      have := abs_le.1 hL
      rw [hX2, abs_of_neg hX0] at this
      nlinarith only [this.2, hXX, g1, hX0]
    · rw [hF, g2]; linarith only [hgt]

/-! ## From `-18` down -/

/-- **`x ≤ -18`**: `-(1 - 2^-27)` and `e^x - 1` in the cell `(1 - 2^-25, 1)` of the magnitude. -/
theorem crBigNeg (m : Mode) {X : ℝ} (hX : X ≤ -18) :
    F32.IsRound m (Real.exp X - 1) (rndM m (f64w wHNSat)) := by
  obtain ⟨-, -, g0⟩ := hcpN1_g
  have g1 : F32.g25 (hcpN1 - 1 + 1) = 1 := by
    rw [show hcpN1 - 1 + 1 = hcpN1 by unfold hcpN1; norm_num]; exact hcpN1_g.1
  obtain ⟨yf, yv⟩ := hcpWNSat
  have he0 := Real.exp_pos X
  have he1 : Real.exp X < 1 / 2 ^ 25 := by
    have h1 : Real.exp X ≤ Real.exp (-18) := Real.exp_le_exp.2 hX
    have h3 : 2 ^ 25 < Real.exp 18 := by
      have := Real.exp_one_gt_d9
      have h4 : Real.exp 18 = Real.exp 1 ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (2 : ℝ) ^ 25 < (2.7182818283 : ℝ) ^ 18 := by norm_num
        _ ≤ Real.exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) this.le 18
    have e : Real.exp (-18) * Real.exp 18 = 1 := by rw [← Real.exp_add]; simp
    have h5 : (0 : ℝ) < Real.exp 18 := Real.exp_pos _
    have h6 : Real.exp (-18) < 1 / 2 ^ 25 := by
      rw [lt_div_iff₀ (by norm_num)]; nlinarith only [e, h3, h5]
    linarith only [h1, h6]
  have hF : |Real.exp X - 1| = 1 - Real.exp X := by
    rw [abs_of_neg (by linarith only [he1])]; ring
  refine F32.isRound_of_cell_signed m (hcpN1 - 1) yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv]; norm_num
  · rw [yv]; constructor
    · intro _; linarith only [he1]
    · intro _; norm_num
  · rw [yv, F32.maxR, F32.posMax_eq]; norm_num
  · rw [yv, g0]; norm_num
  · rw [yv, g1]; norm_num
  · rw [hF, g0]; linarith only [he1]
  · rw [hF, g1]; linarith only [he0]

end Mathri.Expm1
