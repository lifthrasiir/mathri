/-
The error of the first stage's kernel (`Mathri.Sin.F64.CR.QuickKernel`), on real numbers.

`X = ρ²`, `|ρ| ≤ 1/81`, `ρ = H + L` the reduced argument in two parts, `r` its rounding (or `H`
alone), `U = 2^-53`. Against `sin(a + ρ) = S·cos ρ + C·sin ρ`, `S = sin a`, `C = cos a`, the kernel
errs by `U·(5.63·X·|S| + 2.21·X·|ρ| + 4.1·|L|)`: only the parts of size `X` are rounded.
-/
module

public import Mathri.F64.Err
import Mathri.Sin.F32.CR.Poly
import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Sin

open Mathri.F64

/-! ## The polynomials -/

/-- `1/24` and `-1/720`, moved so that the missing `ρ⁸/40320` is spread over the cell. -/
def qkC4 : ℚ := 6004799503112915 / 2 ^ 57
def qkC6 : ℚ := -1601273106700249 / 2 ^ 60
def qkS3 : ℚ := -6004799503160661 / 2 ^ 55
def qkS5 : ℚ := 4803839602528529 / 2 ^ 59
def qkS7 : ℚ := -3660068268593165 / 2 ^ 64

private theorem cos_taylor8 (v : ℝ) :
    |Real.cos v - (1 - v ^ 2 / 2 + v ^ 4 / 24 - v ^ 6 / 720 + v ^ 8 / 40320)| ≤ |v| ^ 10 / 3628800 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le v 9
  rw [show 9 + 1 = 2 * 4 + 2 by norm_num, Mathri.Real.cos_taylor_even] at h
  simp [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 2
  ring

private theorem qk_cubic {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1 / 6561) :
    |X * (1 / 24 - (qkC4 : ℝ)) + X * X * (-1 / 720 - (qkC6 : ℝ)) + X * X * X / 40320| ≤
      99 / 100 * (1 / 2 ^ 57) := by
  unfold qkC4 qkC6
  push_cast
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h0 (sq_nonneg (X - 785 / 1000 / 6561))]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (X - 24 / 100 / 6561)),
      sq_nonneg (X - 26 / 100 / 6561)]

/-- `cos ρ - 1` against the polynomial: within `2^-57·X`. -/
theorem qk_polyc {ρ X : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561) :
    |Real.cos ρ - 1 - X * (-1 / 2 + X * qkC4 + X * X * qkC6)| ≤ 1 / 2 ^ 57 * X := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hT := cos_taylor8 ρ
  have h10 : |ρ| ^ 10 = X * (X * X * X * X) := by
    rw [hX, show |ρ| ^ 10 = (|ρ| * |ρ|) ^ 5 by ring, abs_mul_abs_self]; ring
  rw [h10] at hT
  have hc := mul_le_mul_of_nonneg_left (qk_cubic h0 h1) h0
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX4 : X * X * X * X ≤ 1 / 2 ^ 50 := by
    have := mul_le_mul hXX hXX (mul_nonneg h0 h0) (by norm_num)
    calc X * X * X * X = X * X * (X * X) := by ring
      _ ≤ _ := this.trans (by norm_num)
  have hX5 := mul_le_mul_of_nonneg_left hX4 h0
  have e : Real.cos ρ - 1 - X * (-1 / 2 + X * qkC4 + X * X * qkC6) =
      (Real.cos ρ - (1 - ρ ^ 2 / 2 + ρ ^ 4 / 24 - ρ ^ 6 / 720 + ρ ^ 8 / 40320)) +
        X * (X * (1 / 24 - (qkC4 : ℝ)) + X * X * (-1 / 720 - (qkC6 : ℝ)) + X * X * X / 40320) := by
    rw [hX]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg h0]
  linarith only [hT, hc, hX5, h0]

/-- `sin ρ - ρ` against the polynomial: within `2^-55·X·|ρ|`. -/
theorem qk_polys {ρ X : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561) :
    |Real.sin ρ - ρ - ρ * X * (qkS3 + X * (qkS5 + X * qkS7))| ≤ 1 / 2 ^ 55 * (|ρ| * X) := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hT := sin_taylor7 ρ
  have hP0 : 0 ≤ |ρ| * X := mul_nonneg (abs_nonneg _) h0
  have h9 : |ρ| ^ 9 = |ρ| * X * (X * X * X) := by
    rw [hX, show |ρ| ^ 9 = |ρ| * (|ρ| * |ρ|) ^ 4 by ring, abs_mul_abs_self]; ring
  rw [h9] at hT
  have hXX : X * X ≤ 1 / 6561 * (1 / 6561) := mul_le_mul h1 h1 h0 (by norm_num)
  have hX3 : X * X * X ≤ 1 / 6561 * (1 / 6561) * (1 / 6561) :=
    mul_le_mul hXX h1 h0 (by norm_num)
  have hX3' := mul_le_mul_of_nonneg_left hX3 hP0
  have s3 : |(-1 / 6 - (qkS3 : ℝ))| ≤ 1 / 2 ^ 56 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(1 / 120 - (qkS5 : ℝ))| ≤ 1 / 2 ^ 59 := by unfold qkS5; push_cast; norm_num [abs_le]
  have s7 : |(-1 / 5040 - (qkS7 : ℝ))| ≤ 1 / 2 ^ 60 := by unfold qkS7; push_cast; norm_num [abs_le]
  have hXa : |X| ≤ 1 / 6561 := by rwa [abs_of_nonneg h0]
  have hd : |(-1 / 6 - (qkS3 : ℝ)) + X * ((1 / 120 - (qkS5 : ℝ)) + X * (-1 / 5040 - (qkS7 : ℝ)))| ≤
      1 / 2 ^ 56 + 1 / 2 ^ 70 := by
    have a := pm hXa s7
    have b := pm hXa ((abs_add_le _ _).trans (add_le_add s5 a))
    exact (abs_add_le _ _).trans ((add_le_add s3 b).trans (by norm_num))
  have hd' := pm (le_refl |ρ * X|) hd
  have hρX : |ρ * X| = |ρ| * X := by rw [abs_mul, abs_of_nonneg h0]
  have e : Real.sin ρ - ρ - ρ * X * (qkS3 + X * (qkS5 + X * qkS7)) =
      (Real.sin ρ - (ρ - ρ ^ 3 / 6 + ρ ^ 5 / 120 - ρ ^ 7 / 5040)) +
        ρ * X * ((-1 / 6 - (qkS3 : ℝ)) + X * ((1 / 120 - (qkS5 : ℝ)) + X * (-1 / 5040 - (qkS7 : ℝ)))) := by
    rw [hX]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [hρX] at hd'
  linarith only [hT, hX3', hd', hP0]

/-! ## Rounded squares and products -/

/-- `z = RN(r²)` for `r` within `1.5·U·|ρ|` of `ρ`. -/
theorem qk_z {ρ X r z : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200) :
    |z - X| ≤ 401 / 100 * (1 / 9007199254740992) * X + 1 / 2 ^ 188 ∧
      |z| ≤ X + 1 / 2 ^ 50 * X + 1 / 2 ^ 188 ∧ |r| ≤ |ρ| + 1 / 2 ^ 52 * |ρ| + 1 / 2 ^ 190 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hρ1 : |ρ| ≤ 1 / 81 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num) |>.trans le_rfl
    rw [sq, ← hX]; exact h1.trans (by norm_num)
  have hrb : |r| ≤ |ρ| + 1 / 2 ^ 52 * |ρ| + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hr; linarith only [this, hρ0]
  have hXr : |ρ| * |ρ| = X := by rw [abs_mul_abs_self, hX]
  have hd : |r * r - X| ≤ 3001 / 1000 * (1 / 9007199254740992) * X + 1 / 2 ^ 189 := by
    have e : r * r - X = (r - ρ) * (r - ρ) + 2 * (ρ * (r - ρ)) := by rw [hX]; ring
    rw [e]
    have a := pm hr hr
    have b := pm (le_refl |ρ|) hr
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]
    nlinarith only [a, b, hXr, hρ0, hρ1, h0]
  have hrr : |r * r| ≤ X + 1 / 2 ^ 51 * X + 1 / 2 ^ 189 := by
    have := abs_le_of_sub hd; rw [abs_of_nonneg h0] at this; linarith only [this, h0]
  have hz : |z - X| ≤ 401 / 100 * (1 / 9007199254740992) * X + 1 / 2 ^ 188 := by
    have e : z - X = (z - r * r) + (r * r - X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ez, hrr, hd, h0]
  refine ⟨hz, ?_, hrb⟩
  have := abs_le_of_sub hz; rw [abs_of_nonneg h0] at this; linarith only [this, h0]

/-- **The cosine part**: `c ≈ cos ρ - 1` within `3.6·U·X`. -/
theorem qk_c {ρ X r z z4 q1 q c : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e4 : |z4 - z * z| ≤ 1 / 9007199254740992 * |z * z| + 1 / 2 ^ 200)
    (eq1 : |q1 - (z * qkC4 + -1 / 2)| ≤ 1 / 9007199254740992 * |z * qkC4 + -1 / 2| + 1 / 2 ^ 200)
    (eq : |q - (z4 * qkC6 + q1)| ≤ 1 / 9007199254740992 * |z4 * qkC6 + q1| + 1 / 2 ^ 200)
    (ec : |c - z * q| ≤ 1 / 9007199254740992 * |z * q| + 1 / 2 ^ 200) :
    |c - (Real.cos ρ - 1)| ≤ 18 / 5 * (1 / 9007199254740992) * X + 1 / 2 ^ 180 ∧
      |c| ≤ 5001 / 10000 * X + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  obtain ⟨hz, hzb, -⟩ := qk_z hX h1 hr ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have c4 : |(qkC4 : ℝ)| ≤ 1 / 23 := by unfold qkC4; push_cast; norm_num [abs_le]
  have c6 : |(qkC6 : ℝ)| ≤ 1 / 700 := by unfold qkC6; push_cast; norm_num [abs_le]
  have hP := qk_polyc hX h1
  generalize (qkC4 : ℝ) = C4 at *
  generalize (qkC6 : ℝ) = C6 at *
  -- `z4 ≈ X²`
  have hzz := pm hzb' hzb'
  have f4 : |z4| ≤ 1 / 40000000 := by have := abs_le_of_sub e4; linarith only [this, hzz]
  have hzX : |z - X| ≤ 1 / 2 ^ 62 := by linarith only [hz, h1]
  have d4 : |z4 - X * X| ≤ 1 / 2 ^ 72 := by
    have a := err_mul (Y := 1 / 6560) (X := 1 / 6561) hzX hzX (hXa.trans h1) hzb'
    have e : z4 - X * X = (z4 - z * z) + (z * z - X * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [e4, hzz, a]
  -- `q1`
  have g1 := pm hzb' c4
  have m1 : |z * C4 + -1 / 2| ≤ 1 / 2 + 1 / 100000 := by
    refine (abs_add_le _ _).trans ?_
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [g1]
  have b1 : |q1| ≤ 1 / 2 + 1 / 90000 := by have := abs_le_of_sub eq1; linarith only [this, m1]
  have g2 := pm f4 c6
  have m2 : |z4 * C6 + q1| ≤ 1 / 2 + 1 / 80000 := by
    refine (abs_add_le _ _).trans ?_; linarith only [g2, b1]
  have b2 : |q| ≤ 1 / 2 + 1 / 70000 := by have := abs_le_of_sub eq; linarith only [this, m2]
  -- `q` against the polynomial's factor
  have k1 := pm hzX c4
  have k2 := pm d4 c6
  have dq : |q - (-1 / 2 + X * C4 + X * X * C6)| ≤ 102 / 100 * (1 / 9007199254740992) := by
    have e : q - (-1 / 2 + X * C4 + X * X * C6) = (q - (z4 * C6 + q1)) + (q1 - (z * C4 + -1 / 2)) +
        (z - X) * C4 + (z4 - X * X) * C6 := by ring
    rw [e]; refine (abs_add4 _ _ _ _).trans ?_
    linarith only [eq, eq1, m1, m2, k1, k2]
  -- `c`
  have hzq := pm hzb b2
  have dc : |z * q - X * (-1 / 2 + X * C4 + X * X * C6)| ≤
      3027 / 1000 * (1 / 9007199254740992) * X + 1 / 2 ^ 187 := by
    have := err_mul hz dq hXa b2
    refine this.trans ?_
    linarith only [h0]
  have key : |c - (Real.cos ρ - 1)| ≤ 18 / 5 * (1 / 9007199254740992) * X + 1 / 2 ^ 180 := by
    have e : c - (Real.cos ρ - 1) = (c - z * q) + (z * q - X * (-1 / 2 + X * C4 + X * X * C6)) -
        (Real.cos ρ - 1 - X * (-1 / 2 + X * C4 + X * X * C6)) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ec, hzq, dc, hP, h0]
  refine ⟨key, ?_⟩
  have := abs_le_of_sub ec
  linarith only [this, hzq, h0]

/-- **The sine part**: `v ≈ sin ρ - ρ + L` within `U·(1.7·X·|ρ| + |L|)`. -/
theorem qk_v {ρ X L r z r3 p1 p2 v : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hr : |r - ρ| ≤ 3 / 2 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 190)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 9007199254740992 * |r * z| + 1 / 2 ^ 200)
    (ep1 : |p1 - (z * qkS7 + qkS5)| ≤ 1 / 9007199254740992 * |z * qkS7 + qkS5| + 1 / 2 ^ 200)
    (ep2 : |p2 - (z * p1 + qkS3)| ≤ 1 / 9007199254740992 * |z * p1 + qkS3| + 1 / 2 ^ 200)
    (ev : |v - (r3 * p2 + L)| ≤ 1 / 9007199254740992 * |r3 * p2 + L| + 1 / 2 ^ 200) :
    |v - (Real.sin ρ - ρ + L)| ≤
        1 / 9007199254740992 * (17 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180 ∧
      |v| ≤ 1669 / 10000 * (|ρ| * X) + (1 + 1 / 2 ^ 50) * |L| + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hL0 := abs_nonneg L
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  have hP0 : 0 ≤ |ρ| * X := mul_nonneg hρ0 h0
  have hρ1 : |ρ| ≤ 1 / 81 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num) |>.trans le_rfl
    rw [sq, ← hX]; exact h1.trans (by norm_num)
  obtain ⟨hz, hzb, hrb⟩ := qk_z hX h1 hr ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have s3 : |(qkS3 : ℝ)| ≤ 1 / 6 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 1 / 119 := by unfold qkS5; push_cast; norm_num [abs_le]
  have s7 : |(qkS7 : ℝ)| ≤ 1 / 5000 := by unfold qkS7; push_cast; norm_num [abs_le]
  have hP := qk_polys hX h1
  generalize (qkS3 : ℝ) = S3 at *
  generalize (qkS5 : ℝ) = S5 at *
  generalize (qkS7 : ℝ) = S7 at *
  have hzX : |z - X| ≤ 1 / 2 ^ 62 := by linarith only [hz, h1]
  -- the polynomial
  have g1 := pm hzb' s7
  have m1 : |z * S7 + S5| ≤ 1 / 118 := (abs_add_le _ _).trans (by linarith only [g1, s5])
  have b1 : |p1| ≤ 1 / 117 := by have := abs_le_of_sub ep1; linarith only [this, m1]
  have g2 := pm hzb' b1
  have m2 : |z * p1 + S3| ≤ 1 / 6 + 1 / 700000 := (abs_add_le _ _).trans (by linarith only [g2, s3])
  have b2 : |p2| ≤ 1 / 6 + 1 / 600000 := by have := abs_le_of_sub ep2; linarith only [this, m2]
  have d1 : |p1 - (S5 + X * S7)| ≤ 1 / 2 ^ 59 := by
    have k := pm hzX s7
    have e : p1 - (S5 + X * S7) = (p1 - (z * S7 + S5)) + (z - X) * S7 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ep1, m1, k]
  have d2 : |p2 - (S3 + X * (S5 + X * S7))| ≤ 1 / 9007199254740992 * (17 / 100) := by
    have k := err_mul hzX d1 (hXa.trans h1) b1
    have e : p2 - (S3 + X * (S5 + X * S7)) =
        (p2 - (z * p1 + S3)) + (z * p1 - X * (S5 + X * S7)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ep2, m2, k]
  -- `r3 ≈ ρ·X`
  have hrz : |r * z - ρ * X| ≤ 552 / 100 * (1 / 9007199254740992) * (|ρ| * X) + 1 / 2 ^ 187 := by
    have k := err_mul hr hz (le_refl |ρ|) hzb
    refine k.trans ?_
    nlinarith only [hP0, hρ0, hρ1, h0, h1]
  have hrzb : |r * z| ≤ (1 + 1 / 2 ^ 50) * (|ρ| * X) + 1 / 2 ^ 187 := by
    have := abs_le_of_sub hrz
    rw [abs_mul ρ X, abs_of_nonneg h0] at this; linarith only [this, hP0]
  have hr3 : |r3 - ρ * X| ≤ 653 / 100 * (1 / 9007199254740992) * (|ρ| * X) + 1 / 2 ^ 186 := by
    have e : r3 - ρ * X = (r3 - r * z) + (r * z - ρ * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [e3, hrzb, hrz, hP0]
  have hρX : |ρ * X| ≤ |ρ| * X := by rw [abs_mul, abs_of_nonneg h0]
  have hr3b : |r3| ≤ (1 + 1 / 2 ^ 50) * (|ρ| * X) + 1 / 2 ^ 186 := by
    have := abs_le_of_sub hr3; linarith only [this, hρX, hP0]
  -- `v`
  have k := err_mul hr3 d2 hρX b2
  have m3 := pm hr3b b2
  have m4 : |r3 * p2 + L| ≤ 16669 / 100000 * (|ρ| * X) + |L| + 1 / 2 ^ 187 :=
    (abs_add_le _ _).trans (by linarith only [m3, hP0])
  constructor
  · have e : v - (Real.sin ρ - ρ + L) = (v - (r3 * p2 + L)) +
        (r3 * p2 - ρ * X * (S3 + X * (S5 + X * S7))) -
        (Real.sin ρ - ρ - ρ * X * (S3 + X * (S5 + X * S7))) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ev, m4, k, hP, hP0]
  · have := abs_le_of_sub ev; linarith only [this, m4, hP0, hL0]

/-! ## The whole kernel -/

/-- **The first stage's kernel on real numbers.** `(SH, SL)`, `(CH, CL)` the table entry for
`S = sin a`, `C = cos a`; `c`, `v` as in `qk_c`, `qk_v`; `p + pe = CH·H` and `h + he = SH + p`
exactly; the rest is one rounding each. -/
theorem qk_real {S C SH SL CH CL H L ρ X c v p pe h he a1 a2 lo m l : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|)
    (hCL : |CL| ≤ 1 / 2 ^ 52) (htS : |SH + SL - S| ≤ 1 / 2 ^ 100 * |S|)
    (htC : |CH + CL - C| ≤ 1 / 2 ^ 100) (hρ : ρ = H + L) (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hc : |c - (Real.cos ρ - 1)| ≤ 18 / 5 * (1 / 9007199254740992) * X + 1 / 2 ^ 180)
    (hcb : |c| ≤ 5001 / 10000 * X + 1 / 2 ^ 180)
    (hv : |v - (Real.sin ρ - ρ + L)| ≤
      1 / 9007199254740992 * (17 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180)
    (hvb : |v| ≤ 1669 / 10000 * (|ρ| * X) + (1 + 1 / 2 ^ 50) * |L| + 1 / 2 ^ 180)
    (ep : |p - CH * H| ≤ 1 / 9007199254740992 * |CH * H| + 1 / 2 ^ 200) (hpe : pe = CH * H - p)
    (eh : |h - (SH + p)| ≤ 1 / 9007199254740992 * |SH + p| + 1 / 2 ^ 200) (hhe : he = SH + p - h)
    (ea1 : |a1 - (he + SL)| ≤ 1 / 9007199254740992 * |he + SL| + 1 / 2 ^ 200)
    (ea2 : |a2 - (CL * H + pe)| ≤ 1 / 9007199254740992 * |CL * H + pe| + 1 / 2 ^ 200)
    (elo : |lo - (a1 + a2)| ≤ 1 / 9007199254740992 * |a1 + a2| + 1 / 2 ^ 200)
    (em : |m - (SH * c + lo)| ≤ 1 / 9007199254740992 * |SH * c + lo| + 1 / 2 ^ 200)
    (el : |l - (CH * v + m)| ≤ 1 / 9007199254740992 * |CH * v + m| + 1 / 2 ^ 200) :
    |h + l - (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 9007199254740992 * (563 / 100 * (|S| * X) + 221 / 100 * (|ρ| * X) + 41 / 10 * |L|) +
          1 / 2 ^ 97 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |l| ≤ 502 / 1000 * (|S| * X) + 168 / 1000 * (|ρ| * X) + 101 / 100 * |L| +
        1 / 2 ^ 47 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hL0 := abs_nonneg L
  have hS0 := abs_nonneg S
  have hQ0 : 0 ≤ |S| * X := mul_nonneg hS0 h0
  have hP0 : 0 ≤ |ρ| * X := mul_nonneg hρ0 h0
  have hQ1 : |S| * X ≤ 1 / 6561 * |S| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hS0
  have hP1 : |ρ| * X ≤ 1 / 6561 * |ρ| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hρ0
  have hH : |H| ≤ |ρ| + |L| := by rw [show H = ρ - L by rw [hρ]; ring]; exact abs_sub _ _
  -- the table against `S`, `C`
  have hSHb : |SH| ≤ (1 + 1 / 2 ^ 51) * |S| := by
    have a := abs_le_of_sub htS
    have b : |SH| ≤ |SH + SL| + |SL| := by have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    have := abs_nonneg SH
    linarith only [a, b, hSL, hS0, this]
  have hSd : |SH - S| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 99) * |S| := by
    rw [show SH - S = (SH + SL - S) - SL by ring]
    refine (abs_sub _ _).trans ?_; linarith only [htS, hSL, hSHb, hS0]
  have hCd : |CH - C| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    rw [show CH - C = (CH + CL - C) - CL by ring]
    exact (abs_sub _ _).trans (add_le_add htC hCL |>.trans (by norm_num))
  -- the exact parts
  have hCHH : |CH * H| ≤ |H| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have hpb : |p| ≤ 2 * |H| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ep; linarith only [this, hCHH, abs_nonneg H]
  have hpeb : |pe| ≤ 1 / 9007199254740992 * |H| + 1 / 2 ^ 200 := by
    rw [hpe, abs_sub_comm]; linarith only [ep, hCHH]
  have hheb : |he| ≤ 1 / 2 ^ 51 * (|S| + |H|) + 1 / 2 ^ 199 := by
    rw [hhe, abs_sub_comm]
    have := abs_add_le SH p
    linarith only [eh, this, hSHb, hpb, hS0, abs_nonneg H]
  -- the low part
  have ma1 : |he + SL| ≤ 1 / 2 ^ 50 * (|S| + |H|) + 1 / 2 ^ 199 :=
    (abs_add_le _ _).trans (by linarith only [hheb, hSL, hSHb, hS0, abs_nonneg H])
  have ba1 : |a1| ≤ 1 / 2 ^ 49 * (|S| + |H|) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ea1; linarith only [this, ma1, hS0, abs_nonneg H]
  have hCLH : |CL * H| ≤ 1 / 2 ^ 52 * |H| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL (abs_nonneg _)
  have ma2 : |CL * H + pe| ≤ 1 / 2 ^ 51 * |H| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hCLH, hpeb, abs_nonneg H])
  have ba2 : |a2| ≤ 1 / 2 ^ 50 * |H| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ea2; linarith only [this, ma2, abs_nonneg H]
  have mlo : |a1 + a2| ≤ 1 / 2 ^ 48 * (|S| + |H|) + 1 / 2 ^ 197 :=
    (abs_add_le _ _).trans (by linarith only [ba1, ba2, hS0, abs_nonneg H])
  have blo : |lo| ≤ 101 / 100 * (1 / 2 ^ 48) * (|S| + |H|) + 1 / 2 ^ 196 := by
    have := abs_le_of_sub elo; linarith only [this, mlo, hS0, abs_nonneg H]
  have dlo : |lo - (he + SL + (CL * H + pe))| ≤ 1 / 2 ^ 100 * (|S| + |H|) + 1 / 2 ^ 197 := by
    rw [show lo - (he + SL + (CL * H + pe)) = (lo - (a1 + a2)) + (a1 - (he + SL)) +
      (a2 - (CL * H + pe)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [elo, ea1, ea2, ma1, ma2, mlo, hS0, abs_nonneg H]
  -- the two products of size `X`
  have hSHc : |SH * c| ≤ 50011 / 100000 * (|S| * X) + 1 / 2 ^ 179 := by
    refine (pm hSHb hcb).trans ?_
    linarith only [hQ0, hS]
  have hCHv : |CH * v| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have mm : |SH * c + lo| ≤ 50011 / 100000 * (|S| * X) + 101 / 100 * (1 / 2 ^ 48) * (|S| + |H|) +
      1 / 2 ^ 178 := (abs_add_le _ _).trans (by linarith only [hSHc, blo])
  have bm : |m| ≤ 50012 / 100000 * (|S| * X) + 102 / 100 * (1 / 2 ^ 48) * (|S| + |H|) + 1 / 2 ^ 177 := by
    have := abs_le_of_sub em; linarith only [this, mm, hQ0, hS0, abs_nonneg H]
  have ml : |CH * v + m| ≤ 50012 / 100000 * (|S| * X) + 1669 / 10000 * (|ρ| * X) +
      (1 + 1 / 2 ^ 50) * |L| + 102 / 100 * (1 / 2 ^ 48) * (|S| + |H|) + 1 / 2 ^ 176 :=
    (abs_add_le _ _).trans (by linarith only [hCHv, hvb, bm])
  constructor
  · -- the approximation errors
    have t1 : |(CH + CL - C) * H| ≤ 1 / 2 ^ 100 * |H| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right htC (abs_nonneg _)
    have t2 : |(SH - S) * c| ≤ 1 / 9007199254740992 * (1001 / 1000 * (|S| * X)) + 1 / 2 ^ 179 := by
      refine (pm hSd hcb).trans ?_; linarith only [hQ0, hS]
    have t3 : |S * (c - (Real.cos ρ - 1))| ≤ 18 / 5 * (1 / 9007199254740992) * (|S| * X) + 1 / 2 ^ 180 := by
      refine (pm (le_refl |S|) hc).trans ?_; linarith only [hS]
    have t4 : |(CH - C) * v| ≤
        1 / 9007199254740992 * (334 / 1000 * (|ρ| * X) + 201 / 100 * |L|) + 1 / 2 ^ 180 := by
      refine (pm hCd hvb).trans ?_; linarith only [hP0, hL0]
    have t5 : |C * (v - (Real.sin ρ - ρ + L))| ≤
        1 / 9007199254740992 * (17 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hv
    have e : h + l - (S * Real.cos ρ + C * Real.sin ρ) =
        (l - (CH * v + m)) + (m - (SH * c + lo)) + (lo - (he + SL + (CL * H + pe))) +
          (SH + SL - S) + (CH + CL - C) * H + (SH - S) * c + S * (c - (Real.cos ρ - 1)) +
          (CH - C) * v + C * (v - (Real.sin ρ - ρ + L)) := by
      rw [hpe, hhe, hρ]; ring
    rw [e]
    have hsum : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ, |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
        |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| := fun x1 x2 x3 x4 x5 x6 x7 x8 x9 => by
      have a1 := abs_add4 x1 x2 x3 x4
      have a2 := abs_add4 (x1 + x2 + x3 + x4) x5 x6 x7
      have a3 := abs_add_three (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8 x9
      linarith only [a1, a2, a3]
    refine (hsum _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [el, ml, em, mm, dlo, htS, t1, t2, t3, t4, t5, hQ0, hP0, hL0, hS0, hρ0, hH]
  · have := abs_le_of_sub el
    linarith only [this, ml, hQ0, hP0, hL0, hS0, hρ0, hH]

end Mathri.Sin
