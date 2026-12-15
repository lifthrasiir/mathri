/-
The evaluation of `mathri_atanf_cr`'s kernel after the reduction, in any rounding mode `m`: from a
finite binary64 `h` with `2^-200 ≤ |h| ≤ 1/63` and a table entry `T` (`0`, or in `(0, 2]`),

    q = r2·(c2 + r2·(c4 + r2·c6)),  r2 = h·h,     y = T + (h + h·q)

is within `(1 + 2^-8)·2^-52·|Q|` of `Q = T + h·(1 + P(h))`, `P(h) = h²·(c2 + h²·(c4 + h²·c6))`
with the real coefficients, and when `T ≠ 0` within `1.01·2^-52·|h|` more (`acpEval_spec`).
Each operation rounds in `m`, within `2^-52·|z| + 2η` of its exact result `z`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The polynomial `P(h) = h²·(c2 + h²·(c4 + h²·c6))`. -/
noncomputable def acpPolyR (c2 c4 c6 h : ℝ) : ℝ := h * h * (c2 + h * h * (c4 + h * h * c6))

/-- A product of approximations. -/
private theorem prod_err {a A b B ea eb Mb MA : ℝ} (ha : |a - A| ≤ ea) (hb : |b - B| ≤ eb)
    (hMb : |b| ≤ Mb) (hMA : |A| ≤ MA) : |a * b - A * B| ≤ Mb * ea + MA * eb := by
  have e : a * b - A * B = (a - A) * b + A * (b - B) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |a - A| * |b| ≤ ea * Mb :=
    mul_le_mul ha hMb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |A| * |b - B| ≤ MA * eb :=
    mul_le_mul hMA hb (abs_nonneg _) ((abs_nonneg _).trans hMA)
  linarith only [h1, h2]

/-- The polynomial part, in the reals: `|q - P| ≤ 1.2·2^-52·h²`, `|P| ≤ 0.376·h²`. -/
theorem acp_q_real {c2 c4 c6 h r2 p1 t1 p2 t2 q : ℝ} (hc2 : |c2| ≤ 3 / 8)
    (hc4 : |c4| ≤ 1 / 4) (hc6 : |c6| ≤ 1 / 4) (hh : |h| ≤ 1 / 63) (hh0 : 1 / 2 ^ 200 ≤ |h|)
    (e1 : |r2 - h * h| ≤ 1 / 2 ^ 52 * |h * h| + 2 * η)
    (e2 : |p1 - r2 * c6| ≤ 1 / 2 ^ 52 * |r2 * c6| + 2 * η)
    (e3 : |t1 - (c4 + p1)| ≤ 1 / 2 ^ 52 * |c4 + p1| + 2 * η)
    (e4 : |p2 - r2 * t1| ≤ 1 / 2 ^ 52 * |r2 * t1| + 2 * η)
    (e5 : |t2 - (c2 + p2)| ≤ 1 / 2 ^ 52 * |c2 + p2| + 2 * η)
    (e6 : |q - r2 * t2| ≤ 1 / 2 ^ 52 * |r2 * t2| + 2 * η) :
    |q - acpPolyR c2 c4 c6 h| ≤ 12 / 10 / 2 ^ 52 * (h * h) ∧
      |acpPolyR c2 c4 c6 h| ≤ 376 / 1000 * (h * h) := by
  set H2 := h * h with hH2
  have hH2a : |H2| = H2 := abs_of_nonneg (mul_self_nonneg h)
  have hH2b : H2 = |h| * |h| := by rw [hH2, ← abs_mul, hH2a]
  have hH2u : H2 ≤ 1 / 3969 := by
    rw [hH2b]; nlinarith only [hh, abs_nonneg h]
  have hH2l : 1 / 2 ^ 400 ≤ H2 := by
    rw [hH2b]; nlinarith only [hh0, abs_nonneg h]
  have hη : 2 * η ≤ 1 / 2 ^ 600 * H2 := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 600 * (1 / 2 ^ 400) := by norm_num
    linarith only [h2, hH2l]
  rw [hH2a] at e1
  -- r2
  have d1 : |r2 - H2| ≤ 10001 / 10000 / 2 ^ 52 * H2 := by
    have : 1 / 2 ^ 600 * H2 ≤ 1 / 10000 / 2 ^ 52 * H2 := by
      have := hH2l; linarith only [this]
    linarith only [e1, hη, this]
  have br2 : |r2| ≤ 10001 / 10000 * H2 := by
    have := abs_le.1 d1
    have h0 : 0 ≤ H2 := by positivity
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, h0]
  -- p1 = r2·c6
  have bp1 : |r2 * c6| ≤ 10001 / 10000 * H2 * (1 / 4) := by
    rw [abs_mul]; exact mul_le_mul br2 hc6 (abs_nonneg _) (by positivity)
  have dP1 : |r2 * c6 - H2 * c6| ≤ 1 / 4 * (10001 / 10000 / 2 ^ 52 * H2) := by
    rw [← sub_mul, abs_mul, mul_comm]; exact mul_le_mul hc6 d1 (abs_nonneg _) (by norm_num)
  have d2 : |p1 - H2 * c6| ≤ 6 / 10 / 2 ^ 52 * H2 := by
    have := abs_sub_le p1 (r2 * c6) (H2 * c6)
    have : 1 / 2 ^ 600 * H2 ≤ 1 / 1000 / 2 ^ 52 * H2 := by
      have := hH2l; linarith only [this]
    have h3 : 1 / 2 ^ 52 * |r2 * c6| ≤ 1 / 2 ^ 52 * (10001 / 10000 * H2 * (1 / 4)) :=
      mul_le_mul_of_nonneg_left bp1 (by norm_num)
    linarith only [e2, hη, this, dP1, h3, ‹|p1 - H2 * c6| ≤ _›]
  -- t1 = c4 + p1
  have bP1 : |H2 * c6| ≤ 1 / 4 * H2 := by
    rw [abs_mul, hH2a, mul_comm]; exact mul_le_mul_of_nonneg_right hc6 (by positivity)
  have bp1' : |p1| ≤ 1 / 1000 := by
    have : 6 / 10 / 2 ^ 52 * H2 + 1 / 4 * H2 ≤ 1 / 1000 := by
      have := hH2u; linarith only [this, hH2l]
    have := abs_sub_abs_le_abs_sub p1 (H2 * c6)
    linarith only [this, d2, bP1, ‹6 / 10 / 2 ^ 52 * H2 + 1 / 4 * H2 ≤ 1 / 1000›]
  have bT1 : |c4 + H2 * c6| ≤ 26 / 100 := by
    refine (abs_add_le _ _).trans ?_
    have : 1 / 4 * H2 ≤ 1 / 100 := by linarith only [hH2u]
    linarith only [hc4, bP1, this]
  have d3 : |t1 - (c4 + H2 * c6)| ≤ 3 / 10 / 2 ^ 52 := by
    have h1 : |c4 + p1| ≤ 1 / 4 + 1 / 1000 := (abs_add_le _ _).trans (add_le_add hc4 bp1')
    have := abs_sub_le t1 (c4 + p1) (c4 + H2 * c6)
    have e : c4 + p1 - (c4 + H2 * c6) = p1 - H2 * c6 := by ring
    rw [e] at this
    have h2 : 1 / 2 ^ 52 * |c4 + p1| ≤ 1 / 2 ^ 52 * (1 / 4 + 1 / 1000) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 6 / 10 / 2 ^ 52 * H2 ≤ 1 / 1000 / 2 ^ 52 := by
      have := hH2u; linarith only [this]
    have h4 : 1 / 2 ^ 600 * H2 ≤ 1 / 1000 / 2 ^ 52 := by
      have := hH2u; linarith only [this]
    linarith only [this, e3, h2, hη, d2, h3, h4]
  have bt1 : |t1| ≤ 27 / 100 := by
    have := abs_sub_abs_le_abs_sub t1 (c4 + H2 * c6)
    have : (3 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [this, d3, bT1, ‹|t1| - |c4 + H2 * c6| ≤ _›]
  -- p2 = r2·t1
  have dP2 : |r2 * t1 - H2 * (c4 + H2 * c6)| ≤
      27 / 100 * (10001 / 10000 / 2 ^ 52 * H2) + 10001 / 10000 * H2 * (3 / 10 / 2 ^ 52) := by
    rw [mul_comm r2 t1, mul_comm H2 (c4 + H2 * c6)]
    have := prod_err (a := t1) (A := c4 + H2 * c6) (b := r2) (B := H2) d3 d1 br2
      (le_refl _)
    have h2 : |c4 + H2 * c6| * (10001 / 10000 / 2 ^ 52 * H2) ≤
        27 / 100 * (10001 / 10000 / 2 ^ 52 * H2) :=
      mul_le_mul_of_nonneg_right (bT1.trans (by norm_num)) (by positivity)
    linarith only [this, h2]
  have br2t1 : |r2 * t1| ≤ 10001 / 10000 * H2 * (27 / 100) := by
    rw [abs_mul]; exact mul_le_mul br2 bt1 (abs_nonneg _) (by positivity)
  have d4 : |p2 - H2 * (c4 + H2 * c6)| ≤ 9 / 10 / 2 ^ 52 * H2 := by
    have := abs_sub_le p2 (r2 * t1) (H2 * (c4 + H2 * c6))
    have h3 : 1 / 2 ^ 52 * |r2 * t1| ≤ 1 / 2 ^ 52 * (10001 / 10000 * H2 * (27 / 100)) :=
      mul_le_mul_of_nonneg_left br2t1 (by norm_num)
    have h4 : 1 / 2 ^ 600 * H2 ≤ 1 / 1000 / 2 ^ 52 * H2 := by
      have := hH2l; linarith only [this]
    linarith only [this, e4, h3, hη, dP2, h4]
  -- t2 = c2 + p2
  have bP2 : |H2 * (c4 + H2 * c6)| ≤ 26 / 100 * H2 := by
    rw [abs_mul, hH2a, mul_comm]; exact mul_le_mul_of_nonneg_right bT1 (by positivity)
  have bp2 : |p2| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub p2 (H2 * (c4 + H2 * c6))
    have : 9 / 10 / 2 ^ 52 * H2 + 26 / 100 * H2 ≤ 1 / 1000 := by
      have := hH2u; linarith only [this, hH2l]
    linarith only [‹|p2| - |H2 * (c4 + H2 * c6)| ≤ _›, d4, bP2, this]
  have bT2 : |c2 + H2 * (c4 + H2 * c6)| ≤ 376 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have : 26 / 100 * H2 ≤ 1 / 1000 := by linarith only [hH2u]
    linarith only [hc2, bP2, this]
  have d5 : |t2 - (c2 + H2 * (c4 + H2 * c6))| ≤ 4 / 10 / 2 ^ 52 := by
    have h1 : |c2 + p2| ≤ 3 / 8 + 1 / 1000 := (abs_add_le _ _).trans (add_le_add hc2 bp2)
    have := abs_sub_le t2 (c2 + p2) (c2 + H2 * (c4 + H2 * c6))
    have e : c2 + p2 - (c2 + H2 * (c4 + H2 * c6)) = p2 - H2 * (c4 + H2 * c6) := by ring
    rw [e] at this
    have h2 : 1 / 2 ^ 52 * |c2 + p2| ≤ 1 / 2 ^ 52 * (3 / 8 + 1 / 1000) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 9 / 10 / 2 ^ 52 * H2 ≤ 1 / 1000 / 2 ^ 52 := by
      have := hH2u; linarith only [this]
    have h4 : 1 / 2 ^ 600 * H2 ≤ 1 / 1000 / 2 ^ 52 := by
      have := hH2u; linarith only [this]
    linarith only [this, e5, h2, hη, d4, h3, h4]
  have bt2 : |t2| ≤ 38 / 100 := by
    have := abs_sub_abs_le_abs_sub t2 (c2 + H2 * (c4 + H2 * c6))
    have : (4 : ℝ) / 10 / 2 ^ 52 ≤ 1 / 1000 := by norm_num
    linarith only [this, d5, bT2, ‹|t2| - |c2 + H2 * (c4 + H2 * c6)| ≤ _›]
  -- q = r2·t2
  have hP : acpPolyR c2 c4 c6 h = H2 * (c2 + H2 * (c4 + H2 * c6)) := rfl
  have dQ : |r2 * t2 - H2 * (c2 + H2 * (c4 + H2 * c6))| ≤
      38 / 100 * (10001 / 10000 / 2 ^ 52 * H2) + 10001 / 10000 * H2 * (4 / 10 / 2 ^ 52) := by
    rw [mul_comm r2 t2, mul_comm H2 (c2 + H2 * (c4 + H2 * c6))]
    have := prod_err (a := t2) (A := c2 + H2 * (c4 + H2 * c6)) (b := r2) (B := H2) d5 d1 br2
      (le_refl _)
    have h2 : |c2 + H2 * (c4 + H2 * c6)| * (10001 / 10000 / 2 ^ 52 * H2) ≤
        38 / 100 * (10001 / 10000 / 2 ^ 52 * H2) :=
      mul_le_mul_of_nonneg_right (bT2.trans (by norm_num)) (by positivity)
    linarith only [this, h2]
  have br2t2 : |r2 * t2| ≤ 10001 / 10000 * H2 * (38 / 100) := by
    rw [abs_mul]; exact mul_le_mul br2 bt2 (abs_nonneg _) (by positivity)
  refine ⟨?_, ?_⟩
  · rw [hP]
    have := abs_sub_le q (r2 * t2) (H2 * (c2 + H2 * (c4 + H2 * c6)))
    have h3 : 1 / 2 ^ 52 * |r2 * t2| ≤ 1 / 2 ^ 52 * (10001 / 10000 * H2 * (38 / 100)) :=
      mul_le_mul_of_nonneg_left br2t2 (by norm_num)
    have h4 : 1 / 2 ^ 600 * H2 ≤ 1 / 1000 / 2 ^ 52 * H2 := by
      have := hH2l; linarith only [this]
    linarith only [this, e6, h3, hη, dQ, h4]
  · rw [hP, abs_mul, hH2a, mul_comm]
    exact mul_le_mul_of_nonneg_right bT2 (by positivity)

/-- The last three operations, in the reals. -/
theorem acp_y_real {h q P hq s y T : ℝ} (hh : |h| ≤ 1 / 63) (hh0 : 1 / 2 ^ 200 ≤ |h|)
    (hqP : |q - P| ≤ 12 / 10 / 2 ^ 52 * (h * h)) (hP : |P| ≤ 376 / 1000 * (h * h))
    (e7 : |hq - h * q| ≤ 1 / 2 ^ 52 * |h * q| + 2 * η)
    (e8 : |s - (h + hq)| ≤ 1 / 2 ^ 52 * |h + hq| + 2 * η)
    (e9 : T = 0 ∧ y = s ∨ T ≠ 0 ∧ |y - (T + s)| ≤ 1 / 2 ^ 52 * |T + s| + 2 * η) :
    |y - (T + h * (1 + P))| ≤ (1 + 1 / 256) / 2 ^ 52 * |T + h * (1 + P)| +
      (if T = 0 then 0 else 101 / 100 / 2 ^ 52 * |h|) := by
  set A := |h| with hA
  have hA0 : 0 ≤ A := abs_nonneg h
  have hH2 : h * h = A * A := by rw [hA, ← abs_mul, abs_of_nonneg (mul_self_nonneg h)]
  rw [hH2] at hqP hP
  have hAA : A * A ≤ A / 63 := by nlinarith only [hh, hA0]
  have hη : 2 * η ≤ 1 / 2 ^ 800 * A := by
    have : 2 * η = 1 / 2 ^ 1074 := by norm_num [η]
    rw [this]
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 2 ^ 800 * (1 / 2 ^ 200) := by norm_num
    linarith only [h2, hh0]
  -- |q| ≤ 0.38·A², |h·q - h·P| ≤ 1.2·2^-52·A³
  have bq : |q| ≤ 38 / 100 * (A * A) := by
    have := abs_sub_abs_le_abs_sub q P
    have : 12 / 10 / 2 ^ 52 * (A * A) ≤ 4 / 1000 * (A * A) :=
      mul_le_mul_of_nonneg_right (by norm_num) (mul_self_nonneg A)
    linarith only [this, hqP, hP, ‹|q| - |P| ≤ _›]
  have bhq : |h * q| ≤ A * (38 / 100 * (A * A)) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left bq hA0
  have dhq : |h * q - h * P| ≤ A * (12 / 10 / 2 ^ 52 * (A * A)) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hqP hA0
  have hA3 : A * (A * A) ≤ A / 3969 := by nlinarith only [hAA, hA0, hh]
  have d7 : |hq - h * P| ≤ 1 / 2000 / 2 ^ 52 * A := by
    have := abs_sub_le hq (h * q) (h * P)
    have h1 : 1 / 2 ^ 52 * |h * q| ≤ 1 / 2 ^ 52 * (A * (38 / 100 * (A * A))) :=
      mul_le_mul_of_nonneg_left bhq (by norm_num)
    linarith only [this, e7, h1, hη, dhq, hA3, hA0]
  -- S = h·(1 + P)
  set S := h * (1 + P) with hS
  have bhP : |h * P| ≤ A / 10000 := by
    rw [abs_mul, ← hA]
    have := mul_le_mul_of_nonneg_left hP hA0
    linarith only [this, hA3, hA0]
  have hSl : 9999 / 10000 * A ≤ |S| := by
    have e : S = h + h * P := by rw [hS]; ring
    have := abs_sub_abs_le_abs_sub h (-(h * P))
    rw [e]
    have e2 : h - -(h * P) = h + h * P := by ring
    rw [e2, abs_neg] at this
    linarith only [this, bhP]
  have hSu : |S| ≤ 10001 / 10000 * A := by
    have e : S = h + h * P := by rw [hS]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [bhP]
  have d8 : |s - S| ≤ 1 / 2 ^ 52 * |S| + 1 / 1000 / 2 ^ 52 * A := by
    have e : S = h + h * P := by rw [hS]; ring
    have h1 : |h + hq| ≤ |S| + 1 / 2000 / 2 ^ 52 * A := by
      have : h + hq = S + (hq - h * P) := by rw [e]; ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith only [d7])
    have := abs_sub_le s (h + hq) S
    have e3 : h + hq - S = hq - h * P := by rw [e]; ring
    rw [e3] at this
    have h2 : 1 / 2 ^ 52 * |h + hq| ≤ 1 / 2 ^ 52 * (|S| + 1 / 2000 / 2 ^ 52 * A) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith only [this, e8, h2, hη, d7]
  rcases e9 with ⟨hT, hy⟩ | ⟨hT, e9⟩
  · rw [hT, hy, ite_eq_left rfl, zero_add, add_zero]
    have : 1 / 1000 / 2 ^ 52 * A ≤ 1 / 256 / 2 ^ 52 * |S| := by linarith only [hSl, hA0]
    linarith only [d8, this]
  · rw [ite_eq_right hT]
    have h1 : |T + s| ≤ |T + S| + |s - S| := by
      have : T + s = (T + S) + (s - S) := by ring
      rw [this]; exact abs_add_le _ _
    have := abs_sub_le y (T + s) (T + S)
    have e3 : T + s - (T + S) = s - S := by ring
    rw [e3] at this
    have h2 : 1 / 2 ^ 52 * |T + s| ≤ 1 / 2 ^ 52 * (|T + S| + |s - S|) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    have h3 : 1 / 2 ^ 52 * |S| ≤ 1 / 2 ^ 52 * (10001 / 10000 * A) :=
      mul_le_mul_of_nonneg_left hSu (by norm_num)
    have h4 : 0 ≤ 1 / 256 / 2 ^ 52 * |T + S| := by positivity
    linarith only [this, e9, h2, d8, h3, hη, hA0, h4]

/-- **The evaluation in any mode.** -/
theorem acpEval_spec (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ}
    (hdec : (decodes W.wC2 c2 && decodes W.wC4 c4 && decodes W.wC6 c6) = true)
    (hb : |c2| ≤ 3 / 8 ∧ |c4| ≤ 1 / 4 ∧ |c6| ≤ 1 / 4)
    {h T : Binary64} (hf : Fin64 h) (hh : |val h| ≤ 1 / 63) (hh0 : 1 / 2 ^ 200 ≤ |val h|)
    (hTf : Fin64 T) (hT : |val T| ≤ 2) :
    Fin64 (add64M m T (add64M m h (mul64M m h (acpPolyM m W h)))) ∧
      |val (add64M m T (add64M m h (mul64M m h (acpPolyM m W h)))) -
          (val T + val h * (1 + acpPolyR c2 c4 c6 (val h)))| ≤
        (1 + 1 / 256) / 2 ^ 52 * |val T + val h * (1 + acpPolyR c2 c4 c6 (val h))| +
          (if val T = 0 then 0 else 101 / 100 / 2 ^ 52 * |val h|) := by
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨d2, d4⟩, d6⟩ := hdec
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨hc2, hc4, hc6⟩ := hb
  have r2' : |val (f64w W.wC2)| ≤ 3 / 8 := by
    rw [v2]; have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r4' : |val (f64w W.wC4)| ≤ 1 / 4 := by
    rw [v4]; have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have r6' : |val (f64w W.wC6)| ≤ 1 / 4 := by
    rw [v6]; have := (Rat.cast_le (K := ℝ)).2 hc6; push_cast at this; exact this
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hh1 : |val h| ≤ 1 := hh.trans (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_mul m hf hf hh1 hh1 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_mul m g1 f6 a1 r6' (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_add m f4 g2 r4' a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rm_mul m g1 g3 a1 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rm_add m f2 g4 r2' a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rm_mul m g1 g5 a1 a5 (by norm_num)
  rw [hu] at e1 e2 e3 e4 e5 e6
  have hqP := acp_q_real r2' r4' r6' hh hh0 e1 e2 e3 e4 e5 e6
  have hqP' : |val (acpPolyM m W h) - acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤
      12 / 10 / 2 ^ 52 * (val h * val h) ∧
      |acpPolyR (c2 : ℝ) c4 c6 (val h)| ≤ 376 / 1000 * (val h * val h) := by
    rw [← v2, ← v4, ← v6]; exact hqP
  have g6' : Fin64 (acpPolyM m W h) := g6
  have a6' : |val (acpPolyM m W h)| ≤ _ := a6
  obtain ⟨g7, e7, a7⟩ := rm_mul m hf g6' hh1 a6' (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rm_add m hf g7 hh1 a7 (by norm_num)
  obtain ⟨g9, e9, -⟩ := rm_add m hTf g8 hT a8 (by norm_num)
  rw [hu] at e7 e8 e9
  refine ⟨g9, ?_⟩
  refine acp_y_real hh hh0 hqP'.1 hqP'.2 e7 e8 ?_
  by_cases hT0 : val T = 0
  · left
    refine ⟨hT0, ?_⟩
    have := (addM_exact m hTf g8 (by rw [hT0, zero_add]; exact a8.trans (by norm_num))
      (by rw [hT0, zero_add]; exact onGrid_val g8)).2
    rw [this, hT0, zero_add]
  · exact Or.inr ⟨hT0, e9⟩

end Mathri.Atan
