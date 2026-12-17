/-
The error of the table path of the binary32 `exp10m1` kernel, on reals.

With `A = TH[j]·2^e` (exact), `τ = 2^(j/64)/TH[j] - 1`, `G = 2^ρ - 1` and `F = A(1 + τ)(1 + G) - 1`:

    q ≈ G (`q_err`),  w = q + TL,  b = A·w,  d = A - 1,  y = d + b      (`core_total`)

each operation rounded in the caller's mode. `|F| ≥ 1/32` (`|x| ≥ 2^-6`) bounds `A` and `A·|G|` by
multiples of `|F|`, so every error is relative to `|F|`.
-/
module

public import Mathri.Exp10m1.Real
public import Mathri.Real.Exp2
public import Mathri.F64.Mode
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem ln2_le : Real.log 2 ≤ 6932 / 10000 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
  linarith only [l2, this]

private theorem ln2_ge : 6931 / 10000 ≤ Real.log 2 := by
  obtain ⟨l1, -⟩ := Mathri.Real.ln2_mem
  have : (6931 / 10000 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  linarith only [l1, this]

/-- `|e^s - 1| ≤ |s| + s²` for `|s| ≤ 1`. -/
private theorem exp_sub_one_le {s : ℝ} (hs : |s| ≤ 1) : |Real.exp s - 1| ≤ |s| + |s| * |s| := by
  have h := Real.abs_exp_sub_one_sub_id_le hs
  have e : Real.exp s - 1 = (Real.exp s - 1 - s) + s := by ring
  rw [e]
  have hA0 := abs_add_le (Real.exp s - 1 - s) s
  have h2 : s ^ 2 = |s| * |s| := by rw [sq, abs_mul_abs_self]
  linarith only [h, h2, hA0]

/-- On `|ρ| ≤ 1/63`: `|2^ρ - 1| ≤ 1/89`, and `|2^ρ - 1| ≥ 0.68·|ρ|`. -/
theorem two_rpow_G {ρ : ℝ} (hρ : |ρ| ≤ 1 / 63) :
    |(2 : ℝ) ^ ρ - 1| ≤ 1 / 89 ∧ 68 / 100 * |ρ| ≤ |(2 : ℝ) ^ ρ - 1| := by
  have hL0 := Mathri.Real.log2_pos
  have h1 := ln2_le
  have h2 := ln2_ge
  rw [Mathri.Real.two_rpow_eq]
  have hs : |ρ * Real.log 2| = |ρ| * Real.log 2 := by rw [abs_mul, abs_of_pos hL0]
  have hρ0 := abs_nonneg ρ
  have hsb : |ρ| * Real.log 2 ≤ 1 / 63 * (6932 / 10000) := mul_le_mul hρ h1 hL0.le (by norm_num)
  constructor
  · have hx := exp_sub_one_le (s := ρ * Real.log 2) (by rw [hs]; linarith only [hsb])
    rw [hs] at hx
    have h3 : |ρ| * Real.log 2 * (|ρ| * Real.log 2) ≤
        1 / 63 * (6932 / 10000) * (1 / 63 * (6932 / 10000)) :=
      mul_le_mul hsb hsb (by positivity) (by norm_num)
    have hc : (1 / 63 * (6932 / 10000) + 1 / 63 * (6932 / 10000) * (1 / 63 * (6932 / 10000)) : ℝ) ≤
      1 / 89 := by norm_num
    linarith only [hc, h3, hx, hsb]
  · have := exp_sub_one_abs_ge (ρ * Real.log 2)
    rw [hs] at this
    have h4 : 68 / 100 * |ρ| * (1 + |ρ| * Real.log 2) ≤ |ρ| * Real.log 2 := by
      have : 68 / 100 * (1 + 1 / 63 * (6932 / 10000)) ≤ (6931 / 10000 : ℝ) := by norm_num
      have h5 : 68 / 100 * (1 + |ρ| * Real.log 2) ≤ Real.log 2 := by linarith only [this, hsb, h2]
      have := mul_le_mul_of_nonneg_left h5 hρ0
      linarith only [this]
    have h6 : 68 / 100 * |ρ| ≤ |ρ| * Real.log 2 / (1 + |ρ| * Real.log 2) := by
      rw [le_div_iff₀ (by positivity)]; exact h4
    linarith only [h6, this]

/-- `|2^r - 2^ρ| ≤ 0.71·|r - ρ|` for `|ρ| ≤ 1/63` and `|r - ρ| ≤ 2^-50`. -/
theorem two_rpow_lip {r ρ : ℝ} (hρ : |ρ| ≤ 1 / 63) (hd : |r - ρ| ≤ 1 / 2 ^ 50) :
    |(2 : ℝ) ^ r - 2 ^ ρ| ≤ 71 / 100 * |r - ρ| := by
  have hL0 := Mathri.Real.log2_pos
  have h1 := ln2_le
  have hG := (two_rpow_G hρ).1
  have hp : (2 : ℝ) ^ ρ ≤ 1 + 1 / 89 := by
    have := (abs_le.1 hG).2; linarith only [this]
  have hp0 : 0 < (2 : ℝ) ^ ρ := Mathri.Real.two_rpow_pos ρ
  have e : (2 : ℝ) ^ r - 2 ^ ρ = 2 ^ ρ * (2 ^ (r - ρ) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add]; ring_nf
  rw [e, abs_mul, abs_of_pos hp0, Mathri.Real.two_rpow_eq (r - ρ)]
  have hs : |(r - ρ) * Real.log 2| = |r - ρ| * Real.log 2 := by rw [abs_mul, abs_of_pos hL0]
  have hd0 := abs_nonneg (r - ρ)
  have hsb : |r - ρ| * Real.log 2 ≤ |r - ρ| * (6932 / 10000) :=
    mul_le_mul_of_nonneg_left h1 hd0
  have hsb' : |r - ρ| * (6932 / 10000) ≤ 1 / 2 ^ 50 := by nlinarith only [hd, hd0]
  have hE0 := exp_sub_one_le (s := (r - ρ) * Real.log 2) (by rw [hs]; linarith only [hsb, hsb'])
  rw [hs] at hE0
  have h3 : |r - ρ| * Real.log 2 * (|r - ρ| * Real.log 2) ≤ |r - ρ| * (6932 / 10000) * (1 / 2 ^ 50) :=
    mul_le_mul (hsb) (hsb.trans hsb') (by positivity) (by positivity)
  have h4 : |Real.exp ((r - ρ) * Real.log 2) - 1| ≤ |r - ρ| * (7 / 10) := by
    have : |r - ρ| * (6932 / 10000) * (1 / 2 ^ 50) ≤ |r - ρ| * (68 / 10000) := by
      have := mul_le_mul_of_nonneg_left (show (6932 / 10000 : ℝ) * (1 / 2 ^ 50) ≤ 68 / 10000 by
        norm_num) hd0
      linarith only [this]
    linarith only [this, h3, hsb, hE0]
  have h5 := mul_le_mul hp h4 (abs_nonneg _) (by norm_num)
  have : (1 + 1 / 89) * (|r - ρ| * (7 / 10)) ≤ 71 / 100 * |r - ρ| := by nlinarith only [hd0]
  linarith only [h5, this]

/-- **The polynomial's result against `G = 2^ρ - 1`.** -/
theorem q_err {ρ r H P q : ℝ} (hρ : |ρ| ≤ 1 / 63) (hrρ : |r - ρ| ≤ |ρ| / 2 ^ 52 + 1 / 2 ^ 70)
    (hpoly : |r * H - ((2 : ℝ) ^ r - 1)| ≤ (1 / 2 ^ 54 + 1 / 2 ^ 80) * |r|)
    (hH : |P - H| ≤ 1 / 2 ^ 52) (hHb : |H| ≤ 7 / 10)
    (hq : |q - r * P| ≤ 1 / 2 ^ 52 * |r * P| + 2 * η) :
    |q - ((2 : ℝ) ^ ρ - 1)| ≤ 5 / 2 ^ 52 * |(2 : ℝ) ^ ρ - 1| + 1 / 2 ^ 68 := by
  have hη : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
  have hρ0 := abs_nonneg ρ
  have hGl := (two_rpow_G hρ).2
  have hd : |r - ρ| ≤ 1 / 2 ^ 50 := by
    have hρ52 : |ρ| / 2 ^ 52 ≤ 1 / 63 / 2 ^ 52 := by gcongr
    have : (1 : ℝ) / 63 / 2 ^ 52 + 1 / 2 ^ 70 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [hrρ, this, hρ52]
  have hlip := two_rpow_lip hρ hd
  have hr : |r| ≤ |ρ| + (|ρ| / 2 ^ 52 + 1 / 2 ^ 70) := by
    have := abs_sub_abs_le_abs_sub r ρ; linarith only [this, hrρ]
  have hr0 := abs_nonneg r
  have hP : |P| ≤ 71 / 100 := by
    have hPH0 := abs_sub_abs_le_abs_sub P H
    have : (1 : ℝ) / 2 ^ 52 ≤ 1 / 100 := by norm_num
    linarith only [this, hHb, hPH0, hH]
  have hrP : |r * P| ≤ 71 / 100 * |r| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hP hr0; linarith only [this]
  have hrPH : |r * P - r * H| ≤ |r| / 2 ^ 52 := by
    rw [← mul_sub, abs_mul]; have := mul_le_mul_of_nonneg_left hH hr0; linarith only [this]
  have e : q - ((2 : ℝ) ^ ρ - 1) = (q - r * P) + (r * P - r * H) + (r * H - ((2 : ℝ) ^ r - 1)) +
      ((2 : ℝ) ^ r - 2 ^ ρ) := by ring
  rw [e]
  have a1 := abs_add_le ((q - r * P) + (r * P - r * H) + (r * H - ((2 : ℝ) ^ r - 1)))
    ((2 : ℝ) ^ r - 2 ^ ρ)
  have a2 := abs_add_le ((q - r * P) + (r * P - r * H)) (r * H - ((2 : ℝ) ^ r - 1))
  have a3 := abs_add_le (q - r * P) (r * P - r * H)
  have s1 : 1 / 2 ^ 52 * |r * P| ≤ 1 / 2 ^ 52 * (71 / 100 * |r|) :=
    mul_le_mul_of_nonneg_left hrP (by positivity)
  -- everything in terms of |ρ|
  have tot : |q - r * P| + |r * P - r * H| + |r * H - ((2 : ℝ) ^ r - 1)| + |(2 : ℝ) ^ r - 2 ^ ρ| ≤
      27 / 10 / 2 ^ 52 * |ρ| + 1 / 2 ^ 69 := by
    have s2 : (1 / 2 ^ 54 + 1 / 2 ^ 80) * |r| ≤ (1 / 2 ^ 54 + 1 / 2 ^ 80) *
        (|ρ| + (|ρ| / 2 ^ 52 + 1 / 2 ^ 70)) := mul_le_mul_of_nonneg_left hr (by positivity)
    have s3 : 1 / 2 ^ 52 * (71 / 100 * |r|) ≤ 1 / 2 ^ 52 * (71 / 100 *
        (|ρ| + (|ρ| / 2 ^ 52 + 1 / 2 ^ 70))) := by gcongr
    have s4 : |r| / 2 ^ 52 ≤ (|ρ| + (|ρ| / 2 ^ 52 + 1 / 2 ^ 70)) / 2 ^ 52 := by gcongr
    have s5 : 71 / 100 * |r - ρ| ≤ 71 / 100 * (|ρ| / 2 ^ 52 + 1 / 2 ^ 70) :=
      mul_le_mul_of_nonneg_left hrρ (by positivity)
    have : |ρ| / 2 ^ 52 / 2 ^ 52 ≤ |ρ| / 2 ^ 100 := by
      rw [div_div]; gcongr; norm_num
    nlinarith only [hq, s1, s3, hrPH, s4, hpoly, s2, hlip, s5, hη, hρ0, hρ]
  have : 27 / 10 / 2 ^ 52 * |ρ| ≤ 5 / 2 ^ 52 * |(2 : ℝ) ^ ρ - 1| := by
    have := mul_le_mul_of_nonneg_left hGl (show (0 : ℝ) ≤ 5 / 2 ^ 52 by positivity)
    nlinarith only [this, hρ0]
  linarith only [a1, a2, a3, tot, this]

/-- The sizes of `A`, `A·G`, `A·τ` and `A - 1` against `|F|`, `F = A(1 + τ)(1 + G) - 1`. -/
private theorem core_sizes {A τ G F : ℝ} (hA : 0 < A) (hF : F = A * (1 + τ) * (1 + G) - 1)
    (hF32 : 1 / 32 ≤ |F|) (hG : |G| ≤ 1 / 89) (hτ : |τ| ≤ 1 / 2 ^ 52) :
    A ≤ 34 * |F| ∧ A * |G| ≤ 39 / 100 * |F| ∧ A * |τ| ≤ 34 / 2 ^ 52 * |F| ∧
      A * (|τ| * |G|) ≤ 39 / 100 / 2 ^ 52 * |F| ∧ |A - 1| ≤ 14 / 10 * |F| := by
  set φ := |F| with hφ
  have hφ0 : 0 ≤ φ := abs_nonneg F
  have hG0 := abs_nonneg G
  have hτ0 := abs_nonneg τ
  -- A ≤ 34|F|, A|G| ≤ 0.39|F|
  have hτG : 98 / 100 ≤ (1 + τ) * (1 + G) := by
    obtain ⟨t1, t2⟩ := abs_le.1 hτ
    obtain ⟨g1, g2⟩ := abs_le.1 hG
    nlinarith only [t1, t2, g1, g2]
  have hA34 : A ≤ 34 * φ := by
    have h1 : A * (98 / 100) ≤ F + 1 := by
      have := mul_le_mul_of_nonneg_left hτG hA.le; rw [hF]; linarith only [this]
    have h2 : F ≤ φ := le_abs_self F
    linarith only [h1, h2, hF32]
  have hAG : A * |G| ≤ 39 / 100 * φ := by
    have h1 := mul_le_mul hA34 hG hG0 (by positivity)
    have h2 : 34 * φ * (1 / 89) ≤ 39 / 100 * φ := by nlinarith only [hφ0]
    linarith only [h1, h2]
  have hAτ : A * |τ| ≤ 34 / 2 ^ 52 * φ := by
    have := mul_le_mul hA34 hτ hτ0 (by positivity); linarith only [this]
  have hAτG : A * (|τ| * |G|) ≤ 39 / 100 / 2 ^ 52 * φ := by
    have h1 : A * (|τ| * |G|) = (A * |G|) * |τ| := by ring
    rw [h1]
    have := mul_le_mul hAG hτ hτ0 (by positivity); linarith only [this]
  -- |A - 1| ≤ 1.4|F|
  have hA1 : |A - 1| ≤ 14 / 10 * φ := by
    have e : A - 1 = F - (A * τ + A * G + A * (τ * G)) := by rw [hF]; ring
    rw [e]
    have b1 : |A * τ| = A * |τ| := by rw [abs_mul, abs_of_pos hA]
    have b2 : |A * G| = A * |G| := by rw [abs_mul, abs_of_pos hA]
    have b3 : |A * (τ * G)| = A * (|τ| * |G|) := by rw [abs_mul, abs_of_pos hA, abs_mul]
    have c1 := abs_sub F (A * τ + A * G + A * (τ * G))
    have c2 := abs_add_le (A * τ + A * G) (A * (τ * G))
    have c3 := abs_add_le (A * τ) (A * G)
    have : (34 : ℝ) / 2 ^ 52 * φ + 39 / 100 / 2 ^ 52 * φ ≤ 1 / 100 * φ := by nlinarith only [hφ0]
    linarith only [b1, b2, b3, hAG, hAτ, hAτG, c1, c2, c3, this]
  exact ⟨hA34, hAG, hAτ, hAτG, hA1⟩

/-- **The last operations against `F = A(1 + τ)(1 + G) - 1`.** -/
theorem core_total {A τ tl G F q w b d y : ℝ} (hA : 0 < A) (hF : F = A * (1 + τ) * (1 + G) - 1)
    (hF32 : 1 / 32 ≤ |F|) (hG : |G| ≤ 1 / 89) (hτ : |τ| ≤ 1 / 2 ^ 52) (htl : |tl - τ| ≤ 1 / 2 ^ 99)
    (hqG : |q - G| ≤ 5 / 2 ^ 52 * |G| + 1 / 2 ^ 68)
    (hw : |w - (q + tl)| ≤ 1 / 2 ^ 52 * |q + tl| + 2 * η)
    (hb : |b - A * w| ≤ 1 / 2 ^ 52 * |A * w| + 2 * η)
    (hd : |d - (A - 1)| ≤ 1 / 2 ^ 52 * |A - 1| + 2 * η)
    (hy : |y - (d + b)| ≤ 1 / 2 ^ 52 * |d + b| + 2 * η) :
    |y - F| ≤ 1 / 2 ^ 49 * |F| := by
  set φ := |F| with hφ
  have hη : 2 * η ≤ φ / 2 ^ 1000 := by
    have : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
    have h2 : (1 : ℝ) / 2 ^ 1074 ≤ 1 / 32 / 2 ^ 1000 := by norm_num
    have h3 : 1 / 32 / 2 ^ 1000 ≤ φ / 2 ^ 1000 := by gcongr
    linarith only [this, h2, h3]
  have hφ0 : 0 ≤ φ := abs_nonneg F
  have hG0 := abs_nonneg G
  have hτ0 := abs_nonneg τ
  obtain ⟨hA34, hAG, hAτ, hAτG, hA1⟩ := core_sizes hA hF hF32 hG hτ
  -- w against G + τ
  have hq : |q + tl| ≤ |G| + 6 / 2 ^ 52 := by
    have e : q + tl = G + ((q - G) + (tl - τ) + τ) := by ring
    rw [e]
    have a1 := abs_add_le G ((q - G) + (tl - τ) + τ)
    have a2 := abs_add_le ((q - G) + (tl - τ)) τ
    have a3 := abs_add_le (q - G) (tl - τ)
    have a4 : 5 / 2 ^ 52 * |G| ≤ 5 / 2 ^ 52 * (1 / 89) := mul_le_mul_of_nonneg_left hG (by positivity)
    have a5 : (5 : ℝ) / 2 ^ 52 * (1 / 89) + 1 / 2 ^ 68 + 1 / 2 ^ 99 + 1 / 2 ^ 52 ≤ 6 / 2 ^ 52 := by
      norm_num
    linarith only [a1, a2, a3, a4, a5, hqG, htl, hτ]
  have hwG : |w - (G + τ)| ≤ 61 / 10 / 2 ^ 52 * |G| + 1 / 2 ^ 66 + 2 * η := by
    have e : w - (G + τ) = (w - (q + tl)) + (q - G) + (tl - τ) := by ring
    rw [e]
    have a1 := abs_add_le ((w - (q + tl)) + (q - G)) (tl - τ)
    have a2 := abs_add_le (w - (q + tl)) (q - G)
    have s1 : 1 / 2 ^ 52 * |q + tl| ≤ 1 / 2 ^ 52 * (|G| + 6 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have a3 : (1 : ℝ) / 2 ^ 52 * (6 / 2 ^ 52) + 1 / 2 ^ 68 + 1 / 2 ^ 99 ≤ 1 / 2 ^ 66 := by norm_num
    linarith only [a1, a2, s1, a3, hw, hqG, htl, hG0]
  have hAwG : A * |w - (G + τ)| ≤ 24 / 10 / 2 ^ 52 * φ + 2 * η * A := by
    have h1 := mul_le_mul_of_nonneg_left hwG hA.le
    have h2 : A * (61 / 10 / 2 ^ 52 * |G|) ≤ 61 / 10 / 2 ^ 52 * (39 / 100 * φ) := by
      have := mul_le_mul_of_nonneg_left hAG (show (0 : ℝ) ≤ 61 / 10 / 2 ^ 52 by positivity)
      linarith only [this]
    have h3 : A * (1 / 2 ^ 66) ≤ 34 * φ / 2 ^ 66 := by
      have := mul_le_mul_of_nonneg_right hA34 (show (0 : ℝ) ≤ 1 / 2 ^ 66 by positivity)
      linarith only [this]
    have : 61 / 10 / 2 ^ 52 * (39 / 100 * φ) + 34 * φ / 2 ^ 66 ≤ 24 / 10 / 2 ^ 52 * φ := by
      nlinarith only [hφ0]
    have e : A * (61 / 10 / 2 ^ 52 * |G| + 1 / 2 ^ 66 + 2 * η) =
        A * (61 / 10 / 2 ^ 52 * |G|) + A * (1 / 2 ^ 66) + 2 * η * A := by ring
    linarith only [h1, h2, h3, this, e]
  have hηA : 2 * η * A ≤ φ / 2 ^ 900 := by
    have h0 : 2 * η ≤ 1 / 2 ^ 1074 := by unfold η; norm_num
    have c1 := mul_le_mul h0 hA34 hA.le (by norm_num)
    have : 1 / 2 ^ 1074 * (34 * φ) ≤ φ / 2 ^ 900 := by nlinarith only [hφ0]
    linarith only [this, c1]
  -- A|w| ≤ 0.4|F|
  have hAw : |A * w| ≤ 4 / 10 * φ := by
    have h1 : |w| ≤ |G| + |τ| + |w - (G + τ)| := by
      have a1 := abs_add_le (G + τ) (w - (G + τ))
      rw [show G + τ + (w - (G + τ)) = w by ring] at a1
      have a2 := abs_add_le G τ
      linarith only [a1, a2]
    rw [abs_mul, abs_of_pos hA]
    have c1 := mul_le_mul_of_nonneg_left h1 hA.le
    rw [mul_add, mul_add] at c1
    have : (39 / 100 : ℝ) * φ + 34 / 2 ^ 52 * φ + (24 / 10 / 2 ^ 52 * φ + φ / 2 ^ 900) ≤
        4 / 10 * φ := by nlinarith only [hφ0]
    linarith only [this, c1, hAG, hAτ, hAwG, hηA]
  -- b against A(G + τ + τG)
  have hbE : |b - A * (G + τ + τ * G)| ≤ 32 / 10 / 2 ^ 52 * φ + 2 * φ / 2 ^ 900 := by
    have e : b - A * (G + τ + τ * G) = (b - A * w) + A * (w - (G + τ)) - A * (τ * G) := by ring
    rw [e]
    have a1 := abs_sub ((b - A * w) + A * (w - (G + τ))) (A * (τ * G))
    have a2 := abs_add_le (b - A * w) (A * (w - (G + τ)))
    have b1 : |A * (w - (G + τ))| = A * |w - (G + τ)| := by rw [abs_mul, abs_of_pos hA]
    have b2 : |A * (τ * G)| = A * (|τ| * |G|) := by rw [abs_mul, abs_of_pos hA, abs_mul]
    have s1 : 1 / 2 ^ 52 * |A * w| ≤ 1 / 2 ^ 52 * (4 / 10 * φ) :=
      mul_le_mul_of_nonneg_left hAw (by positivity)
    have a3 : (1 : ℝ) / 2 ^ 52 * (4 / 10 * φ) + φ / 2 ^ 1000 + (24 / 10 / 2 ^ 52 * φ + φ / 2 ^ 900) +
        39 / 100 / 2 ^ 52 * φ ≤ 32 / 10 / 2 ^ 52 * φ + 2 * φ / 2 ^ 900 := by nlinarith only [hφ0]
    linarith only [a1, a2, b1, b2, s1, a3, hb, hη, hAwG, hηA, hAτG]
  have hdE : |d - (A - 1)| ≤ 14 / 10 / 2 ^ 52 * φ + φ / 2 ^ 1000 := by
    have a1 := mul_le_mul_of_nonneg_left hA1 (show (0 : ℝ) ≤ 1 / 2 ^ 52 by positivity)
    have a2 : (1 : ℝ) / 2 ^ 52 * (14 / 10 * φ) = 14 / 10 / 2 ^ 52 * φ := by ring
    linarith only [a1, a2, hd, hη]
  have hE : |d + b - F| ≤ 46 / 10 / 2 ^ 52 * φ + 3 * φ / 2 ^ 900 := by
    have e : d + b - F = (d - (A - 1)) + (b - A * (G + τ + τ * G)) := by rw [hF]; ring
    rw [e]
    have a1 := abs_add_le (d - (A - 1)) (b - A * (G + τ + τ * G))
    have a2 : φ / 2 ^ 1000 ≤ φ / 2 ^ 900 := by
      apply div_le_div_of_nonneg_left hφ0 (by positivity); norm_num
    linarith only [a1, a2, hdE, hbE]
  have hdb : |d + b| ≤ φ + (46 / 10 / 2 ^ 52 * φ + 3 * φ / 2 ^ 900) := by
    have a1 := abs_sub_abs_le_abs_sub (d + b) F; linarith only [a1, hE]
  have e : y - F = (y - (d + b)) + (d + b - F) := by ring
  rw [e]
  have a1 := abs_add_le (y - (d + b)) (d + b - F)
  have s1 : 1 / 2 ^ 52 * |d + b| ≤ 1 / 2 ^ 52 * (φ + (46 / 10 / 2 ^ 52 * φ + 3 * φ / 2 ^ 900)) :=
    mul_le_mul_of_nonneg_left hdb (by positivity)
  have a2 : 1 / 2 ^ 52 * (φ + (46 / 10 / 2 ^ 52 * φ + 3 * φ / 2 ^ 900)) + φ / 2 ^ 1000 +
      (46 / 10 / 2 ^ 52 * φ + 3 * φ / 2 ^ 900) ≤ 1 / 2 ^ 49 * φ := by nlinarith only [hφ0]
  linarith only [a1, s1, a2, hy, hη, hE]

end Mathri.Exp10m1
