/-
The series of `Mathri.Log2.ddLog2` on real numbers: `zh·(h + l)`, from Horner's scheme run with the
coefficient words (`C₁ … C₆` double-doubles, `q₇ … q₁₂` doubles) and one error per step, is within
`2^-101` of `log2(1 + zh)` for `|zh| ≤ 1/255` (`ddl_series`).

* The steps: the tail `q` within `2^-53` of its Horner value, each double-double step within
  `2^-100`; the errors are damped by `|zh|` at every step.
* The coefficients: `Cₖ·k·ln 2` within `2^-104` of `(-1)^(k+1)` (`2^-50` for `q₇ … q₁₂`), so the
  polynomial is within `2^-105` of the first 12 terms of `log(1 + zh)`.
* The series' remainder is below `|zh|^13/(1 - |zh|) < 2^-103`.
-/
module

public import Mathri.Real.Log2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F64

/-- The remainder of 12 terms of `log(1 + z)`. -/
private theorem ddl_trunc {z : ℝ} (hz : |z| ≤ 1 / 255) :
    |Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 +
      z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 - z ^ 12 / 12)| ≤
      1 / 2 ^ 103 := by
  have h := Mathri.Real.log_one_add_taylor (hz.trans_lt (by norm_num)) 12
  have e : ∑ i ∈ Finset.range 12, (-1 : ℝ) ^ i * z ^ (i + 1) / (i + 1) =
      z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 +
      z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 - z ^ 12 / 12 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  rw [e] at h
  refine h.trans ?_
  have h13 : |z| ^ 13 ≤ (1 / 255) ^ 13 := pow_le_pow_left₀ (abs_nonneg _) hz 13
  have hd : (254 / 255 : ℝ) ≤ 1 - |z| := by linarith only [hz]
  rw [div_le_iff₀ (by linarith only [hd])]
  have h2 : (1 / 2 ^ 103 : ℝ) * (254 / 255) ≤ 1 / 2 ^ 103 * (1 - |z|) :=
    mul_le_mul_of_nonneg_left hd (by norm_num)
  have h3 : ((1 : ℝ) / 255) ^ 13 ≤ 1 / 2 ^ 103 * (254 / 255) := by norm_num
  linarith only [h13, h2, h3]

private theorem abs_add6 (a b c d e f : ℝ) :
    |a + b + c + d + e + f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := by
  have h1 := abs_add4 a b c d
  have h2 := abs_add_le (a + b + c + d) e
  have h3 := abs_add_le (a + b + c + d + e) f
  linarith only [h1, h2, h3]

/-- One term `D·z^k/k` of the coefficient error. -/
private theorem ddl_term {D z ε : ℝ} (k : ℕ) (hk : 0 < k) (hD : |D| ≤ ε) (hz : |z| ≤ 1 / 255) :
    |D / k * z ^ k| ≤ ε * (1 / 255) ^ k := by
  rw [abs_mul, abs_div, abs_pow, Nat.abs_cast]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : |D| / k ≤ ε := (div_le_self (abs_nonneg _) hk').trans hD
  exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) hz k) (by positivity)
    ((abs_nonneg _).trans hD)

/-- The coefficient error: `ln 2·Σ Cₖ zᵏ` against the first 12 terms of `log(1 + z)`. -/
private theorem ddl_coef {L z C1 C2 C3 C4 C5 C6 q7 q8 q9 q10 q11 q12 : ℝ} (hz : |z| ≤ 1 / 255)
    (d1 : |C1 * 1 * L - 1| ≤ 1 / 2 ^ 104) (d2 : |C2 * 2 * L + 1| ≤ 1 / 2 ^ 104)
    (d3 : |C3 * 3 * L - 1| ≤ 1 / 2 ^ 104) (d4 : |C4 * 4 * L + 1| ≤ 1 / 2 ^ 104)
    (d5 : |C5 * 5 * L - 1| ≤ 1 / 2 ^ 104) (d6 : |C6 * 6 * L + 1| ≤ 1 / 2 ^ 104)
    (d7 : |q7 * 7 * L - 1| ≤ 1 / 2 ^ 50) (d8 : |q8 * 8 * L + 1| ≤ 1 / 2 ^ 50)
    (d9 : |q9 * 9 * L - 1| ≤ 1 / 2 ^ 50) (d10 : |q10 * 10 * L + 1| ≤ 1 / 2 ^ 50)
    (d11 : |q11 * 11 * L - 1| ≤ 1 / 2 ^ 50) (d12 : |q12 * 12 * L + 1| ≤ 1 / 2 ^ 50) :
    |L * (z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * (C6 + z * (q7 + z * (q8 +
      z * (q9 + z * (q10 + z * (q11 + z * q12)))))))))))) -
      (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 +
        z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 - z ^ 12 / 12)| ≤
      1 / 2 ^ 105 := by
  have e : L * (z * (C1 + z * (C2 + z * (C3 + z * (C4 + z * (C5 + z * (C6 + z * (q7 + z * (q8 +
      z * (q9 + z * (q10 + z * (q11 + z * q12)))))))))))) -
      (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 +
        z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 - z ^ 12 / 12) =
      ((C1 * 1 * L - 1) / (1 : ℕ) * z ^ 1 + (C2 * 2 * L + 1) / (2 : ℕ) * z ^ 2 +
        (C3 * 3 * L - 1) / (3 : ℕ) * z ^ 3 + (C4 * 4 * L + 1) / (4 : ℕ) * z ^ 4 +
        (C5 * 5 * L - 1) / (5 : ℕ) * z ^ 5 + (C6 * 6 * L + 1) / (6 : ℕ) * z ^ 6) +
      ((q7 * 7 * L - 1) / (7 : ℕ) * z ^ 7 + (q8 * 8 * L + 1) / (8 : ℕ) * z ^ 8 +
        (q9 * 9 * L - 1) / (9 : ℕ) * z ^ 9 + (q10 * 10 * L + 1) / (10 : ℕ) * z ^ 10 +
        (q11 * 11 * L - 1) / (11 : ℕ) * z ^ 11 + (q12 * 12 * L + 1) / (12 : ℕ) * z ^ 12) := by
    push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans
    ((add_le_add (abs_add6 _ _ _ _ _ _) (abs_add6 _ _ _ _ _ _)).trans ?_)
  have t1 := ddl_term 1 (by norm_num) d1 hz
  have t2 := ddl_term 2 (by norm_num) d2 hz
  have t3 := ddl_term 3 (by norm_num) d3 hz
  have t4 := ddl_term 4 (by norm_num) d4 hz
  have t5 := ddl_term 5 (by norm_num) d5 hz
  have t6 := ddl_term 6 (by norm_num) d6 hz
  have t7 := ddl_term 7 (by norm_num) d7 hz
  have t8 := ddl_term 8 (by norm_num) d8 hz
  have t9 := ddl_term 9 (by norm_num) d9 hz
  have t10 := ddl_term 10 (by norm_num) d10 hz
  have t11 := ddl_term 11 (by norm_num) d11 hz
  have t12 := ddl_term 12 (by norm_num) d12 hz
  linarith only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]

/-- One step of the chain: an error `e` of the step plus `|z|` times the error before. -/
private theorem ddl_step {S C z P E e : ℝ} (hs : |S - (C + z * E)| ≤ e) (hz : |z| ≤ 1 / 255)
    {D : ℝ} (hE : |E - P| ≤ D) : |S - (C + z * P)| ≤ e + D / 255 := by
  have h : S - (C + z * P) = (S - (C + z * E)) + z * (E - P) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  have := pm hz hE
  linarith only [hs, this]

/-- **The series**: `zh·S₁` within `2^-101` of `log2(1 + zh)`. -/
theorem ddl_series {z C1 C2 C3 C4 C5 C6 q7 q8 q9 q10 q11 q12 q S1 S2 S3 S4 S5 S6 : ℝ}
    (hz : |z| ≤ 1 / 255)
    (d1 : |C1 * 1 * Real.log 2 - 1| ≤ 1 / 2 ^ 104) (d2 : |C2 * 2 * Real.log 2 + 1| ≤ 1 / 2 ^ 104)
    (d3 : |C3 * 3 * Real.log 2 - 1| ≤ 1 / 2 ^ 104) (d4 : |C4 * 4 * Real.log 2 + 1| ≤ 1 / 2 ^ 104)
    (d5 : |C5 * 5 * Real.log 2 - 1| ≤ 1 / 2 ^ 104) (d6 : |C6 * 6 * Real.log 2 + 1| ≤ 1 / 2 ^ 104)
    (d7 : |q7 * 7 * Real.log 2 - 1| ≤ 1 / 2 ^ 50) (d8 : |q8 * 8 * Real.log 2 + 1| ≤ 1 / 2 ^ 50)
    (d9 : |q9 * 9 * Real.log 2 - 1| ≤ 1 / 2 ^ 50)
    (d10 : |q10 * 10 * Real.log 2 + 1| ≤ 1 / 2 ^ 50)
    (d11 : |q11 * 11 * Real.log 2 - 1| ≤ 1 / 2 ^ 50)
    (d12 : |q12 * 12 * Real.log 2 + 1| ≤ 1 / 2 ^ 50)
    (eT : |q - (q7 + z * (q8 + z * (q9 + z * (q10 + z * (q11 + z * q12)))))| ≤ 1 / 2 ^ 53)
    (e6 : |S6 - (C6 + z * q)| ≤ 1 / 2 ^ 100) (e5 : |S5 - (C5 + z * S6)| ≤ 1 / 2 ^ 100)
    (e4 : |S4 - (C4 + z * S5)| ≤ 1 / 2 ^ 100) (e3 : |S3 - (C3 + z * S4)| ≤ 1 / 2 ^ 100)
    (e2 : |S2 - (C2 + z * S3)| ≤ 1 / 2 ^ 100) (e1 : |S1 - (C1 + z * S2)| ≤ 1 / 2 ^ 100) :
    |z * S1 - Real.logb 2 (1 + z)| ≤ 1 / 2 ^ 101 := by
  set T := q7 + z * (q8 + z * (q9 + z * (q10 + z * (q11 + z * q12)))) with hT
  set P6 := C6 + z * T with hP6
  set P5 := C5 + z * P6 with hP5
  set P4 := C4 + z * P5 with hP4
  set P3 := C3 + z * P4 with hP3
  set P2 := C2 + z * P3 with hP2
  set P1 := C1 + z * P2 with hP1
  have f6 := ddl_step e6 hz eT
  have f5 := ddl_step e5 hz f6
  have f4 := ddl_step e4 hz f5
  have f3 := ddl_step e3 hz f4
  have f2 := ddl_step e2 hz f3
  have f1 := ddl_step e1 hz f2
  have hE1 : |S1 - P1| ≤ 1 / 2 ^ 95 := by norm_num at f1 ⊢; linarith only [f1]
  have hL1 := Mathri.Real.log2_gt
  have hL2 := Mathri.Real.log2_lt
  have hC := ddl_coef (L := Real.log 2) hz d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12
  have htr := ddl_trunc hz
  have hP : Real.log 2 * (z * P1) = Real.log 2 * (z * (C1 + z * (C2 + z * (C3 + z * (C4 +
      z * (C5 + z * (C6 + z * (q7 + z * (q8 + z * (q9 + z * (q10 + z * (q11 +
      z * q12)))))))))))) := rfl
  rw [← hP] at hC
  -- multiply out by `ln 2`
  have hm : |Real.log 2 * (z * S1) - Real.log (1 + z)| ≤ 5 / 2 ^ 104 := by
    have e : Real.log 2 * (z * S1) - Real.log (1 + z) = Real.log 2 * (z * (S1 - P1)) +
        (Real.log 2 * (z * P1) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 -
          z ^ 6 / 6 + z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 -
          z ^ 12 / 12)) -
        (Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5 - z ^ 6 / 6 +
          z ^ 7 / 7 - z ^ 8 / 8 + z ^ 9 / 9 - z ^ 10 / 10 + z ^ 11 / 11 - z ^ 12 / 12)) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    have hzE := pm hz hE1
    have hL : |Real.log 2| ≤ 6932 / 10000 := by
      rw [abs_of_pos Mathri.Real.log2_pos]; exact hL2.le
    have hm := pm hL hzE
    linarith only [hm, hC, htr]
  have e : z * S1 - Real.logb 2 (1 + z) =
      (Real.log 2 * (z * S1) - Real.log (1 + z)) / Real.log 2 := by
    rw [Mathri.Real.logb2_eq]; field_simp
  rw [e, abs_div, abs_of_pos Mathri.Real.log2_pos, div_le_iff₀ Mathri.Real.log2_pos]
  have : (1 : ℝ) / 2 ^ 101 * (6931 / 10000) ≤ 1 / 2 ^ 101 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hL1.le (by norm_num)
  linarith only [hm, this]

end Mathri.Log2
