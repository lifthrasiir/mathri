/-
Facts about `2^x - 1` for the error analyses of `exp2m1`:

* `abs_two_rpow_sub_one_le`: `|2^r - 1| ≤ 0.71·|r|` for `|r| ≤ 1/64`;
* `abs_le_two_rpow_sub_one`: `|d| ≤ 1.5·|2^d - 1|` for `|d| ≤ 1/64`;
* `two_rpow_le_abs_sub_one`: `2^X ≤ 190·|2^X - 1|` for `|X| ≥ 1/128`: away from `0`, `2^x - 1`
  is no smaller than `2^x` by more than that factor;
* `two_rpow_small`: `2^r` between `0.988` and `1.012` for `|r| ≤ 1/64`;
* `poly7_approx`: `z·(c1 + c2·z + … + c7·z^6)` within `(D + 2^-60)·|z|` of `2^z - 1` for
  `|z| ≤ 1/64`, when the weighted errors of the coefficients against Taylor's are at most `D`
  (a rational check, `Poly7OK`).
-/
module

public import Mathri.Real.Exp2
public import Mathri.Exp2.F64.Table

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.Real

private theorem L_bounds : 6931 / 10000 ≤ Real.log 2 ∧ Real.log 2 ≤ 6932 / 10000 := by
  obtain ⟨h1, h2⟩ := ln2_mem
  constructor
  · refine le_trans ?_ h1; unfold ln2Lo; norm_num
  · refine h2.trans ?_; unfold ln2Hi; norm_num

/-- `|2^r - 1| ≤ 0.71·|r|` for `|r| ≤ 1/64`. -/
theorem abs_two_rpow_sub_one_le {r : ℝ} (hr : |r| ≤ 1 / 64) : |(2 : ℝ) ^ r - 1| ≤ 71 / 100 * |r| := by
  obtain ⟨l1, l2⟩ := L_bounds
  set t := r * Real.log 2 with ht
  have hta : |t| = |r| * Real.log 2 := by
    rw [ht, abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < Real.log 2)]
  have ht1 : |t| ≤ 1 := by rw [hta]; nlinarith [abs_nonneg r]
  have h := Real.abs_exp_sub_one_sub_id_le ht1
  rw [two_rpow_eq, ← ht]
  have e : Real.exp t - 1 = (Real.exp t - 1 - t) + t := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [← sq_abs t, hta] at h
  rw [hta]
  have h0 := abs_nonneg r
  have a : (|r| * Real.log 2) ^ 2 ≤ |r| * (1 / 64 * (6932 / 10000) ^ 2) := by
    have b : (|r| * Real.log 2) ^ 2 = |r| * (|r| * Real.log 2 ^ 2) := by ring
    rw [b]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have c : Real.log 2 ^ 2 ≤ (6932 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith only [l1]) l2 2
    exact mul_le_mul hr c (by positivity) (by norm_num)
  have c : |r| * Real.log 2 ≤ |r| * (6932 / 10000) := mul_le_mul_of_nonneg_left l2 h0
  nlinarith

/-- `|d| ≤ 1.5·|2^d - 1|` for `|d| ≤ 1/64`. -/
theorem abs_le_two_rpow_sub_one {d : ℝ} (hd : |d| ≤ 1 / 64) : |d| ≤ 3 / 2 * |(2 : ℝ) ^ d - 1| := by
  obtain ⟨l1, l2⟩ := L_bounds
  set t := d * Real.log 2 with ht
  have hta : |t| = |d| * Real.log 2 := by
    rw [ht, abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < Real.log 2)]
  have ht1 : |t| ≤ 1 := by rw [hta]; nlinarith [abs_nonneg d]
  have h := Real.abs_exp_sub_one_sub_id_le ht1
  rw [two_rpow_eq, ← ht]
  have e : t = (Real.exp t - 1) - (Real.exp t - 1 - t) := by ring
  have h2 : |t| ≤ |Real.exp t - 1| + t ^ 2 := by
    calc |t| = |(Real.exp t - 1) - (Real.exp t - 1 - t)| := by rw [← e]
      _ ≤ |Real.exp t - 1| + |Real.exp t - 1 - t| := abs_sub _ _
      _ ≤ |Real.exp t - 1| + t ^ 2 := by linarith only [h]
  rw [← sq_abs t, hta] at h2
  have h0 := abs_nonneg d
  have a : (|d| * Real.log 2) ^ 2 ≤ |d| * (1 / 64 * (6932 / 10000) ^ 2) := by
    have b : (|d| * Real.log 2) ^ 2 = |d| * (|d| * Real.log 2 ^ 2) := by ring
    rw [b]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have c : Real.log 2 ^ 2 ≤ (6932 / 10000) ^ 2 := pow_le_pow_left₀ (by linarith only [l1]) l2 2
    exact mul_le_mul hd c (by positivity) (by norm_num)
  have c : |d| * (6931 / 10000) ≤ |d| * Real.log 2 := mul_le_mul_of_nonneg_left l1 h0
  nlinarith

/-- `2^r` between `0.988` and `1.012` for `|r| ≤ 1/64`. -/
theorem two_rpow_small {r : ℝ} (hr : |r| ≤ 1 / 64) :
    988 / 1000 ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r ≤ 1012 / 1000 := by
  have h := abs_two_rpow_sub_one_le hr
  have h0 := abs_nonneg r
  constructor <;> [have := neg_abs_le ((2 : ℝ) ^ r - 1); have := le_abs_self ((2 : ℝ) ^ r - 1)] <;>
    linarith only [hr, h, this]

/-- **Away from `0`, `2^X ≤ 190·|2^X - 1|`.** -/
theorem two_rpow_le_abs_sub_one {X : ℝ} (hX : 1 / 128 ≤ |X|) :
    (2 : ℝ) ^ X ≤ 190 * |(2 : ℝ) ^ X - 1| := by
  obtain ⟨l1, l2⟩ := L_bounds
  -- 2^(-1/128) ≤ 1 - 1/190
  have hq : (2 : ℝ) ^ (-(1 / 128 : ℝ)) ≤ 1 - 1 / 190 := by
    have ht1 : |-(1 / 128 : ℝ) * Real.log 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    have h := Real.abs_exp_sub_one_sub_id_le ht1
    rw [two_rpow_eq]
    have := le_abs_self (Real.exp (-(1 / 128 : ℝ) * Real.log 2) - 1 - -(1 / 128) * Real.log 2)
    nlinarith
  have hpos := two_rpow_pos X
  rcases le_or_gt 0 X with h0 | h0
  · rw [abs_of_nonneg h0] at hX
    -- 2^-X ≤ 2^(-1/128), so 2^X·(1 - 1/190) ≤ 2^X - 1
    have h1 : (2 : ℝ) ^ (-X) ≤ 2 ^ (-(1 / 128 : ℝ)) := two_rpow_le (by linarith only [hX])
    have h2 : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
      rw [← two_rpow_add, add_neg_cancel, Real.rpow_zero]
    have h3 : (2 : ℝ) ^ X * (2 : ℝ) ^ (-X) ≤ 2 ^ X * (1 - 1 / 190) :=
      mul_le_mul_of_nonneg_left (h1.trans hq) hpos.le
    have h4 : 0 ≤ (2 : ℝ) ^ X - 1 := by linarith only [h2, h3]
    rw [abs_of_nonneg h4]; linarith only [h2, h3]
  · rw [abs_of_neg h0] at hX
    have h1 : (2 : ℝ) ^ X ≤ 2 ^ (-(1 / 128 : ℝ)) := two_rpow_le (by linarith only [hX])
    have h4 : (2 : ℝ) ^ X - 1 < 0 := by linarith only [hq, h1]
    have h5 : (2 : ℝ) ^ X ≤ 1 := by linarith only [h4]
    rw [abs_of_neg h4]; linarith only [hq, h1]

/-! ## The polynomial of degree 7 -/

/-- The weighted errors of `c1 … c7` against `L^i/i!` over `|z| ≤ 1/64`, at most `D`. -/
def Poly7OK (c1 c2 c3 c4 c5 c6 c7 D : ℚ) : Bool :=
  decide (Exp2.e64D c1 1 1 + (1 / 64) * Exp2.e64D c2 2 2 + (1 / 64) ^ 2 * Exp2.e64D c3 3 6 +
    (1 / 64) ^ 3 * Exp2.e64D c4 4 24 + (1 / 64) ^ 4 * Exp2.e64D c5 5 120 +
    (1 / 64) ^ 5 * Exp2.e64D c6 6 720 + (1 / 64) ^ 6 * Exp2.e64D c7 7 5040 ≤ D)

/-- The polynomial `c1 + c2·z + … + c7·z^6`. -/
def poly7 (c1 c2 c3 c4 c5 c6 c7 : ℝ) (z : ℝ) : ℝ :=
  c1 + z * (c2 + z * (c3 + z * (c4 + z * (c5 + z * (c6 + z * c7)))))

private theorem term {z : ℝ} (hz : |z| ≤ 1 / 64) (c : ℚ) (i j k : ℕ) (hj : j = i + 1) (hk : 0 < k)
    {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ j * ((c : ℝ) - L ^ j / k)| ≤ |z| * ((1 / 64) ^ i * (Exp2.e64D c j k : ℝ)) := by
  subst hj
  rw [abs_mul, abs_pow, pow_succ, mul_comm (|z| ^ i) |z|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg z)
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (Exp2.e64D_spec c (i + 1) k hk hL)
    (abs_nonneg _) (by positivity)

/-- The exponential against its Taylor polynomial of degree 7. -/
private theorem exp_taylor7 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
      t ^ 7 / 5040)| ≤ |t| ^ 8 * (1 / 35840) := by
  have h := Real.exp_bound ht (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  convert h using 2

/-- **The approximation**: `z·poly7(z)` within `(D + 2^-60)·|z|` of `2^z - 1` for `|z| ≤ 1/64`. -/
theorem poly7_approx {c1 c2 c3 c4 c5 c6 c7 D : ℚ} (h : Poly7OK c1 c2 c3 c4 c5 c6 c7 D = true)
    {z : ℝ} (hz : |z| ≤ 1 / 64) :
    |z * poly7 c1 c2 c3 c4 c5 c6 c7 z - ((2 : ℝ) ^ z - 1)| ≤ ((D : ℝ) + 1 / 2 ^ 60) * |z| := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  obtain ⟨l1, l2⟩ := L_bounds
  set L := Real.log 2 with hLd
  have hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi := ⟨h1, h2⟩
  unfold Poly7OK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have t1 := term hz c1 0 1 1 rfl (by norm_num) hL
  have t2 := term hz c2 1 2 2 rfl (by norm_num) hL
  have t3 := term hz c3 2 3 6 rfl (by norm_num) hL
  have t4 := term hz c4 3 4 24 rfl (by norm_num) hL
  have t5 := term hz c5 4 5 120 rfl (by norm_num) hL
  have t6 := term hz c6 5 6 720 rfl (by norm_num) hL
  have t7 := term hz c7 6 7 5040 rfl (by norm_num) hL
  set t := z * L with ht
  have hz0 := abs_nonneg z
  have hta : |t| ≤ |z| * (6932 / 10000) := by
    rw [ht, abs_mul, abs_of_pos (by linarith only [l1] : (0 : ℝ) < Real.log 2)]; exact mul_le_mul_of_nonneg_left l2 hz0
  have ht1 : |t| ≤ 1 := hta.trans (by nlinarith)
  have hT := exp_taylor7 ht1
  have hT8 : |t| ^ 8 * (1 / 35840) ≤ 1 / 2 ^ 60 * |z| := by
    have a : |t| ^ 8 ≤ (|z| * (6932 / 10000)) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hta 8
    have b : |z| ^ 7 ≤ (1 / 64) ^ 7 := pow_le_pow_left₀ hz0 hz 7
    have c : (|z| * (6932 / 10000)) ^ 8 = |z| * |z| ^ 7 * (6932 / 10000) ^ 8 := by ring
    rw [c] at a
    have d : |z| * |z| ^ 7 ≤ |z| * (1 / 64) ^ 7 := mul_le_mul_of_nonneg_left b hz0
    have e : (1 / 64 : ℝ) ^ 7 * (6932 / 10000) ^ 8 * (1 / 35840) ≤ 1 / 2 ^ 60 := by norm_num
    nlinarith
  rw [two_rpow_eq, ← ht]
  have e : z * poly7 c1 c2 c3 c4 c5 c6 c7 z - (Real.exp t - 1) =
      (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / (24 : ℕ)) +
        z ^ 5 * ((c5 : ℝ) - L ^ 5 / (120 : ℕ)) + z ^ 6 * ((c6 : ℝ) - L ^ 6 / (720 : ℕ)) +
        z ^ 7 * ((c7 : ℝ) - L ^ 7 / (5040 : ℕ))) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
        t ^ 7 / 5040)) := by
    rw [ht]; unfold poly7; push_cast; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have s1 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / (24 : ℕ)) +
        z ^ 5 * ((c5 : ℝ) - L ^ 5 / (120 : ℕ)) + z ^ 6 * ((c6 : ℝ) - L ^ 6 / (720 : ℕ)))
    (z ^ 7 * ((c7 : ℝ) - L ^ 7 / (5040 : ℕ)))
  have s2 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / (24 : ℕ)) +
        z ^ 5 * ((c5 : ℝ) - L ^ 5 / (120 : ℕ))) (z ^ 6 * ((c6 : ℝ) - L ^ 6 / (720 : ℕ)))
  have s3 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / (24 : ℕ)))
    (z ^ 5 * ((c5 : ℝ) - L ^ 5 / (120 : ℕ)))
  have s4 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ))) (z ^ 4 * ((c4 : ℝ) - L ^ 4 / (24 : ℕ)))
  have s5 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ)) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 / (6 : ℕ)))
  have s6 := abs_add_le (z ^ 1 * ((c1 : ℝ) - L ^ 1 / (1 : ℕ))) (z ^ 2 * ((c2 : ℝ) - L ^ 2 / (2 : ℕ)))
  have hD : |z| * ((Exp2.e64D c1 1 1 : ℝ) + 1 / 64 * Exp2.e64D c2 2 2 +
      (1 / 64) ^ 2 * Exp2.e64D c3 3 6 + (1 / 64) ^ 3 * Exp2.e64D c4 4 24 +
      (1 / 64) ^ 4 * Exp2.e64D c5 5 120 + (1 / 64) ^ 5 * Exp2.e64D c6 6 720 +
      (1 / 64) ^ 6 * Exp2.e64D c7 7 5040) ≤ |z| * D := mul_le_mul_of_nonneg_left h' hz0
  have hsum : |z| * ((1 / 64) ^ 0 * (Exp2.e64D c1 1 1 : ℝ)) + |z| * ((1 / 64) ^ 1 * (Exp2.e64D c2 2 2 : ℝ)) +
      |z| * ((1 / 64) ^ 2 * (Exp2.e64D c3 3 6 : ℝ)) + |z| * ((1 / 64) ^ 3 * (Exp2.e64D c4 4 24 : ℝ)) +
      |z| * ((1 / 64) ^ 4 * (Exp2.e64D c5 5 120 : ℝ)) + |z| * ((1 / 64) ^ 5 * (Exp2.e64D c6 6 720 : ℝ)) +
      |z| * ((1 / 64) ^ 6 * (Exp2.e64D c7 7 5040 : ℝ)) ≤ |z| * D := by
    refine le_trans (le_of_eq ?_) hD; ring
  linarith only [s1, s2, s3, s4, s5, s6, t1, t2, t3, t4, t5, t6, t7, hsum, hT, hT8]

end Mathri.Exp2m1
