/-
Facts about the hyperbolic functions behind the binary32 `sinh`, `cosh` and `tanh`
(`Mathri.Sinh.F32`): Taylor's polynomial of `sinh` near `0`, a bound on `coth` from `1/8` up, the
binary32 values around `129·log 2` (where `sinh` and `cosh` reach `2^128`), and `tanh` from `10` up.
-/
module

public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Real

open Finset

/-- Taylor's polynomial of `sinh` to degree 9, on `[0, 1]`. -/
theorem sinh_taylor9 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)| ≤
      a ^ 11 / 2 ^ 25 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 11) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 11)
    (by norm_num)
  have s1 : ∑ i ∈ range 11, a ^ i / (i.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 + a ^ 4 / 24 +
      a ^ 5 / 120 + a ^ 6 / 720 + a ^ 7 / 5040 + a ^ 8 / 40320 + a ^ 9 / 362880 +
      a ^ 10 / 3628800 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  have s2 : ∑ i ∈ range 11, (-a) ^ i / (i.factorial : ℝ) = 1 - a + a ^ 2 / 2 - a ^ 3 / 6 +
      a ^ 4 / 24 - a ^ 5 / 120 + a ^ 6 / 720 - a ^ 7 / 5040 + a ^ 8 / 40320 - a ^ 9 / 362880 +
      a ^ 10 / 3628800 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s1] at e1
  rw [s2, abs_neg] at e2
  rw [abs_of_nonneg h0] at e1 e2
  have hr : a ^ 11 * ((Nat.succ 11 : ℕ) / ((Nat.factorial 11 : ℕ) * (11 : ℕ)) : ℝ) ≤
      a ^ 11 / 2 ^ 25 := by
    have : (0 : ℝ) ≤ a ^ 11 := by positivity
    simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast
    nlinarith
  rw [Real.sinh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> linarith

/-- `coth a ≤ 8.2` from `a = 1/8` up. -/
theorem cosh_le_coth8 {a : ℝ} (h : 1 / 8 ≤ a) :
    Real.exp a + Real.exp (-a) ≤ 41 / 5 * (Real.exp a - Real.exp (-a)) := by
  have hE := Real.quadratic_le_exp_of_nonneg (x := 1 / 8) (by norm_num)
  have hm := Real.exp_le_exp.2 h
  have hp : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos (-a)
  nlinarith

/-- `0x1.65a9fap6`, the least binary32 above `129·log 2`: there `e^a > 2^129 + 2`. -/
theorem exp_ovf_hi {a : ℝ} (h : 11719933 / 131072 ≤ a) : 2 ^ 129 + 2 ≤ Real.exp a := by
  obtain ⟨-, l2⟩ := ln2_mem
  have hL : (ln2Hi : ℝ) = 235865763225513294137944142764154484401 / 2 ^ 128 := by
    unfold ln2Hi; push_cast; ring
  have e : Real.exp a = 2 ^ 129 * Real.exp (a - 129 * Real.log 2) := by
    rw [show a = 129 * Real.log 2 + (a - 129 * Real.log 2) by ring, Real.exp_add,
      show (129 : ℝ) = ((129 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    ring_nf
  have hd : 1 / 200000 ≤ a - 129 * Real.log 2 := by rw [hL] at l2; linarith
  have := Real.add_one_le_exp (a - 129 * Real.log 2)
  rw [e]; nlinarith

/-- `0x1.65a9f8p6`, the greatest binary32 below `129·log 2`: there `e^a ≤ 2^129·(1 - 2^-20)`. -/
theorem exp_ovf_lo {a : ℝ} (h : a ≤ 11719932 / 131072) :
    Real.exp a ≤ 2 ^ 129 * (1 - 1 / 2 ^ 20) := by
  obtain ⟨l1, -⟩ := ln2_mem
  have hL : (ln2Lo : ℝ) = 235865763225513294137944142764154484399 / 2 ^ 128 := by
    unfold ln2Lo; push_cast; ring
  set d := 129 * Real.log 2 - a with hd
  have e : Real.exp a = 2 ^ 129 * Real.exp (-d) := by
    rw [show a = 129 * Real.log 2 + -d by rw [hd]; ring, Real.exp_add,
      show (129 : ℝ) = ((129 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hd1 : 1 / 1000000 ≤ d := by rw [hd]; rw [hL] at l1; norm_num at l1 h ⊢; linarith
  have h1 := Real.add_one_le_exp d
  have hp : Real.exp d * Real.exp (-d) = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos (-d)
  rw [e]
  have h2 : Real.exp (-d) * (1 + 1 / 1000000) ≤ 1 := by nlinarith
  have : Real.exp (-d) ≤ 1 - 1 / 2 ^ 20 := by nlinarith
  linarith

/-- `tanh a` from `a = 10` up: within `2^-27` below `1`. -/
theorem tanh_ge_ten {a : ℝ} (h : 10 ≤ a) : 1 - 1 / 2 ^ 27 ≤ Real.tanh a ∧ Real.tanh a < 1 := by
  have he := Real.exp_one_gt_d9
  have h20 : (2 : ℝ) ^ 28 ≤ Real.exp 1 ^ 20 := by
    calc (2 : ℝ) ^ 28 ≤ 2.7182818283 ^ 20 := by norm_num
      _ ≤ Real.exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) he.le 20
  have e20 : Real.exp 1 ^ 20 = Real.exp 20 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2a : Real.exp 20 ≤ Real.exp (2 * a) := Real.exp_le_exp.2 (by linarith)
  have hp : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
  have hsq : Real.exp (2 * a) = Real.exp a * Real.exp a := by rw [← Real.exp_add]; ring_nf
  have hA := Real.exp_pos a
  have hB := Real.exp_pos (-a)
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hC : 0 < (Real.exp a + Real.exp (-a)) / 2 := by positivity
  rw [div_lt_one hC, le_div_iff₀ hC]
  constructor
  · nlinarith
  · linarith

end Mathri.Real
