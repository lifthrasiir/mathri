/-
The polynomials of the series of the binary64 `tanh` accurate path (`Mathri.Sinh.thSerXY`):

* `thCRP f k m s = Σ_{i<m} s^i/(f (k+i))!` (`thCRP_sum`), the even and odd parts of `exp` to degree
  `21` for `f k = 2k` and `2k + 1` (`thCR_exp22`: within `|x|^22/2^69` of `exp x`);
* Horner's scheme on naturals (`Mathri.Sinh.thCRHor`), with the coefficients within `1/2` of
  `F/n!` (`thCRc_err`), stays within `4` of `F·thCRP f k m s` when `U` is within `1` of `s·F`,
  `s ≤ 1/64` (`thCRHor_err`), and below `2F` (`thCRHor_le`).
-/
module

public import Mathri.Sinh.F64.CR.TanhAcc

@[expose] public section

namespace Mathri.Sinh

open Finset
open Mathri.Atan (aF)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `1/(f k)! + s·(1/(f (k+1))! + s·(…))`, `m` terms. -/
noncomputable def thCRP (f : ℕ → ℕ) : ℕ → ℕ → ℝ → ℝ
  | _, 0, _ => 0
  | k, m + 1, s => 1 / ((f k).factorial : ℝ) + s * thCRP f (k + 1) m s

private theorem thCRP_sum (f : ℕ → ℕ) (s : ℝ) :
    ∀ m k, thCRP f k m s = ∑ i ∈ range m, s ^ i / ((f (k + i)).factorial : ℝ)
  | 0, k => by simp [thCRP]
  | m + 1, k => by
      rw [thCRP, thCRP_sum f s m (k + 1), sum_range_succ', mul_sum, add_comm]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [show k + (i + 1) = k + 1 + i by ring, pow_succ]; ring

theorem thCRP_nonneg (f : ℕ → ℕ) {s : ℝ} (hs : 0 ≤ s) : ∀ m k, 0 ≤ thCRP f k m s
  | 0, _ => le_rfl
  | m + 1, k => by
      have := thCRP_nonneg f hs m (k + 1)
      simp only [thCRP]; positivity

private theorem thCR_fact_inv (n : ℕ) : 1 / (n.factorial : ℝ) ≤ 1 := by
  rw [div_le_one (by exact_mod_cast Nat.factorial_pos n)]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)

theorem thCRP_le (f : ℕ → ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64) : ∀ m k, thCRP f k m s ≤ 2
  | 0, _ => by simp [thCRP]
  | m + 1, k => by
      have ih := thCRP_le f hs0 hs1 m (k + 1)
      have h1 := thCR_fact_inv (f k)
      have : s * thCRP f (k + 1) m s ≤ 1 / 64 * 2 :=
        mul_le_mul hs1 ih (thCRP_nonneg f hs0 _ _) (by norm_num)
      simp only [thCRP]; linarith only [this, h1]

/-! ## Taylor's polynomial of `exp` -/

private theorem thCR_sum_split (g : ℕ → ℝ) :
    ∀ m, ∑ i ∈ range (2 * m), g i = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1))
  | 0 => by simp
  | m + 1 => by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        thCR_sum_split g m, sum_range_succ]
      ring

/-- **`exp` to degree 21** on `[-1, 1]`, as its even and odd parts. -/
theorem thCR_exp22 {x : ℝ} (h : |x| ≤ 1) :
    |Real.exp x - (thCRP (fun k => 2 * k) 0 11 (x ^ 2) + x * thCRP (fun k => 2 * k + 1) 0 11 (x ^ 2))| ≤
      |x| ^ 22 / 2 ^ 69 := by
  have e := Real.exp_bound h (n := 22) (by norm_num)
  have s1 : ∑ i ∈ range 22, x ^ i / (i.factorial : ℝ) =
      thCRP (fun k => 2 * k) 0 11 (x ^ 2) + x * thCRP (fun k => 2 * k + 1) 0 11 (x ^ 2) := by
    rw [thCRP_sum, thCRP_sum, mul_sum, ← sum_add_distrib,
      show (22 : ℕ) = 2 * 11 by norm_num, thCR_sum_split]
    refine sum_congr rfl fun i _ => ?_
    simp only [zero_add]
    rw [← pow_mul, pow_succ]; ring
  rw [s1] at e
  refine e.trans ?_
  have : (0 : ℝ) ≤ |x| ^ 22 := by positivity
  have hc : ((Nat.succ 22 : ℕ) : ℝ) / ((Nat.factorial 22 : ℕ) * (22 : ℕ)) ≤ 1 / 2 ^ 69 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; norm_num
  calc |x| ^ 22 * (((Nat.succ 22 : ℕ) : ℝ) / ((Nat.factorial 22 : ℕ) * (22 : ℕ)))
      ≤ |x| ^ 22 * (1 / 2 ^ 69) := mul_le_mul_of_nonneg_left hc this
    _ = |x| ^ 22 / 2 ^ 69 := by ring

/-- The odd part is at most the even part. -/
theorem thCR_odd_le {s : ℝ} (hs : 0 ≤ s) :
    thCRP (fun k => 2 * k + 1) 0 11 s ≤ thCRP (fun k => 2 * k) 0 11 s := by
  rw [thCRP_sum, thCRP_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [zero_add]
  refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos _) ?_
  exact_mod_cast Nat.factorial_le (by omega)

theorem thCR_even_ge {s : ℝ} (hs : 0 ≤ s) : 1 ≤ thCRP (fun k => 2 * k) 0 11 s := by
  have := thCRP_nonneg (fun k => 2 * k) hs 10 1
  show 1 ≤ 1 / ((2 * 0).factorial : ℝ) + s * thCRP (fun k => 2 * k) 1 10 s
  have : 0 ≤ s * thCRP (fun k => 2 * k) 1 10 s := mul_nonneg hs this
  simp only [mul_zero, Nat.factorial_zero, Nat.cast_one, div_one]; linarith only [this]

/-! ## Horner's scheme on naturals -/

private theorem thCRc_err (n : ℕ) : |(thCRc n : ℝ) - 2 ^ 190 / (n.factorial : ℝ)| ≤ 1 / 2 := by
  set N := n.factorial with hN
  have hn0 : 0 < N := Nat.factorial_pos _
  have hnr : (0 : ℝ) < N := by exact_mod_cast hn0
  have h1 : ((thCRc n : ℕ) : ℝ) * (2 * N) ≤ 2 * 2 ^ 190 + N := by
    have := Nat.div_mul_le_self (2 * aF + N) (2 * N)
    have : ((thCRc n * (2 * N) : ℕ) : ℝ) ≤ ((2 * aF + N : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have h2 : 2 * 2 ^ 190 + (N : ℝ) < ((thCRc n : ℕ) : ℝ) * (2 * N) + 2 * N := by
    have := Nat.lt_div_mul_add (a := 2 * aF + N) (show 0 < 2 * N by omega)
    have : ((2 * aF + N : ℕ) : ℝ) < ((thCRc n * (2 * N) + 2 * N : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have l1 : (2 : ℝ) ^ 190 / N ≤ (thCRc n : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ hnr]; nlinarith only [h2, hnr]
  have l2 : (thCRc n : ℝ) - 1 / 2 ≤ (2 : ℝ) ^ 190 / N := by
    rw [le_div_iff₀ hnr]; nlinarith only [h1, hnr]
  rw [abs_le]
  constructor <;> linarith only [l1, l2]

theorem thCRc_le (n : ℕ) : thCRc n ≤ aF := by
  unfold thCRc
  have h := Nat.factorial_pos n
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : 2 * aF ≤ aF * (2 * n.factorial) := by nlinarith only [h]
  have := Nat.mul_comm aF (2 * n.factorial)
  omega

/-- Horner's partial values stay below `2F` for `U ≤ F/64`. -/
theorem thCRHor_le {U : ℕ} (hU : U * 64 ≤ aF) (f : ℕ → ℕ) : ∀ m k, thCRHor U f k m ≤ 2 * aF
  | 0, _ => Nat.zero_le _
  | m + 1, k => by
      have ih := thCRHor_le hU f m (k + 1)
      have hc := thCRc_le (f k)
      show thCRc (f k) + U * thCRHor U f (k + 1) m / aF ≤ 2 * aF
      have : U * thCRHor U f (k + 1) m / aF ≤ aF := by
        have h1 : U * thCRHor U f (k + 1) m ≤ U * (2 * aF) := Nat.mul_le_mul_left _ ih
        have h2 : U * (2 * aF) ≤ aF * aF := by nlinarith only [hU]
        exact Nat.div_le_of_le_mul (h1.trans h2)
      generalize aF = F at *
      omega

/-- **Horner's scheme** within `4` of `F·thCRP f k m s`, for `U` within `1` of `s·F`. -/
theorem thCRHor_err {U : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 64)
    (hU : |(U : ℝ) - s * 2 ^ 190| ≤ 1) (f : ℕ → ℕ) :
    ∀ m k, |(thCRHor U f k m : ℝ) - 2 ^ 190 * thCRP f k m s| ≤ 4
  | 0, _ => by simp [thCRHor, thCRP]
  | m + 1, k => by
      have ih := thCRHor_err hs0 hs1 hU f m (k + 1)
      have hc := abs_le.1 (thCRc_err (f k))
      have hP0 := thCRP_nonneg f hs0 m (k + 1)
      have hP2 := thCRP_le f hs0 hs1 m (k + 1)
      show |((thCRc (f k) + U * thCRHor U f (k + 1) m / aF : ℕ) : ℝ) -
        2 ^ 190 * (1 / ((f k).factorial : ℝ) + s * thCRP f (k + 1) m s)| ≤ 4
      set h := thCRHor U f (k + 1) m
      set P := thCRP f (k + 1) m s
      have hF : (0 : ℝ) < 2 ^ 190 := by positivity
      have q1 : ((U * h / aF : ℕ) : ℝ) * 2 ^ 190 ≤ (U : ℝ) * h := by
        have := Nat.div_mul_le_self (U * h) aF
        have : ((U * h / aF * aF : ℕ) : ℝ) ≤ ((U * h : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; exact this
      have q2 : (U : ℝ) * h < ((U * h / aF : ℕ) : ℝ) * 2 ^ 190 + 2 ^ 190 := by
        have := Nat.lt_div_mul_add (a := U * h) (show 0 < aF by norm_num [aF])
        have : ((U * h : ℕ) : ℝ) < ((U * h / aF * aF + aF : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this; exact this
      push_cast
      generalize ((U * h / aF : ℕ) : ℝ) = q at q1 q2
      have hq1 : q ≤ (U : ℝ) * h / 2 ^ 190 := by rw [le_div_iff₀ hF]; exact q1
      have hq2 : (U : ℝ) * h / 2 ^ 190 < q + 1 := by rw [div_lt_iff₀ hF]; linarith only [q2]
      have hU' := abs_le.1 hU
      have hu : (U : ℝ) / 2 ^ 190 ≤ 1 / 32 := by
        rw [div_le_iff₀ hF]; nlinarith only [hU'.2, hs1]
      have hu0 : (0 : ℝ) ≤ (U : ℝ) / 2 ^ 190 := by positivity
      have e : (U : ℝ) * h / 2 ^ 190 - 2 ^ 190 * (s * P) =
          (U : ℝ) / 2 ^ 190 * (h - 2 ^ 190 * P) + ((U : ℝ) - s * 2 ^ 190) * P := by
        field_simp; ring
      have k1 : |(U : ℝ) / 2 ^ 190 * (h - 2 ^ 190 * P)| ≤ 1 / 32 * 4 := by
        rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_mul hu ih (abs_nonneg _) (by norm_num)
      have k2 : |((U : ℝ) - s * 2 ^ 190) * P| ≤ 1 * 2 := by
        rw [abs_mul, abs_of_nonneg hP0]; exact mul_le_mul hU hP2 hP0 (by norm_num)
      have k3 : |(U : ℝ) * h / 2 ^ 190 - 2 ^ 190 * (s * P)| ≤ 1 / 32 * 4 + 1 * 2 := by
        rw [e]; exact (abs_add_le _ _).trans (add_le_add k1 k2)
      have k3' := abs_le.1 k3
      have e2 : (2 : ℝ) ^ 190 * (1 / ((f k).factorial : ℝ) + s * P) =
          2 ^ 190 / ((f k).factorial : ℝ) + 2 ^ 190 * (s * P) := by ring
      rw [e2, abs_le]
      constructor <;> linarith only [hc.1, hc.2, hq1, hq2, k3'.1, k3'.2]

end Mathri.Sinh
