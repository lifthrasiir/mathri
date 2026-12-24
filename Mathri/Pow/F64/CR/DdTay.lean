/-
`2^(a + b)` for the double-double stage of `pow_cr` (`Mathri.Pow.F64.Dd`), on real numbers.

* `ddG a = E1·a + E2·a² + a³·(e3 + … + e7·a⁴)`, with the double-double `E1`, `E2` of the program,
  is within `2^-84` of `2^a - 1` for `|a| ≤ 1/512` (`ddG_spec`);
* `2^b` is within `2^-82` of `1 + b·LN2H` for `|b| ≤ 2^-41` (`ddB_spec`).
-/
module

public import Mathri.Real.Exp2
import Mathri.Exp2.F64.Table
import Mathri.F64.Err
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.F64
open Mathri.Exp2 (e64D e64D_spec)

/-- The coefficients of `ddOpsE`. -/
def qLh : ℚ := 6243314768165359 / 9007199254740992
def qLl : ℚ := 7525737178955839 / 324518553658426726783156020576256
def qEh : ℚ := 8655072057804175 / 36028797018963968
def qEl : ℚ := -6161913677630883 / 649037107316853453566312041152512
def qE3 : ℚ := 124984141550211 / 2251799813685248
def qE4 : ℚ := 5544473941134967 / 576460752303423488
def qE5 : ℚ := 6149018367977265 / 4611686018427387904
def qE6 : ℚ := 5682899659966343 / 36893488147419103232
def qE7 : ℚ := 9003624861053127 / 590295810358705651712

/-- The polynomial. -/
noncomputable def ddG (a : ℝ) : ℝ :=
  (qLh + qLl) * a + (qEh + qEl) * a ^ 2 +
    a ^ 3 * (qE3 + a * (qE4 + a * (qE5 + a * (qE6 + a * qE7))))

private theorem tayOK :
    ((1 / 512 : ℚ) * e64D (qLh + qLl) 1 1 + (1 / 512 : ℚ) ^ 2 * e64D (qEh + qEl) 2 2 +
      (1 / 512 : ℚ) ^ 3 * e64D qE3 3 6 + (1 / 512 : ℚ) ^ 4 * e64D qE4 4 24 +
      (1 / 512 : ℚ) ^ 5 * e64D qE5 5 120 + (1 / 512 : ℚ) ^ 6 * e64D qE6 6 720 +
      (1 / 512 : ℚ) ^ 7 * e64D qE7 7 5040 + (Mathri.Real.ln2Hi / 512 : ℚ) ^ 8 * (1 / 35840 : ℚ)) ≤
      (1 / 2 ^ 84 : ℚ) := by
  decide +kernel

private theorem term {z : ℝ} (hz : |z| ≤ 1 / 512) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 512) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

private theorem exp_taylor7 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
      t ^ 7 / 5040)| ≤ |t| ^ 8 * (1 / 35840) := by
  have h := Real.exp_bound ht (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  convert h using 2

/-- **The polynomial against `2^a - 1`.** -/
theorem ddG_spec {z : ℝ} (hz : |z| ≤ 1 / 512) : |ddG z - ((2 : ℝ) ^ z - 1)| ≤ 1 / 2 ^ 84 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL := (⟨h1, h2⟩ : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi)
  have h' := (Rat.cast_le (K := ℝ)).2 tayOK
  push_cast at h'
  set t := z * L with ht
  have hta : |t| ≤ (Mathri.Real.ln2Hi : ℝ) / 512 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |z| * L ≤ 1 / 512 * (Mathri.Real.ln2Hi : ℝ) := mul_le_mul hz h2 hL0.le (by norm_num)
      _ = (Mathri.Real.ln2Hi : ℝ) / 512 := by ring
  have htb : (Mathri.Real.ln2Hi : ℝ) / 512 ≤ 1 := by unfold Mathri.Real.ln2Hi; norm_num
  have hT := exp_taylor7 (t := t) (hta.trans htb)
  have hT8 : |t| ^ 8 * (1 / 35840) ≤ ((Mathri.Real.ln2Hi : ℝ) / 512) ^ 8 * (1 / 35840) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hta 8; linarith only [this]
  have t1 := term hz (qLh + qLl) 1 1 (by norm_num) hL
  have t2 := term hz (qEh + qEl) 2 2 (by norm_num) hL
  have t3 := term hz qE3 3 6 (by norm_num) hL
  have t4 := term hz qE4 4 24 (by norm_num) hL
  have t5 := term hz qE5 5 120 (by norm_num) hL
  have t6 := term hz qE6 6 720 (by norm_num) hL
  have t7 := term hz qE7 7 5040 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat, Rat.cast_add] at t1 t2 t3 t4 t5 t6 t7
  rw [Mathri.Real.two_rpow_eq]
  have e : ddG z - (Real.exp (z * L) - 1) =
      z * ((qLh : ℝ) + qLl - L) + z ^ 2 * ((qEh : ℝ) + qEl - L ^ 2 / 2) +
        z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) +
        z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120) + z ^ 6 * ((qE6 : ℝ) - L ^ 6 / 720) +
        z ^ 7 * ((qE7 : ℝ) - L ^ 7 / 5040) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
        t ^ 7 / 5040)) := by
    rw [ht, ddG]; ring
  rw [e]
  generalize z * ((qLh : ℝ) + qLl - L) = a1 at *
  generalize z ^ 2 * ((qEh : ℝ) + qEl - L ^ 2 / 2) = a2 at *
  generalize z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) = a3 at *
  generalize z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) = a4 at *
  generalize z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120) = a5 at *
  generalize z ^ 6 * ((qE6 : ℝ) - L ^ 6 / 720) = a6 at *
  generalize z ^ 7 * ((qE7 : ℝ) - L ^ 7 / 5040) = a7 at *
  generalize Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720 +
    t ^ 7 / 5040) = a8 at *
  have hT' := hT.trans hT8
  clear hT hT8 e
  rw [abs_le] at *
  constructor <;> linarith only [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1,
    t6.2, t7.1, t7.2, hT'.1, hT'.2, h']

/-- **`2^b` against `1 + b·LN2H`.** -/
theorem ddB_spec {b : ℝ} (hb : |b| ≤ 1 / 2 ^ 41) : |(2 : ℝ) ^ b - (1 + b * qLh)| ≤ 1 / 2 ^ 82 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have g1 := Mathri.Real.log2_gt
  have g2 := Mathri.Real.log2_lt
  set L := Real.log 2 with hLd
  have hd : |L - qLh| ≤ 1 / 2 ^ 55 := by
    unfold Mathri.Real.ln2Lo Mathri.Real.ln2Hi at *
    unfold qLh
    push_cast at *
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hbL : |b * L| ≤ 1 / 2 ^ 41 * (7 / 10) := by
    rw [abs_mul, abs_of_pos (by linarith only [g1] : 0 < L)]
    exact mul_le_mul hb (by linarith only [g2]) (by linarith only [g1]) (by norm_num)
  have h := Real.abs_exp_sub_one_sub_id_le (hbL.trans (by norm_num))
  have hs : (b * L) ^ 2 ≤ (1 / 2 ^ 41 * (7 / 10)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbL 2
  have hp := pm hb hd
  rw [Mathri.Real.two_rpow_eq,
    show Real.exp (b * L) - (1 + b * qLh) = (Real.exp (b * L) - 1 - b * L) + b * (L - qLh) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h, hs, hp]

end Mathri.Pow.F64.Dd
