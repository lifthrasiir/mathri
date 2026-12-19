/-
**`2^(r + tl)` against the polynomial of the fast path of `pow_cr`** (`Mathri.Pow.F64.LnCR.pzE`),
on real numbers, with the coefficients `E1, …, E5` of `pow_p0` (`Mathri.Pow.F64.Ln.qE1`, …):

* `pzTaylor`: `E1·r + … + E5·r⁵` within `1.03·2^-64` of `2^r - 1` for `|r| ≤ 2^-9`;
* `pzTl`: `2^r·(2^tl - 1)` within `0.7·2^-20·|tl|` of `tl·(E1 + 2·E2·r)` for `|tl| ≤ 2^-36`.

Ziv's width of `pow_cr` is about `1.6·2^-62`, so the polynomial gets a bound of its own here
rather than `pfApprox`'s `12·2^-60`, which covers `tl` up to `2^-36` at every `th`.
-/
module

public import Mathri.Pow.F64.P0.LnExp
import Mathri.Exp2.F64.Table
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.Ln (qE1 qE2 qE3 qE4 qE5)
open Mathri.Exp2 (e64D e64D_spec)

set_option exponentiation.threshold 2000

/-- The coefficients against Taylor's over `|r| ≤ 1/512`, with the remainder of degree 6. -/
private theorem pzTaylorOK :
    ((1 / 512 : ℚ) * e64D qE1 1 1 + (1 / 512 : ℚ) ^ 2 * e64D qE2 2 2 +
      (1 / 512 : ℚ) ^ 3 * e64D qE3 3 6 + (1 / 512 : ℚ) ^ 4 * e64D qE4 4 24 +
      (1 / 512 : ℚ) ^ 5 * e64D qE5 5 120 + (Mathri.Real.ln2Hi / 512 : ℚ) ^ 6 * (7 / 4320 : ℚ)) ≤
      (103 / 100 / 2 ^ 64 : ℚ) := by
  decide +kernel

private theorem pzTerm {z : ℝ} (hz : |z| ≤ 1 / 512) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 512) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

/-- **`E1·r + … + E5·r⁵` against `2^r - 1`** for `|r| ≤ 1/512`. -/
theorem pzTaylor {z : ℝ} (hz : |z| ≤ 1 / 512) :
    |(qE1 : ℝ) * z + qE2 * z ^ 2 + qE3 * z ^ 3 + qE4 * z ^ 4 + qE5 * z ^ 5 - ((2 : ℝ) ^ z - 1)| ≤
      103 / 100 / 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL := (⟨h1, h2⟩ : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi)
  have h' := (Rat.cast_le (K := ℝ)).2 pzTaylorOK
  push_cast at h'
  set t := z * L with ht
  have hta : |t| ≤ (Mathri.Real.ln2Hi : ℝ) / 512 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |z| * L ≤ 1 / 512 * (Mathri.Real.ln2Hi : ℝ) := mul_le_mul hz h2 hL0.le (by norm_num)
      _ = (Mathri.Real.ln2Hi : ℝ) / 512 := by ring
  have htb : (Mathri.Real.ln2Hi : ℝ) / 512 ≤ 1 := by unfold Mathri.Real.ln2Hi; norm_num
  have hT := Mathri.Real.exp_taylor5 (t := t) (hta.trans htb)
  have hT6 : |t| ^ 6 * (7 / 4320) ≤ ((Mathri.Real.ln2Hi : ℝ) / 512) ^ 6 * (7 / 4320) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hta 6; linarith only [this]
  have t1 := pzTerm hz qE1 1 1 (by norm_num) hL
  have t2 := pzTerm hz qE2 2 2 (by norm_num) hL
  have t3 := pzTerm hz qE3 3 6 (by norm_num) hL
  have t4 := pzTerm hz qE4 4 24 (by norm_num) hL
  have t5 := pzTerm hz qE5 5 120 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4 t5
  rw [Mathri.Real.two_rpow_eq]
  have e : (qE1 : ℝ) * z + qE2 * z ^ 2 + qE3 * z ^ 3 + qE4 * z ^ 4 + qE5 * z ^ 5 -
      (Real.exp (z * L) - 1) =
      z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) +
        z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) + z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [ht]; ring
  rw [e]
  have a1 := abs_sub (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24) +
    z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120))
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24))
    (z ^ 5 * ((qE5 : ℝ) - L ^ 5 / 120))
  have a3 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6)) (z ^ 4 * ((qE4 : ℝ) - L ^ 4 / 24))
  have a4 := abs_add_le (z * ((qE1 : ℝ) - L) + z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((qE3 : ℝ) - L ^ 3 / 6))
  have a5 := abs_add_le (z * ((qE1 : ℝ) - L)) (z ^ 2 * ((qE2 : ℝ) - L ^ 2 / 2))
  linarith only [a1, a2, a3, a4, a5, t1, t2, t3, t4, t5, hT, hT6, h']

/-- The coefficients near `log 2` and `(log 2)²`. -/
theorem pzE1_near : |(qE1 : ℝ) - Real.log 2| ≤ 1 / 2 ^ 55 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold qE1 Mathri.Real.ln2Lo Mathri.Real.ln2Hi at *
  push_cast at *
  rw [abs_le]; constructor <;> linarith

theorem pzE2_near : |2 * (qE2 : ℝ) - Real.log 2 ^ 2| ≤ 1 / 2 ^ 50 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have h0 : (0 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have s1 := mul_le_mul h1 h1 h0 (h0.trans h1)
  have s2 := mul_le_mul h2 h2 (h0.trans h1) (h0.trans (h1.trans h2))
  unfold qE2 Mathri.Real.ln2Lo Mathri.Real.ln2Hi at *
  push_cast at *
  rw [abs_le, sq]; constructor <;> linarith

/-- The coefficients' sizes. -/
theorem pzCoef : |(qE1 : ℝ)| ≤ 6932 / 10000 ∧ |(qE2 : ℝ)| ≤ 2403 / 10000 ∧
    |(qE3 : ℝ)| ≤ 556 / 10000 ∧ |(qE4 : ℝ)| ≤ 97 / 10000 ∧ |(qE5 : ℝ)| ≤ 14 / 10000 := by
  unfold qE1 qE2 qE3 qE4 qE5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [abs_le]; constructor <;> norm_num)

set_option maxHeartbeats 1000000 in
/-- **`2^r·(2^tl - 1)` against `tl·(E1 + 2·E2·r)`** for `|r| ≤ 1/512` and `|tl| ≤ 2^-36`. -/
theorem pzTl {r tl : ℝ} (hr : |r| ≤ 1 / 512) (htl : |tl| ≤ 1 / 2 ^ 36) :
    |(2 : ℝ) ^ r * ((2 : ℝ) ^ tl - 1) - tl * ((qE1 : ℝ) + 2 * qE2 * r)| ≤ 7 / 10 / 2 ^ 20 * |tl| := by
  have hκ1 := Mathri.Real.log2_gt
  have hκ2 := Mathri.Real.log2_lt
  set L := Real.log 2 with hLd
  obtain ⟨c1, c2, c3, c4, c5⟩ := pzCoef
  have hE1 := pzE1_near
  have hE2 := pzE2_near
  have hT := pzTaylor hr
  set a := (2 : ℝ) ^ r - 1 with ha
  set b := (2 : ℝ) ^ tl - 1 with hb
  have hra : (0 : ℝ) ≤ |r| := abs_nonneg r
  have htla : (0 : ℝ) ≤ |tl| := abs_nonneg tl
  -- `|a - r·L|`
  have hr2 : |r| ^ 2 ≤ (1 / 512) ^ 2 := pow_le_pow_left₀ hra hr 2
  have hr3 : |r| ^ 3 ≤ (1 / 512) ^ 3 := pow_le_pow_left₀ hra hr 3
  have hr4 : |r| ^ 4 ≤ (1 / 512) ^ 4 := pow_le_pow_left₀ hra hr 4
  have hr5 : |r| ^ 5 ≤ (1 / 512) ^ 5 := pow_le_pow_left₀ hra hr 5
  have p1 : |r * ((qE1 : ℝ) - L)| ≤ 1 / 512 * (1 / 2 ^ 55) := pm hr hE1
  have p2 : |(qE2 : ℝ) * r ^ 2| ≤ 2403 / 10000 * (1 / 512) ^ 2 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c2 hr2 (by positivity) (by norm_num)
  have p3 : |(qE3 : ℝ) * r ^ 3| ≤ 556 / 10000 * (1 / 512) ^ 3 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c3 hr3 (by positivity) (by norm_num)
  have p4 : |(qE4 : ℝ) * r ^ 4| ≤ 97 / 10000 * (1 / 512) ^ 4 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c4 hr4 (by positivity) (by norm_num)
  have p5 : |(qE5 : ℝ) * r ^ 5| ≤ 14 / 10000 * (1 / 512) ^ 5 := by
    rw [abs_mul, abs_pow]; exact mul_le_mul c5 hr5 (by positivity) (by norm_num)
  have haL : |a - r * L| ≤ 2405 / 10000 / 2 ^ 18 := by
    have e : a - r * L = -((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1)) + r * ((qE1 : ℝ) - L) + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 +
        qE5 * r ^ 5 := by rw [ha]; ring
    rw [e]
    have s1 := abs_add_le (-((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1)) + r * ((qE1 : ℝ) - L) + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4)
      ((qE5 : ℝ) * r ^ 5)
    have s2 := abs_add_le (-((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1)) + r * ((qE1 : ℝ) - L) + qE2 * r ^ 2 + qE3 * r ^ 3) ((qE4 : ℝ) * r ^ 4)
    have s3 := abs_add_le (-((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1)) + r * ((qE1 : ℝ) - L) + qE2 * r ^ 2) ((qE3 : ℝ) * r ^ 3)
    have s4 := abs_add_le (-((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1)) + r * ((qE1 : ℝ) - L)) ((qE2 : ℝ) * r ^ 2)
    have s5 := abs_add_le (-((qE1 : ℝ) * r + qE2 * r ^ 2 + qE3 * r ^ 3 + qE4 * r ^ 4 + qE5 * r ^ 5 -
        ((2 : ℝ) ^ r - 1))) (r * ((qE1 : ℝ) - L))
    rw [abs_neg] at s5
    linarith only [s1, s2, s3, s4, s5, hT, p1, p2, p3, p4, p5]
  -- `|b - tl·L|`
  have htL : |tl * L| ≤ 1 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < L by linarith only [hκ1])]
    have := mul_le_mul htl hκ2.le (by linarith only [hκ1]) (by norm_num)
    linarith only [this]
  have hbL : |b - tl * L| ≤ (tl * L) ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le htL
    rw [hb, Mathri.Real.two_rpow_eq]; exact this
  have htL2 : (tl * L) ^ 2 ≤ 1 / 2 ^ 36 * (49 / 100) * |tl| := by
    rw [mul_pow, ← sq_abs tl]
    have hL2 : L ^ 2 ≤ 49 / 100 := by nlinarith only [hκ1, hκ2]
    have := mul_le_mul_of_nonneg_right htl htla
    have h3 : |tl| ^ 2 * L ^ 2 ≤ |tl| ^ 2 * (49 / 100) :=
      mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
    nlinarith only [this, h3, htla]
  have hbb : |b| ≤ 6933 / 10000 * |tl| := by
    have := abs_le_of_sub hbL
    have h2 : |tl * L| ≤ 6932 / 10000 * |tl| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < L by linarith only [hκ1])]
      have := mul_le_mul_of_nonneg_left hκ2.le htla; linarith only [this]
    linarith only [this, h2, htL2, htla]
  -- the terms
  have e : (2 : ℝ) ^ r * b - tl * ((qE1 : ℝ) + 2 * qE2 * r) =
      (b - tl * L) + tl * (L - qE1) + (a - r * L) * b + r * L * (b - tl * L) +
        tl * r * (L ^ 2 - 2 * qE2) := by rw [ha]; ring
  rw [e]
  have q1 : |tl * (L - qE1)| ≤ |tl| * (1 / 2 ^ 55) := pm le_rfl (by rw [abs_sub_comm]; exact hE1)
  have q2 : |(a - r * L) * b| ≤ 2405 / 10000 / 2 ^ 18 * (6933 / 10000 * |tl|) := pm haL hbb
  have hrL : |r * L| ≤ 1 / 512 := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < L by linarith only [hκ1])]
    have := mul_le_mul hr hκ2.le (by linarith only [hκ1]) (by norm_num); linarith only [this]
  have q3 : |r * L * (b - tl * L)| ≤ 1 / 512 * (1 / 2 ^ 36 * (49 / 100) * |tl|) :=
    pm hrL (hbL.trans htL2)
  have q4 : |tl * r * (L ^ 2 - 2 * qE2)| ≤ |tl| * (1 / 512) * (1 / 2 ^ 50) :=
    pm (pm le_rfl hr) (by rw [abs_sub_comm]; exact hE2)
  have s1 := abs_add_le ((b - tl * L) + tl * (L - qE1) + (a - r * L) * b + r * L * (b - tl * L))
    (tl * r * (L ^ 2 - 2 * qE2))
  have s2 := abs_add_le ((b - tl * L) + tl * (L - qE1) + (a - r * L) * b) (r * L * (b - tl * L))
  have s3 := abs_add_le ((b - tl * L) + tl * (L - qE1)) ((a - r * L) * b)
  have s4 := abs_add_le (b - tl * L) (tl * (L - qE1))
  linarith only [s1, s2, s3, s4, q1, q2, q3, q4, hbL, htL2, htla]

end Mathri.Pow.F64.LnCR
