/-
Proof of the binary64 `exp` program of every rounding mode (`expAny` with FMA, `expnAny`
without): in round-down, round-up and round-toward-zero, within `1` ulp of `e^x` on finite
`|x| < 690` (`expAny_spec`, `expnAny_spec`). `e^x = 2^(x/log 2)`, and `x/log 2 = n/512 + ρ` with
`|ρ| ≤ 1/511` (`expRed_spec`); `q` is within `14·2^-60` of `(2^ρ - 1) + tr` (`expQ_spec`, and `z`
within `2·2^-60` of `ρ·log 2`), so `exp2`'s table and correction apply as they are
(`Mathri.Exp2.anyV_x`, `fixFma_of`, `fixNoFma_of`).
-/
module

public import Mathri.Exp.F64.AnyMode.Poly
public import Mathri.Exp.F64.AnyMode.Red
public import Mathri.Exp2.F64.AnyMode.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (anyTabOK anyT_spec anyV_x fixFma_of fixNoFma_of tabW)

set_option exponentiation.threshold 2000

/-- `e^z` against `e^zt` for `z` near `zt`. -/
private theorem exp_near {z zt : ℝ} (hzt : |zt| ≤ 1) (h : |z - zt| ≤ 2 / 2 ^ 60) :
    |Real.exp z - Real.exp zt| ≤ 12 / 2 ^ 60 := by
  have e : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp (z - zt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  have h1 := Real.abs_exp_sub_one_le (x := z - zt) (h.trans (by norm_num))
  have h2 : Real.exp zt ≤ 3 := by
    have := Real.exp_le_exp.2 (abs_le.1 hzt).2
    have := Real.exp_one_lt_d9
    linarith
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  linarith only [this, h]

/-- `0.99 ≤ 2^(-1/511)`. -/
private theorem two_m511 : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 511 : ℝ)) := by
  have hl := Mathri.Real.two_rpow_le (show (-1 / 128 : ℝ) ≤ -(1 / 511 : ℝ) by norm_num)
  have h128 : (99 / 100 : ℝ) ^ 128 ≤ 1 / 2 := by norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1 / 128 : ℝ) := Mathri.Real.two_rpow_pos _
  have hpow : ((2 : ℝ) ^ (-1 / 128 : ℝ)) ^ 128 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hle : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-1 / 128 : ℝ) := by
    by_contra hc; push Not at hc
    have := pow_lt_pow_left₀ hc hpos.le (by norm_num : 128 ≠ 0)
    linarith only [this, h128, hpow]
  linarith only [hl, hle]

set_option maxHeartbeats 1000000 in
/-- The value of `t`, `q` and `V` of `x`, in any mode. -/
theorem expTQ_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) (nf : Bool) (m : Mode)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 690) :
    let tq := expTQ nf T m x
    Fin64 tq.1 ∧ Fin64 tq.2 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ val tq.1 ∧ val tq.1 ≤ 2 ^ (1001 : ℤ) ∧
      |val tq.2| ≤ 1 / 499 ∧ val tq.1 ≤ 2 * Real.exp (val x) * (100 / 99) ∧
      |val tq.1 * val tq.2 + val tq.1 - Real.exp (val x)| ≤ 53 / 2 ^ 60 * Real.exp (val x) := by
  intro tq
  obtain ⟨n, hn1, hn2, hbits, hρ, fz, hz, hzd⟩ := expRed_spec nf m hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    anyT_spec htab _ (toNatBits_lt64 (expS nf m x)) n hn1 hn2 hbits
  have hsb : expSB nf m x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (expS nf m x)) := rfl
  have htr' : |val (Exp2.anyTrF T (expSB nf m x))| ≤ 1 / 2 ^ 53 := by rw [hsb, vtr]; exact htr
  obtain ⟨fq, eq⟩ := expQ_spec nf m fz hz (hsb ▸ ftr) htr'
  have hq2 : tq.2 = if nf then expnQF m (expZ nf m x) (Exp2.anyTrF T (expSB nf m x))
      else expQF m (expZ nf m x) (Exp2.anyTrF T (expSB nf m x)) := rfl
  have ht1 : tq.1 = Exp2.anyTF T (expSB nf m x) := rfl
  rw [← hq2] at fq eq
  have h3 : val (Exp2.anyTrF T (expSB nf m x)) = val (tabW T (2 * j + 1)) := by
    rw [hsb, vtr]
  rw [h3] at eq
  -- `ρ`, `zt = ρ·log 2`, and `2^ρ = e^zt`
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ρ := val x / Real.log 2 - n / 512 with hρd
  have hzt : val x - n / 512 * Real.log 2 = ρ * Real.log 2 := by rw [hρd]; field_simp
  have h2ρ : (2 : ℝ) ^ ρ = Real.exp (val x - n / 512 * Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq, hzt]
  have hzt1 : |val x - n / 512 * Real.log 2| ≤ 1 := by
    rw [hzt, abs_mul, abs_of_pos hl0]
    obtain ⟨-, hl2, -, -, -⟩ := lg_bounds
    have := mul_le_mul hρ hl2 (by linarith only [hl0]) (by norm_num)
    linarith only [this]
  have hq : |val tq.2 - (((2 : ℝ) ^ ρ - 1) + val (tabW T (2 * j + 1)))| ≤ 47 / 2 ^ 60 := by
    rw [h2ρ]
    have hn := exp_near hzt1 hzd
    have e := abs_add_le (val tq.2 - ((Real.exp (val (expZ nf m x)) - 1) +
      val (tabW T (2 * j + 1)))) (Real.exp (val (expZ nf m x)) -
        Real.exp (val x - n / 512 * Real.log 2))
    rw [show val tq.2 - ((Real.exp (val (expZ nf m x)) - 1) + val (tabW T (2 * j + 1))) +
      (Real.exp (val (expZ nf m x)) - Real.exp (val x - n / 512 * Real.log 2)) =
      val tq.2 - ((Real.exp (val x - n / 512 * Real.log 2) - 1) + val (tabW T (2 * j + 1))) by
        ring] at e
    linarith only [e, eq, hn]
  set X := val x / Real.log 2 with hXd
  have hXe : X = k + j / 512 + ρ := by
    have : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
    rw [hρd, this]; ring
  obtain ⟨hqa, hVe⟩ := anyV_x (k := k) (j := j) h1 htr hTj hρ hq hXe (by simp)
  have h2X : (2 : ℝ) ^ X = Real.exp (val x) := by
    rw [Mathri.Real.two_rpow_eq, hXd]; field_simp
  rw [h2X] at hVe
  have hk := two_zpow_pos k
  have vt' : val tq.1 = 2 ^ k * val (tabW T (2 * j)) := by rw [ht1, hsb, mul_comm]; exact vt
  refine ⟨ht1 ▸ hsb ▸ ft, fq, ?_, ?_, hqa, ?_, ?_⟩
  · rw [vt']
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    nlinarith only [this, h1, hk]
  · rw [vt']
    have : (2 : ℝ) ^ k * 2 ≤ 2 ^ (1001 : ℤ) := by
      rw [show (1001 : ℤ) = (k + (1001 - k)) by ring, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1001 - k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this) hk.le
    nlinarith only [this, h2, hk]
  · have hle1 := Mathri.Real.two_rpow_le (show (k : ℝ) - 1 / 511 ≤ X by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / 512 := by positivity
      rw [hXe]; linarith only [hj0, (abs_le.1 hρ).1])
    rw [h2X] at hle1
    have hsplit : (2 : ℝ) ^ ((k : ℝ) - 1 / 511) = 2 ^ k * 2 ^ (-(1 / 511 : ℝ)) := by
      rw [sub_eq_add_neg, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
    rw [hsplit] at hle1
    have := mul_le_mul_of_nonneg_left two_m511 hk.le
    rw [vt']
    nlinarith only [this, hle1, h2, hk]
  · rw [show val tq.1 * val tq.2 + val tq.1 = 2 ^ k * val (tabW T (2 * j)) * (1 + val tq.2) by
      rw [vt']; ring]
    exact hVe

/-- `e^x ≥ 2^-1000` on `|x| < 690`. -/
private theorem exp_big {x : ℝ} (hxa : |x| < 690) : (2 : ℝ) ^ (-1000 : ℤ) ≤ Real.exp x := by
  obtain ⟨hl1, -, -, -, -⟩ := lg_bounds
  have hl0 : 0 < Real.log 2 := by linarith only [hl1]
  have : Real.exp x = (2 : ℝ) ^ (x / Real.log 2) := by
    rw [Mathri.Real.two_rpow_eq]; field_simp
  rw [this, ← Mathri.Real.two_rpow_int]
  refine Mathri.Real.two_rpow_le ?_
  rw [le_div_iff₀ hl0]
  push_cast
  nlinarith only [(abs_lt.1 hxa).1, hl1]

/-- **The program with FMA is faithful** in round-down, round-up and round-toward-zero, on finite
`|x| < 690`. -/
theorem expAny_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 690) :
    Fin64 (expAny T m x) ∧ |val (expAny T m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)) := by
  obtain ⟨ft, fq, ht1, ht2, hq, -, hV⟩ := expTQ_spec htab false m hx hxa
  exact fixFma_of hm ft fq ht1 ht2 hq (exp_big hxa) hV

/-- **The program without FMA is faithful** in round-down, round-up and round-toward-zero, on
finite `|x| < 690`. -/
theorem expnAny_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 690) :
    Fin64 (expnAny T m x) ∧ |val (expnAny T m x) - Real.exp (val x)| ≤ ulp (Real.exp (val x)) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := expTQ_spec htab true m hx hxa
  exact fixNoFma_of hm ft fq ht1 ht2 hq (exp_big hxa) htX hV

end Mathri.Exp
