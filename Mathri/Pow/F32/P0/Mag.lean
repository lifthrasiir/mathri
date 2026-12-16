/-
The faithful binary32 powers with FMA (`Mathri.Pow.pqMag` in the shells): within an ulp of
`|x|^y`, with no axiom.

With `X = |x|`, `Y` the exponent (`|Y| ≤ 2^128`) and `ℓ = log2 X`, the logarithm gives `L` within
`2^-35·|ℓ| + 8η` of `ℓ` (`Mathri.Pow.pqLog_spec`) and `t = RN(Y·L)` (`pqT_spec`):

* `-151 ≤ t < 128`: `|t - Y·ℓ| ≤ 2^-27` (`|Y·L| ≤ 152`, so `|Y·ℓ| ≤ 153`);
* `t < -151`: `Y·ℓ < -150.9`, so `X^Y < 2^-150`, which rounds to `+0`;
* `t ≥ 128`: `Y·ℓ ≥ 128 - 2^-27`, so `X^Y` is beyond the overflow threshold.

On the middle range `E` is within `2^-35·2^t` of `2^t` (`pqE_spec`), so within `2^-26·X^Y` of `X^Y`
(`pqCore_spec2`), and `RN32(E)` within an ulp of it (`pqMag_p0`). For `pownf` on `|n| ≥ 2^53`,
`(double)n` is inexact, but `|x|^n` is out of range unless `|x| = 1`, and the core says so
(`pqMag_big`, as `Mathri.Pow.pwMag_big`).
-/
module

public import Mathri.Pow.F32.P0.Kernel
public import Mathri.Pow.F32.P0.Core
public import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.P0.Spec
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The exponent `t` -/

/-- The real part of the bound on `t`. -/
private theorem pq_t_real {Y ℓ L tv : ℝ} (hL : |L - ℓ| ≤ 1 / 2 ^ 35 * |ℓ| + 8 * η)
    (hY : |Y| ≤ 2 ^ 128) (ht : |tv - Y * L| ≤ u * |Y * L| + η) :
    (-151 ≤ tv → tv < 128 → |tv - Y * ℓ| ≤ 1 / 2 ^ 27) ∧
      (tv < -151 → Y * ℓ < -150.9) ∧ (128 ≤ tv → 128 - 1 / 2 ^ 27 ≤ Y * ℓ) := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at ht
  have hε0 : |Y| * (8 * η) ≤ 1 / 2 ^ 60 := by
    have h1 : |Y| * (8 * η) ≤ 2 ^ 128 * (8 * (1 / 2 ^ 200)) :=
      mul_le_mul hY (by linarith) (by positivity) (by positivity)
    have h2 : (2 : ℝ) ^ 128 * (8 * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  have hd : |Y * L - Y * ℓ| ≤ 1 / 2 ^ 35 * |Y * ℓ| + 1 / 2 ^ 60 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    rw [mul_add] at this
    have e : |Y| * (1 / 2 ^ 35 * |ℓ|) = 1 / 2 ^ 35 * |Y * ℓ| := by rw [abs_mul]; ring
    linarith
  generalize Y * L = P at ht hd
  generalize Y * ℓ = Q at hd ⊢
  generalize η = E at hη0 hη1 ht
  obtain ⟨ht1, ht2⟩ := abs_le.1 ht
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd
  rcases abs_cases P with ⟨hP, hP0⟩ | ⟨hP, hP0⟩ <;>
    rcases abs_cases Q with ⟨hQ, hQ0⟩ | ⟨hQ, hQ0⟩ <;>
    rw [hP] at ht1 ht2 <;> rw [hQ] at hd1 hd2 <;>
    exact ⟨fun h1 h2 => abs_le.2 ⟨by linarith, by linarith⟩, fun h1 => by linarith,
      fun h1 => by linarith⟩

/-- `t = Y·L` against `Y·log2 X`, on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`. -/
theorem pqT_spec {c1 c2 c3 c4 : ℚ} (hL : PqLInst c1 c2 c3 c4) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := yd * pqLog (ofW32 ax)
    let Yℓ := val yd * Real.logb 2 X
    Fin64 t ∧ (-151 ≤ val t → val t < 128 → |val t - Yℓ| ≤ 1 / 2 ^ 27) ∧
      (val t < -151 → Yℓ < -150.9) ∧ (128 ≤ val t → 128 - 1 / 2 ^ 27 ≤ Yℓ) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨hLf, hLb⟩ := pqLog_spec hL hxf hx0
  set L := val (pqLog (ofW32 ax)) with hLd
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  have hLa : |L| ≤ 151 := by
    have := abs_sub_abs_le_abs_sub L ℓ
    have hη : η ≤ 1 / 2 ^ 200 := η_le
    have : 1 / 2 ^ 35 * |ℓ| ≤ 1 / 2 ^ 35 * 150 := mul_le_mul_of_nonneg_left hℓ (by positivity)
    linarith
  have htf : Fin64 t := mul_fin hyf hLf (by
    rw [abs_mul]
    calc |Y| * |L| ≤ 2 ^ (128 : ℤ) * 151 := mul_le_mul hy hLa (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
  have htv : |val t - Y * L| ≤ u * |Y * L| + η := by
    show |val (yd * pqLog (ofW32 ax)) - Y * L| ≤ _
    rw [mul_val htf]; exact roundAt_err _
  have hy' : |Y| ≤ 2 ^ 128 := by rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num]; exact hy
  exact ⟨htf, pq_t_real hLb hy' htv⟩

/-- `|2^d - 1| ≤ 1.4·2^-27` for `|d| ≤ 2^-27`. -/
private theorem two_rpow_sub_one_27 {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 27) :
    |(2 : ℝ) ^ d - 1| ≤ 14 / 10 / 2 ^ 27 := by
  obtain ⟨-, l2⟩ := Mathri.Real.ln2_mem
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hdL : |d * Real.log 2| ≤ 7 / 10 / 2 ^ 27 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |d| * Real.log 2 ≤ 1 / 2 ^ 27 * (7 / 10) :=
          mul_le_mul hd hL hL0.le (by positivity)
      _ = 7 / 10 / 2 ^ 27 := by ring
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (hdL.trans (by norm_num))
  linarith

/-- The three cases of the core on `X = |x| > 0` and an exponent `|Y| ≤ 2^128`. -/
theorem pqCore_spec2 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4)
    (hE : PqEInst e1 e2 e3) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64} (hyf : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    let X := F32.val (ofW32 ax)
    let t := yd * pqLog (ofW32 ax)
    Fin64 t ∧ (val t < -151 → X ^ val yd < 2 ^ (-150 : ℤ)) ∧
      (128 ≤ val t → ovf32 ≤ X ^ val yd) ∧
      (-151 ≤ val t → val t < 128 →
        Fin64 (pqE t) ∧ |val (pqE t) - X ^ val yd| ≤ 1 / 2 ^ 26 * X ^ val yd) := by
  intro X t
  set ℓ := Real.logb 2 X with hℓd
  set Y := val yd with hYd
  obtain ⟨htf, hmid, hlo, hhi⟩ := pqT_spec hL hxf hx0 hyf hy
  have hXY : X ^ Y = (2 : ℝ) ^ (Y * ℓ) := rpow_eq_two_rpow hx0 Y
  refine ⟨htf, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [hXY]
    have := hlo h
    calc (2 : ℝ) ^ (Y * ℓ) < 2 ^ ((-150 : ℤ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
  · rw [hXY]
    have := hhi h
    have h1 : (2 : ℝ) ^ ((128 : ℤ) : ℝ) * 2 ^ (-(1 / 2 ^ 27 : ℝ)) ≤ 2 ^ (Y * ℓ) := by
      rw [← Mathri.Real.two_rpow_add]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have h2 := two_rpow_sub_one_27 (d := -(1 / 2 ^ 27 : ℝ)) (by rw [abs_neg, abs_of_pos (by norm_num)])
    rw [Mathri.Real.two_rpow_int] at h1
    generalize (2 : ℝ) ^ (-(1 / 2 ^ 27 : ℝ)) = q at h1 h2
    generalize (2 : ℝ) ^ (Y * ℓ) = P at h1 ⊢
    have h3 : 1 - 14 / 10 / 2 ^ 27 ≤ q := by
      have := (abs_le.1 h2).1; linarith
    have h4 : ovf32 ≤ (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 27) := by
      rw [ovf32_def]; norm_num
    have h5 : (2 : ℝ) ^ (128 : ℤ) * (1 - 14 / 10 / 2 ^ 27) ≤ (2 : ℝ) ^ (128 : ℤ) * q :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · obtain ⟨hEf, hEb⟩ := pqE_spec hE htf h1 h2
    refine ⟨hEf, ?_⟩
    have hd := hmid h1 h2
    set d := val t - Y * ℓ with hdd
    have h2t : (2 : ℝ) ^ val t = 2 ^ (Y * ℓ) * 2 ^ d := by
      rw [← Mathri.Real.two_rpow_add]; congr 1; ring
    have hs := two_rpow_sub_one_27 hd
    rw [hXY]
    set P := (2 : ℝ) ^ (Y * ℓ) with hPd
    have hP0 : 0 < P := Mathri.Real.two_rpow_pos _
    rw [h2t] at hEb
    have hq1 : |P * 2 ^ d - P| ≤ P * (14 / 10 / 2 ^ 27) := by
      rw [show P * 2 ^ d - P = P * (2 ^ d - 1) by ring, abs_mul, abs_of_pos hP0]
      exact mul_le_mul_of_nonneg_left hs hP0.le
    have hq2 : P * 2 ^ d ≤ P * (1 + 14 / 10 / 2 ^ 27) := by
      have := (abs_le.1 hs).2
      exact mul_le_mul_of_nonneg_left (by linarith) hP0.le
    have e : val (pqE t) - P = (val (pqE t) - P * 2 ^ d) + (P * 2 ^ d - P) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h3 : 1 / 2 ^ 35 * (P * 2 ^ d) ≤ 1 / 2 ^ 35 * (P * (1 + 14 / 10 / 2 ^ 27)) :=
      mul_le_mul_of_nonneg_left hq2 (by norm_num)
    have h4 : 1 / 2 ^ 35 * (P * (1 + 14 / 10 / 2 ^ 27)) + P * (14 / 10 / 2 ^ 27) ≤
        1 / 2 ^ 26 * P := by nlinarith only [hP0]
    linarith only [hEb, hq1, h3, h4]

/-! ## The faithful magnitude -/

private theorem max32_eq' : max32 = 340282346638528859811704183484516925440 := by
  rw [max32_def]; norm_num

set_option maxRecDepth 8000 in
/-- **The faithful magnitude.** On finite `X = |x| > 0` and `|Y| ≤ 2^128`, the core returns a word
below `2^31` within an ulp of `X^Y`, or `+∞` past the largest finite value. -/
theorem pqMag_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) {yd : Binary64}
    (hyf : Fin64 yd) (hy : |val yd| ≤ 2 ^ (128 : ℤ)) :
    (pqMag ax yd).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pqMag ax yd)) (F32.val (ofW32 ax) ^ val yd) 0 := by
  obtain ⟨htf, hlo, hhi, hmid⟩ := pqCore_spec2 hL hE hxf hx0 hyf hy
  have hR0 : 0 < F32.val (ofW32 ax) ^ val yd := Real.rpow_pos_of_pos hx0 _
  generalize F32.val (ofW32 ax) ^ val yd = R at hlo hhi hmid hR0 ⊢
  have hu := F32.ulp_ge R
  rw [abs_of_pos hR0] at hu
  obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec R
  have hinf : infOf32 R = ofW32 0x7f800000#32 := by
    unfold infOf32; rw [ite_eq_right (not_lt.2 hR0.le)]; rfl
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pqMag
  simp only []
  generalize yd * pqLog (ofW32 ax) = t at htf hlo hhi hmid ⊢
  by_cases h1 : t < f64w wM151
  · -- `+0`
    rw [lt_iff htf hM151f, hM151] at h1
    simp only [decide_eq_true (show t < f64w wM151 from (lt_iff htf hM151f).2 (by
      rw [hM151]; exact h1)), ite_true, BitVec.toNat_ofNat]
    refine ⟨by norm_num, Or.inl ⟨zero_w32.1, ?_⟩⟩
    rw [zero_w32.2, zero_sub, abs_neg, abs_of_pos hR0, zpow_zero, one_mul, huc]
    have := hlo h1
    calc R ≤ 2 ^ (-150 : ℤ) := this.le
      _ ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
  · have h1' : -151 ≤ val t := by
      rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      simp only [decide_eq_true h2, ite_true]
      obtain ⟨hEf, hEb⟩ := hmid h1' h2'
      generalize pqE t = e at hEf hEb
      have hEb' := abs_le.1 hEb
      have hε : 1 / 2 ^ 26 * R ≤ F32.ulp R / 2 := by
        have := F32.half_ulp_rel R
        rw [abs_of_pos hR0] at this
        have h25 : (1 / 2 ^ 26 : ℝ) ≤ 2 ^ (-25 : ℤ) := by norm_num
        nlinarith only [this, h25, hR0]
      have he0 : 0 < val e := by
        have : 1 / 2 ^ 26 * R < R := by nlinarith only [hR0]
        linarith only [hEb'.1, this]
      have hw : (wordOf (rndF e)).toNat = ExecFloat.Binary.toNatBits (rndF e) := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (F32.bits32_lt _)
      have hofw : ofW32 (wordOf (rndF e)) = rndF e := by
        show ExecFloat.Binary.ofNatBits (wordOf (rndF e)).toNat = _
        rw [hw]; exact ExecFloat.Binary.ofNatBits_toNatBits _
      rw [hofw, hw]
      refine ⟨rnd_bits_pos hEf he0, ?_⟩
      by_cases hzl : val e < 340282356779733661637539395458142568448
      · obtain ⟨f1, v1⟩ := rnd_spec_ovf hEf he0.le hzl
        refine Or.inl ⟨f1, ?_⟩
        rw [v1, zpow_zero, one_mul]
        exact F32.faithful (hEb.trans hε)
      · right
        refine ⟨by rw [rnd_inf hEf (not_lt.1 hzl), hinf]; rfl, ?_⟩
        rw [abs_of_pos hR0, max32_eq', zpow_zero, one_mul]
        have hul : 0 ≤ F32.ulp R := le_trans (by positivity) hu
        have : (1 + 1 / 2 ^ 26) * R ≥ 340282356779733661637539395458142568448 := by
          linarith only [hEb'.2, not_lt.1 hzl]
        nlinarith only [this, hul, hR0]
    · -- `+∞`
      have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      refine ⟨by norm_num, Or.inr ⟨hinf.symm, ?_⟩⟩
      have := hhi h2'
      rw [abs_of_pos hR0, max32_eq', zpow_zero, one_mul]
      rw [ovf32_eq] at this
      have hul : 0 ≤ F32.ulp R := le_trans (by positivity) hu
      linarith only [this, hul]

end Mathri.Pow
