/-
The exponential of the binary64 `tanh` accurate path is accurate (`thExpAcc_spec`): on the word of
`m = -2a`, `a ∈ [1/8, 20]`, `Y1/X1` of `Mathri.Sinh.thExpXY` is within `2^-120·tanh a` of `tanh a`.

`exp`'s reduction `Y` of `m` is at most `2` below `(m/log 2 + 2048)·2^128`
(`Mathri.Exp.ae64Red_spec_abs`), so `exp2`'s kernel gives `q = (2^128 + R)·2^(ie' - 2176)` within
`2^-124·E` below `E = e^-2a ≤ 0.7806` (`Mathri.Sinh.chKer_bounds`), and `P = q·2^197` exactly
(`ie' ≥ 1979`). Then `Y1/X1 = (1 - q)/(1 + q)` and `tanh a = (1 - E)/(1 + E)`
(`Mathri.Sinh.tanh_exp`) differ by at most `2·(E - q)/(1 + E) ≤ 2^-120·tanh a` (`thCR_exp_quot`).
-/
module

public import Mathri.Sinh.F64.CR.TanhAcc
public import Mathri.Sinh.F64.CR.AccKer
import Mathri.Sinh.F64.TanhKernel
import Mathri.Real.Exp
public import Mathri.Exp.F64.CR.AccRed
import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (A64Data a64KerY A64DataOK)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The quotient on reals. -/
private theorem thCR_exp_quot {q e : ℝ} (hq : e - e / 2 ^ 124 ≤ q) (hq2 : q ≤ e) (he0 : 0 ≤ e)
    (he : e ≤ 7806 / 10000) :
    |(1 - q) / (1 + q) - (1 - e) / (1 + e)| ≤ (1 - e) / (1 + e) / 2 ^ 120 := by
  have hq0 : 0 ≤ q := by linarith only [hq, he0]
  have h1q : 0 < 1 + q := by linarith only [hq0]
  have h1e : 0 < 1 + e := by linarith only [he0]
  have e1 : (1 - q) / (1 + q) - (1 - e) / (1 + e) = 2 * (e - q) / ((1 + q) * (1 + e)) := by
    field_simp; ring
  have hnn : 0 ≤ 2 * (e - q) / ((1 + q) * (1 + e)) := div_nonneg (by linarith only [hq2]) (by positivity)
  rw [e1, abs_of_nonneg hnn]
  rw [div_le_iff₀ (by positivity)]
  have e2 : (1 - e) / (1 + e) / 2 ^ 120 * ((1 + q) * (1 + e)) = (1 - e) * (1 + q) / 2 ^ 120 := by
    field_simp
  rw [e2]
  have : 2 * (e - q) ≤ 2 * (e / 2 ^ 124) := by linarith only [hq]
  have : 2 * (e / 2 ^ 124) ≤ (1 - e) / 2 ^ 120 := by linarith only [he]
  have : (1 - e) / 2 ^ 120 ≤ (1 - e) * (1 + q) / 2 ^ 120 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + q by linarith only [hq0])
      (show 0 ≤ 1 - e by linarith only [he])
    linarith only [this]
  linarith only [‹2 * (e - q) ≤ 2 * (e / 2 ^ 124)›, ‹2 * (e / 2 ^ 124) ≤ (1 - e) / 2 ^ 120›, this]

/-- **The exponential is accurate**: on a finite `m = -2a`, `a ∈ [1/8, 20]`, with `Y` the reduction
of `m`. -/
theorem thExpAcc_spec {I : ℕ} (hI : Mathri.Exp.AE64Inst I) {E : A64Data} (hE : A64DataOK E = true)
    {m : Binary64} (fm : Fin64 m) {a : ℝ} (hm : val m = -(2 * a)) (ha0 : 1 / 8 ≤ a) (ha1 : a ≤ 20) :
    967 ≤ ExecFloat.Binary.toNatBits m / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits m / 2 ^ 52 % 2048 ≤ 1032 ∧
      Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m) < 2 ^ 140 ∧
      1990 ≤ Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m) / 2 ^ 128 ∧
      Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m) / 2 ^ 128 ≤ 2047 ∧
      (a64KerY E (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m))).1 < 2 ^ 128 ∧
      thExpP E (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m)) < 2 ^ 197 ∧
      |((thExpXY E (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m))).2 : ℝ) /
          (thExpXY E (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m))).1 - Real.tanh a| ≤
        Real.tanh a / 2 ^ 120 := by
  have hL1 := thLog2_gt
  have hL2 : Real.log 2 < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have hma : |val m| = 2 * a := by rw [hm, abs_neg, abs_of_pos (by linarith only [ha0])]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := Mathri.Exp.ae64Red_spec_abs hI fm
    (by rw [hma]; nlinarith only [ha1, hL1]) (by rw [hma]; linarith only [ha0])
  set Y := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits m) with hYd
  set Z := val m / Real.log 2 with hZd
  obtain ⟨hk1, hk2, hR, hz1, hz2⟩ := chKer_bounds hE hY1 hY2
  set R := (a64KerY E Y).1 with hRd
  set ie := Y / 2 ^ 128 with hied
  -- `Z ∈ [-57.8, -0.36]`
  have hZ1 : Z ≤ -36 / 100 := by
    rw [hZd, div_le_iff₀ hL0, hm]; nlinarith only [ha0, hL2]
  have hZ0 : -578 / 10 ≤ Z := by
    rw [hZd, le_div_iff₀ hL0, hm]; nlinarith only [ha1, hL1]
  have hie1 : 1990 ≤ ie := by
    have : (1989 : ℝ) < ie := by linarith only [hz2, hZ0]
    exact_mod_cast this
  have hie2 : ie ≤ 2047 := by
    have : (ie : ℝ) < 2048 := by linarith only [hz1, hZ1]
    have : ie < 2048 := by exact_mod_cast this
    omega
  have hY140 : Y < 2 ^ 140 := by
    have : (Y : ℝ) < 2 ^ 140 := by
      have : (Z + 2048) * 2 ^ 128 < 2 ^ 140 := by nlinarith only [hZ1]
      linarith only [hY1, this]
    exact_mod_cast this
  -- `E = e^-2a = 2^Z`
  have h2Z : (2 : ℝ) ^ Z = Real.exp (-2 * a) := by
    rw [Mathri.Real.exp_eq_two_rpow, hZd, hm]; ring_nf
  rw [h2Z] at hk1 hk2
  have hEle := exp_m2a_le ha0
  have hE0 := Real.exp_pos (-2 * a)
  set Ex := Real.exp (-2 * a)
  -- `P = q·2^197`
  set q := (2 ^ 128 + (R : ℝ)) * 2 ^ ((ie : ℤ) - 2048 - 128) with hqd
  have hP : (thExpP E Y : ℝ) = q * 2 ^ 197 := by
    have h79 : 1979 ≤ ie := le_trans (by norm_num) hie1
    have hz : (2 : ℝ) ^ ((ie : ℤ) - 2048 - 128) * 2 ^ 197 = (2 : ℝ) ^ (ie - 1979) := by
      rw [← zpow_natCast (2 : ℝ) (ie - 1979), ← zpow_natCast (2 : ℝ) 197, ← zpow_add₀ two_ne_zero]
      congr 1; rw [Nat.cast_sub h79]; push_cast; ring
    unfold thExpP
    rw [← hRd, ← hied, hqd]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_assoc, hz]
  have hq0 : 0 ≤ q := by rw [hqd]; positivity
  have hP197 : thExpP E Y < 2 ^ 197 := by
    have : (thExpP E Y : ℝ) < 2 ^ 197 := by
      rw [hP]; nlinarith only [hk2, hEle]
    exact_mod_cast this
  refine ⟨hE1, hE2, hY140, hie1, hie2, hR, hP197, ?_⟩
  have hX : ((thExpXY E Y).1 : ℝ) = 2 ^ 197 * (1 + q) := by
    simp only [thExpXY]; push_cast; rw [hP]; ring
  have hYv : ((thExpXY E Y).2 : ℝ) = 2 ^ 197 * (1 - q) := by
    simp only [thExpXY]; rw [Nat.cast_sub hP197.le]; push_cast; rw [hP]; ring
  rw [hX, hYv, mul_div_mul_left _ _ (by positivity), tanh_exp]
  have e3 : (1 / 2 - Ex / 2) / (1 / 2 + Ex / 2) = (1 - Ex) / (1 + Ex) := by
    field_simp
  rw [show Real.exp (-2 * a) = Ex from rfl, e3]
  exact thCR_exp_quot hk1 hk2 hE0.le hEle

end Mathri.Sinh
