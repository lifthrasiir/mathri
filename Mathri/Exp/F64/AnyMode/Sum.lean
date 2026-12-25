/-
`e^x` as one binary64 in any rounding mode, for kernels that multiply it on: `exp`'s FMA-free table
and polynomial of every mode (`Mathri.Exp.expTQ`), then

    E = t + t·q

with two roundings. On finite `|x| < 690`, `E` is within `5·2^-54·e^x` of `e^x`, and `e^x ≥ 2^-1002` (`expE_spec`):
`t·q + t` is within `53·2^-60·e^x` (`Mathri.Exp.expTQ_spec`), `|t·q| ≤ t/499` with
`t ≤ 2·e^x·100/99`, and each rounding costs `2^-52` of its result. `expEIR` is the program.
-/
module

public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Table
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (wSH43 anyTabOK anyTF anyTrF)

set_option exponentiation.threshold 2000

/-- `e^x ≈ t + t·q` in the mode `m`, from `exp`'s FMA-free table and polynomial. -/
noncomputable def expE (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.add (expTQ true T m x).1
    (ExecFloat.Binary.mul (expTQ true T m x).1 (expTQ true T m x).2 m) m

/-- `E ≈ e^x` of `x` (variable 0): `expnAnyIR` up to `q`, then `t + t·q`. -/
def expEIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "E, about e^x: s = 1.5*2^43 + n/512 with n about x*512/log(2).") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wInvLn2)) (.f64 wSH43))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  -- z: [z, k, s, x]
  (.note (.rem "z = x - n*log(2)/512, with log(2)/512 in two parts.") <|
    .let_ "z" (.add64 (.add64 (v# 2) (.mul64 (v# 0) (.f64 wNL2H))) (.mul64 (v# 0) (.f64 wNL2L)))
  (expIdxIR T
  -- z2: [z2, tr, t, idx, sb, z, k, s, x]
  (.note (.rem "q is about e^z - 1 plus the table's tail; E = t + t*q.") <|
    .let_ "z2" (.mul64 (v# 4) (v# 4))
  -- P: [P, z2, tr, t, idx, sb, z, ...]
  (.let_ "P" (.add64 (.add64 (.f64 wE2) (.mul64 (v# 5) (.f64 wE3)))
      (.mul64 (v# 0) (.add64 (.f64 wE4) (.mul64 (v# 5) (.f64 wE5)))))
  -- q: [q, P, z2, tr, t, ...]
  (.let_ "q" (.add64 (.add64 (v# 6) (v# 2)) (.mul64 (v# 1) (v# 0)))
  -- E = t + t·q
  (.add64 (v# 4) (.mul64 (v# 4) (v# 0)))))))))

theorem expEIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (expEIR T).evalM m pool (.cons x ρ) = expE T m x := by
  unfold expEIR expE expTQ expSB expZ expK expS anyTF anyTrF expnQF expIdxIR
  simp only [Exp.evalM, Env.get, ↓reduceIte, d64]

/-- The two roundings, on reals. -/
private theorem sum_real {t q p E V : ℝ} (hV : (2 : ℝ) ^ (-1002 : ℤ) ≤ V) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * V * (100 / 99)) (hq : |q| ≤ 1 / 499) (hS : |t * q + t - V| ≤ 53 / 2 ^ 60 * V)
    (hp : |p - t * q| ≤ 2 * u * |t * q| + 2 * η) (hE : |E - (t + p)| ≤ 2 * u * |t + p| + 2 * η) :
    |E - V| ≤ 5 / 2 ^ 54 * V := by
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 72 * V := by
    have : 2 * η = 1 / 2 ^ 72 * 2 ^ (-1002 : ℤ) := by norm_num [η]
    rw [this]; exact mul_le_mul_of_nonneg_left hV (by norm_num)
  have htq : |t * q| ≤ t / 499 := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul_of_nonneg_left hq ht0
    linarith only [this]
  rw [hu] at hp hE
  have hp' : |p - t * q| ≤ 1 / 2 ^ 52 * (t / 499) + 1 / 2 ^ 72 * V := by
    linarith only [hp, htq, hη]
  have h1 : |t + p - V| ≤ 53 / 2 ^ 60 * V + 1 / 2 ^ 52 * (t / 499) + 1 / 2 ^ 72 * V := by
    have := abs_add_le (t * q + t - V) (p - t * q)
    rw [show t * q + t - V + (p - t * q) = t + p - V by ring] at this
    linarith only [this, hS, hp']
  have h2 : |t + p| ≤ |t + p - V| + V := by
    have := abs_add_le (t + p - V) V
    rw [show t + p - V + V = t + p by ring, abs_of_nonneg (le_trans (by positivity) hV)] at this
    exact this
  have h3 := abs_add_le (E - (t + p)) (t + p - V)
  rw [show E - (t + p) + (t + p - V) = E - V by ring] at h3
  have hV0 : 0 ≤ V := le_trans (by positivity) hV
  linarith only [h3, hE, h1, h2, hη, ht, hV0]

/-- **`E` is within `5·2^-54·e^x` of `e^x`** in any mode, on finite `|x| < 690`. -/
theorem expE_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expE T m x) ∧ |val (expE T m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := expTQ_spec htab true m hx hxa
  set t := (expTQ true T m x).1
  set q := (expTQ true T m x).2
  have ht0 : (0 : ℝ) ≤ val t := le_trans (by positivity) ht1
  have hq1 : |val q| ≤ 1 := hq.trans (by norm_num)
  have htq : |val t * val q| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul ht2 hq1 (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ (1001 : ℤ) * 1 ≤ 2 ^ (1023 : ℤ) := by
      rw [mul_one]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, h2]
  obtain ⟨fp, ep⟩ := mulM_err (m := m) ft fq htq
  have hpb : |val (ExecFloat.Binary.mul t q m)| ≤ 2 * 2 ^ (1001 : ℤ) := by
    have h1 : |val t * val q| ≤ 2 ^ (1001 : ℤ) := by
      rw [abs_mul, abs_of_nonneg ht0]
      have := mul_le_mul ht2 hq1 (abs_nonneg _) (by positivity)
      linarith only [this]
    have h2 : 2 * u * |val t * val q| + 2 * η ≤ 2 ^ (1001 : ℤ) := by
      have hu : 2 * u ≤ 1 / 2 := by norm_num [u]
      have hη : 2 * η ≤ 1 / 2 * 2 ^ (1001 : ℤ) := by norm_num [η]
      have h3 := add_le_add (mul_le_mul hu h1 (abs_nonneg _) (by norm_num)) hη
      rwa [← add_mul, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, one_mul] at h3
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul t q m)) (val t * val q)
    linarith only [this, ep, h1, h2]
  have hsum : |val t + val (ExecFloat.Binary.mul t q m)| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val t) (val (ExecFloat.Binary.mul t q m))
    rw [abs_of_nonneg ht0] at this
    have h2 : (3 : ℝ) * 2 ^ (1001 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (22 : ℤ) * 2 ^ (1001 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [this, ht2, hpb, h2]
  obtain ⟨fE, eE⟩ := addM_err (m := m) ft fp hsum
  have hX : (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 4 * 2 ^ (-1002 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ (-1002 : ℤ) := by positivity
    rw [e] at ht1
    linarith only [ht1, htX, h0]
  exact ⟨fE, sum_real hX ht0 htX hq hV ep eE, hX⟩

end Mathri.Exp
