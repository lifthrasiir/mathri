/-
`e^x` as one binary64 in any rounding mode with the last step one FMA: `Mathri.Exp.expE`'s table
and polynomial of every mode (`Mathri.Exp.expTQ`), then

    E = fma(t, q, t)

one rounding instead of two. On finite `|x| < 690`, `E` is within `5·2^-54·e^x` of `e^x` and
`e^x ≥ 2^-1002` (`expEF_spec`), the statement of `Mathri.Exp.expE_spec`: `t·q + t` is within
`53·2^-60·e^x` (`Mathri.Exp.expTQ_spec`) and the rounding costs `2^-52` of its result.
-/
module

public import Mathri.Exp.F64.AnyMode.Sum
import Mathri.Exp.F64.AnyMode.Kernel
import Mathri.F64.Mode
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Exp FloatLib.Floats
open Mathri.Exp2 (wSH43 anyTabOK anyTF anyTrF)

set_option exponentiation.threshold 2000

/-- `e^x ≈ fma(t, q, t)` in the mode `m`, from `exp`'s FMA-free table and polynomial. -/
noncomputable def expEF (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (expTQ true T m x).1 (expTQ true T m x).2 (expTQ true T m x).1 m

/-- `E ≈ e^x` of `x` (variable 0): `expnAnyIR` up to `q`, then `fma(t, q, t)`. -/
def expEFIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "E ~ exp(x). s = x*256/ln 2 + SH rounds x*256/ln 2 to an integer, k = s - SH,\nz = x - k*(ln 2/256) (ln 2/256 in two parts). The table gives t ~ 2^(k/256).") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wInvLn2)) (.f64 wSH43))
  (.let_ "k" (.sub64 (v# 0) (.f64 wSH43))
  (.let_ "z" (.add64 (.add64 (v# 2) (.mul64 (v# 0) (.f64 wNL2H))) (.mul64 (v# 0) (.f64 wNL2L)))
  (expIdxIR T
  (.note (.rem "exp(z) - 1 ~ q = z + tr + z^2*P(z), tr the correction of the table entry;\nE = t + t*q, here with one FMA.") <|
  (.let_ "z2" (.mul64 (v# 4) (v# 4))
  (.let_ "P" (.add64 (.add64 (.f64 wE2) (.mul64 (v# 5) (.f64 wE3)))
      (.mul64 (v# 0) (.add64 (.f64 wE4) (.mul64 (v# 5) (.f64 wE5)))))
  (.let_ "q" (.add64 (.add64 (v# 6) (v# 2)) (.mul64 (v# 1) (v# 0)))
  (.fma64 (v# 4) (v# 0) (v# 4)))))))))

theorem expEFIR_evalM (m : Mode) (pool : Nat → Binary32) (T : List (BitVec 64)) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (expEFIR T).evalM m pool (.cons x ρ) = expEF T m x := by
  unfold expEFIR expEF expTQ expSB expZ expK expS anyTF anyTrF expnQF expIdxIR
  simp only [Exp.evalM, Env.get, ↓reduceIte, d64]

/-- **`E` is within `5·2^-54·e^x` of `e^x`** in any mode, on finite `|x| < 690`. -/
theorem expEF_spec {T : List (BitVec 64)} (htab : anyTabOK T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 690) :
    Fin64 (expEF T m x) ∧ |val (expEF T m x) - Real.exp (val x)| ≤
    5 / 2 ^ 54 * Real.exp (val x) ∧
      (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := expTQ_spec htab true m hx hxa
  set t := (expTQ true T m x).1
  set q := (expTQ true T m x).2
  have ht0 : (0 : ℝ) ≤ val t := le_trans (by positivity) ht1
  have hq1 : |val q| ≤ 1 := hq.trans (by norm_num)
  have htq : |val t * val q| ≤ 2 ^ (1001 : ℤ) := by
    rw [abs_mul, abs_of_nonneg ht0]
    have := mul_le_mul ht2 hq1 (abs_nonneg _) (by positivity)
    linarith only [this]
  have hsum : |val t * val q + val t| ≤ 2 ^ (1023 : ℤ) := by
    have := abs_add_le (val t * val q) (val t)
    rw [abs_of_nonneg ht0] at this
    have h2 : (2 : ℝ) * 2 ^ (1001 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (22 : ℤ) * 2 ^ (1001 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [this, ht2, htq, h2]
  obtain ⟨fE, vE⟩ := Mathri.F64.fmaM_val m ft fq ft hsum
  have eE := roundAtM_err m (val t * val q + val t)
  rw [← vE] at eE
  have hX : (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x) := by
    have e : (2 : ℝ) ^ (-1000 : ℤ) = 4 * 2 ^ (-1002 : ℤ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h0 : (0 : ℝ) ≤ 2 ^ (-1002 : ℤ) := by positivity
    rw [e] at ht1
    linarith only [ht1, htX, h0]
  refine ⟨fE, ?_, hX⟩
  show |val (ExecFloat.Binary.fma t q t m) - Real.exp (val x)| ≤ _
  have hV0 : 0 ≤ Real.exp (val x) := le_trans (by positivity) hX
  have hη : 2 * η ≤ 1 / 2 ^ 72 * Real.exp (val x) := by
    have : 2 * η = 1 / 2 ^ 72 * 2 ^ (-1002 : ℤ) := by norm_num [η]
    rw [this]; exact mul_le_mul_of_nonneg_left hX (by norm_num)
  have h2 : |val t * val q + val t| ≤
      |val t * val q + val t - Real.exp (val x)| + Real.exp (val x) := by
    have := abs_add_le (val t * val q + val t - Real.exp (val x)) (Real.exp (val x))
    rw [show val t * val q + val t - Real.exp (val x) + Real.exp (val x) =
        val t * val q + val t by ring,
      abs_of_nonneg hV0] at this
    exact this
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  rw [hu] at eE
  have h3 := abs_add_le (val (ExecFloat.Binary.fma t q t m) - (val t * val q + val t))
    (val t * val q + val t - Real.exp (val x))
  rw [show val (ExecFloat.Binary.fma t q t m) - (val t * val q + val t) +
    (val t * val q + val t - Real.exp (val x)) = val (ExecFloat.Binary.fma t q t m) -
    Real.exp (val x) by ring] at h3
  have h4 : 1 / 2 ^ 52 * |val t * val q + val t| ≤
      1 / 2 ^ 52 * (53 / 2 ^ 60 * Real.exp (val x) + Real.exp (val x)) :=
    mul_le_mul_of_nonneg_left (by linarith only [h2, hV]) (by norm_num)
  linarith only [h3, eE, hV, h4, hη, hV0]

end Mathri.Erfc
