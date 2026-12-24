/-
**The fast path of `powf_cr` keeps its promise**: where the flag of `Mathri.Pow.F32.Fast.fkRun` is `0`,
its value is `RN(x^y)`, for a normal `x > 0` other than `1` and a finite binary64 `|y| ≤ 2^128`
(`fkRun_spec`). The kernel is within `2^-38` of `x^y`, relatively, and the test leaves out every value
that close to a midpoint of binary32.
-/
module

public import Mathri.Pow.F32.CR.Fma.FastFn
public import Mathri.Log2.F64.Table
public import Mathri.Exp2.F64.P0.Table
public import Mathri.Pow.Spec
import Mathri.Pow.F32.CR.Fma.FastLog
import Mathri.Pow.F32.CR.Fma.FastExp
import Mathri.Pow.F32.CR.Fma.FastGate
import Mathri.Pow.F32.CR.Fma.FastRed
import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.Pow Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.Exp2 (p0TabOK)

/-- `2^d` near `1`. -/
private theorem pow_near {d : ℝ} (h : |d| ≤ 181 / 2 ^ 46) : |(2 : ℝ) ^ d - 1| ≤ 126 / 2 ^ 46 := by
  have g := Real.log_two_lt_d9
  have g0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have g1 : |Real.log 2| ≤ 6932 / 10000 := by rw [abs_of_pos g0]; linarith only [g]
  have a := pm h g1
  have b := Real.abs_exp_sub_one_sub_id_le (x := d * Real.log 2) (a.trans (by norm_num))
  rw [← Mathri.Real.two_rpow_eq] at b
  have c : (d * Real.log 2) ^ 2 ≤ (181 / 2 ^ 46 * (6932 / 10000)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
  have e := abs_add_le ((2 : ℝ) ^ d - 1 - d * Real.log 2) (d * Real.log 2)
  rw [sub_add_cancel] at e
  exact e.trans (by linarith only [a, b, c])

/-- The real-number part: from `log2 x` and `2^t` to `x^y`. -/
private theorem real {L Y g t e : ℝ} (hg : |g - L| ≤ 14 / 10 / 2 ^ 46 * |L|)
    (ht : |t - Y * g| ≤ 1 / 9007199254740992 * |Y * g| + 1 / 2 ^ 200) (t1 : |t| ≤ 127) (e0 : 0 < e)
    (he : |e - (2 : ℝ) ^ t| ≤ 67 / 100 / 2 ^ 40 * e) :
    |e - (2 : ℝ) ^ (Y * L)| ≤ 1 / 2 ^ 38 * e := by
  have a : |Y * g - Y * L| ≤ 14 / 10 / 2 ^ 46 * |Y * L| := by
    rw [← mul_sub, abs_mul, abs_mul Y L]
    have := mul_le_mul_of_nonneg_left hg (abs_nonneg Y)
    linarith only [this]
  have b := abs_le_of_sub a
  have c := abs_sub_abs_le_abs_sub (Y * g) t
  rw [abs_sub_comm] at c
  have c2 := abs_sub_abs_le_abs_sub (Y * L) (Y * g)
  rw [abs_sub_comm] at c2
  have d := abs_sub (Y * g - t) (Y * g - Y * L)
  rw [show Y * g - t - (Y * g - Y * L) = Y * L - t by ring, abs_sub_comm (Y * g) t] at d
  have n := pow_near (d := Y * L - t) (by linarith only [a, c, c2, d, ht, t1])
  have p := Mathri.Real.two_rpow_pos t
  have q : (2 : ℝ) ^ (Y * L) - (2 : ℝ) ^ t = (2 : ℝ) ^ t * ((2 : ℝ) ^ (Y * L - t) - 1) := by
    rw [mul_sub, ← Mathri.Real.two_rpow_add, mul_one]; congr 2; ring
  have r := pm (abs_of_pos p).le n
  rw [← q] at r
  have s := abs_sub (e - (2 : ℝ) ^ t) ((2 : ℝ) ^ (Y * L) - (2 : ℝ) ^ t)
  rw [sub_sub_sub_cancel_right] at s
  linarith only [r, s, he, e0, (abs_le.1 he).1]

private theorem log_le {x : Binary32} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) : |Real.logb 2 (F32.val x)| ≤ 128 := by
  obtain ⟨-, p, v⟩ := word_pos h1 h2
  obtain ⟨b1, b2⟩ := F32.wordAbs32_bounds (ExecFloat.Binary.toNatBits x)
  rw [← v] at b1 b2
  have c1 : (2 : ℝ) ^ (-128 : ℝ) ≤ F32.val x := by
    rw [show (-128 : ℝ) = ((-128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans b1
  have c2 : F32.val x ≤ (2 : ℝ) ^ (128 : ℝ) := by
    rw [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact b2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact abs_le.2 ⟨(Real.le_logb_iff_rpow_le (by norm_num) p).2 c1,
    (Real.logb_le_iff_le_rpow (by norm_num) p).2 c2⟩

private theorem flag_zero {a : Prop} [Decidable a] (h : (if a then 0#64 else 1#64) = 0#64) : a := by
  split_ifs at h with h1
  · exact h1
  · exact absurd h (by decide)

set_option exponentiation.threshold 2000 in
/-- **The fast path.** -/
theorem fkRun_spec {R Lh Ll T : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) (hT : p0TabOK T = true)
    {x : Binary32} {yd : Binary64} (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 255 * 2 ^ 23) (hx1 : F32.val x ≠ 1) (fy : Fin64 yd)
    (hy : |val yd| ≤ 2 ^ (128 : ℤ)) (h : (fkRun (fkTab R Lh Ll) (fkExp T) x yd).2 = 0#64) :
    |powR (F32.val x) (val yd)| < ovf32 ∧ F32.Fin32 (fkRun (fkTab R Lh Ll) (fkExp T) x yd).1 ∧
      F32.val (fkRun (fkTab R Lh Ll) (fkExp T) x yd).1 =
        Model.roundAt F32.fmt (powR (F32.val x) (val yd)) := by
  have hlog := log_le h1 h2
  obtain ⟨fg, eg⟩ := fkLog_spec (fkIn_spec hL h1 h2 hx1) hlog
  unfold fkRun at h ⊢
  simp only at h ⊢
  generalize fkLog (fkIn (fkTab R Lh Ll) x).1 (fkIn (fkTab R Lh Ll) x).2 = g at *
  have hgb : |val g| ≤ 129 := by have := abs_le_of_sub eg; linarith only [this, hlog]
  have ft : Fin64 (yd * g) := mul_fin fy fg ((pm hy hgb).trans (by
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (136 : ℤ) ≤ 1023))
    norm_num))
  have et := roundAt_err (val yd * val g)
  rw [← mul_val ft] at et
  by_cases hr : fkRange (yd * g) = true
  swap
  · rw [ite_eq_right hr] at h; exact absurd h (by decide)
  rw [ite_eq_left hr] at h ⊢
  have c1 : _ := hr
  unfold fkRange at c1
  have c2 := flag_zero h
  obtain ⟨fE, e1, e2, t1, eE⟩ := fkE_spec hT ft (of_decide_eq_true c1)
  have e0 : 0 < val (fkE (fkExp T) (yd * g)) := lt_of_lt_of_le (by positivity) e1
  have hR := real eg (weaken_η et) t1 e0 eE
  have hp : powR (F32.val x) (val yd) = (2 : ℝ) ^ (val yd * Real.logb 2 (F32.val x)) := by
    unfold powR
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
      (word_pos h1 h2).2.1]
  rw [← hp] at hR
  have gt := gate_spec fE e1 hR (of_decide_eq_true c2)
  obtain ⟨fz, vz⟩ := rnd_spec fE (by rw [abs_of_pos e0]; exact e2)
  refine ⟨?_, fz, by rw [vz, gt]⟩
  have p0 : 0 < powR (F32.val x) (val yd) := by rw [hp]; exact Mathri.Real.two_rpow_pos _
  rw [abs_of_pos p0, ovf32_def]
  have := (abs_le.1 hR).1
  have q : (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 := by norm_cast
  rw [q] at e2
  linarith only [this, e2]

end Mathri.Pow.F32.Fast
