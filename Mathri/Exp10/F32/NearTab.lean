/-
The reduction and the table kernel of `mathri_exp10f_cr` (`Mathri.Exp10.Tab`) in round-to-nearest alone, for
every `|x| < 45.2`: below `-45.16` the result is 0, and from `38.6` up `+∞`. As there, but `s` comes from
`x + 2^-24`, so that no subnormal `x` reaches the FMA (`Mathri.FastM.shiftF`); `r` is of `x` itself, and
as exact as before. `mathri_exp10f_p0` and `mathri_exp10f_in` run it.
-/
module

public import Mathri.Exp10.F32.CR.TabSpec
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `s`, from `x + 2^-24`. -/
noncomputable def sN (x : Binary32) : Binary32 := redFS .nearest 8 wC32 (shiftF x)

/-- The reduction around the rest of a kernel, in the context `[ux, x]`. -/
def redNIR (tail : Exp [.f64, .f64, .f32, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .note (.rem "s = 1.5*2^15 + k/256, k = x*256/log10(2) rounded; r = x - k*log10(2)/256;") <|
  .note (.rem "te = 2^(k/256) from a table by the bits of s.") <|
  .let_ "s" (.fma (.add (v# 1) (.f32 wShift)) (.f32 wC32) (.f32 (wBig 8)))
  (.let_ "r" (.fma64 (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 8))))) (.f64 wL64) (.ext (v# 2)))
  (.let_ "te" (teIR T8 44 (v# 1)) tail))

/-- The kernel. -/
noncomputable def kNF (x : Binary32) : Binary64 :=
  tail8F .nearest C10 (teF T8 44 (sN x)) (rF .nearest x (sN x))

/-- The MathriIR of the kernel. -/
def kNIR : Exp [.u32, .f32] .f64 := redNIR (tail8IR C10)

theorem kNIR_evalM (ux : BitVec 32) (x : Binary32) :
    kNIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kNF x := (rfl)

/-- The reduction: `log 10·r` is within `4.4·2^-52` of `x·log 10 - (k/256)·log 2`, for `|x| < 45.2`. -/
theorem red_near {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 452 / 10) :
    ∃ k : ℤ, |k| ≤ 38500 ∧ (ExecFloat.Binary.toNatBits (sN x) : ℤ) = wBig 8 + k ∧
      Fin64 (rF .nearest x (sN x)) ∧ |val (rF .nearest x (sN x))| ≤ 60 / 100000 ∧
      |Real.log 10 * val (rF .nearest x (sN x)) -
        (F32.val x * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2)| ≤ 44 / 10 / 2 ^ 52 := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨cf, cv⟩ := c32
  obtain ⟨lf, lv⟩ := l64
  obtain ⟨gf, gv⟩ := shiftF_spec hx (hhi.trans (by norm_num))
  set X := F32.val x with hX
  set X₁ := F32.val (shiftF x) with hX₁
  have hz : |X₁ * (1741647 / 524288)| ≤ 1502 / 10 := by
    have := abs_le_of_sub gv
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1741647 / 524288)]
    linarith only [hhi, this]
  obtain ⟨k, hb, hkf, hkv, hkx⟩ := redFma_near (b := 8) (by norm_num) gf cf
    (by rw [cv, ← hX₁]; linarith only [hz])
  rw [e8] at hkv hkx
  rw [cv, ← hX₁] at hkx
  obtain ⟨xf, xv⟩ := extM_spec .nearest hx
  rw [← hX] at xv
  change (ExecFloat.Binary.toNatBits (sN x) : ℤ) = _ at hb
  change Fin64 (redKd .nearest 8 (sN x)) at hkf
  change val (redKd .nearest 8 (sN x)) = _ at hkv
  set s := sN x
  have hnf := neg_fin hkf
  have hnv : val (-(redKd .nearest 8 s)) = -(k * (1 / 256)) := by rw [val_neg hkf, hkv]
  have hz' : |-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X| ≤ 597 / 1000000 := by
    have e : -(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X =
        X * (1 - 1741647 / 524288 * (5422874305198591 / 18014398509481984)) +
          (X₁ * (1741647 / 524288) - k * (1 / 256)) * (5422874305198591 / 18014398509481984) -
          (X₁ - X) * (1741647 / 524288 * (5422874305198591 / 18014398509481984)) := by ring
    have h1 := pm hhi.le (show
      |(1 - 1741647 / 524288 * (5422874305198591 / 18014398509481984) : ℝ)| ≤ 22 / 10 ^ 9 by
        rw [abs_le]; constructor <;> norm_num)
    have h2 := pm hkx (show |(5422874305198591 / 18014398509481984 : ℝ)| ≤ 30104 / 100000 by
      rw [abs_le]; constructor <;> norm_num)
    have h3 := pm gv (show
      |(1741647 / 524288 * (5422874305198591 / 18014398509481984) : ℝ)| ≤ 101 / 100 by
        rw [abs_le]; constructor <;> norm_num)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [h1, h2, h3]
  obtain ⟨rf, re⟩ := fmaM_err' .nearest hnf lf xf (by
    rw [xv, lv, hnv]
    exact hz'.trans ((by norm_num : (597 / 1000000 : ℝ) ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  rw [xv, lv, hnv, two_u] at re
  have hη := two_η
  have re' : |val (rF .nearest x s) -
      (-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X)| ≤ 6 / 10000 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 52 * (597 / 1000000) + 1 / 2 ^ 1000 ≤ 6 / 10000 / 2 ^ 52 := by norm_num
    have := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    exact re.trans (by linarith only [this, hη, n])
  have hk : |k| ≤ 38500 := by
    have h1 := abs_le.1 hz
    have h2 := abs_le.1 hkx
    have a1' : (k : ℝ) < 38500 := by linarith only [h1.2, h2.1]
    have a2' : (-38500 : ℝ) < k := by linarith only [h1.1, h2.2]
    have b1 : k < 38500 := by exact_mod_cast a1'
    have b2 : -38500 < k := by exact_mod_cast a2'
    rw [abs_le]; constructor <;> omega
  refine ⟨k, hk, hb, rf, ?_, ?_⟩
  · have := abs_le_of_sub re'
    have n : (6 : ℝ) / 10000 / 2 ^ 52 + 597 / 1000000 ≤ 60 / 100000 := by norm_num
    linarith only [this, hz', n]
  · obtain ⟨hL0, hL1⟩ := l10_bounds
    have hkr : |(k : ℝ) * (1 / 256)| ≤ 1504 / 10 := by
      have h1 : |(k : ℝ)| ≤ 38500 := by rw [← Int.cast_abs]; exact_mod_cast hk
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 256)]
      linarith only [h1]
    have e : Real.log 10 * val (rF .nearest x s) - (X * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2) =
        Real.log 10 * (val (rF .nearest x s) -
          (-(k * (1 / 256)) * (5422874305198591 / 18014398509481984) + X)) +
        k * (1 / 256) *
          (Real.log 2 - Real.log 10 * (5422874305198591 / 18014398509481984)) := by
      push_cast; ring
    rw [e]
    have h1 := pm (show |Real.log 10| ≤ 2303 / 1000 by
      rw [abs_of_nonneg (by linarith only [hL0])]; exact hL1) re'
    have h2 := pm hkr l64_ln
    refine (abs_add_le _ _).trans ?_
    have n : (2303 : ℝ) / 1000 * (6 / 10000 / 2 ^ 52) + 1504 / 10 * (291 / 10000 / 2 ^ 52) ≤
        44 / 10 / 2 ^ 52 := by norm_num
    linarith only [h1, h2, n]

/-- **The kernel** for `|x| < 45.2`: within `7.5·2^-52·10^x` of `10^x`. -/
theorem kNF_err {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 452 / 10) :
    Fin64 (kNF x) ∧ |val (kNF x) - (10 : ℝ) ^ F32.val x| ≤
      75 / 10 / 2 ^ 52 * (10 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := red_near hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec .nearest T8_ok (by norm_num) C10_ok C10_poly (by norm_num) ln10_near
    (by norm_num) ln10_R hb (by omega) (by omega) hrf (hra.trans (by norm_num))
  refine ⟨yf, ?_⟩
  have h := exp_shift (Mathri.Real.two_rpow_pos _) (by norm_num) (by norm_num) (by norm_num) hrd ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2) = (10 : ℝ) ^ F32.val x := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    congr 1; ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.rpow_pos_of_pos (by norm_num) _).le)

end Mathri.Exp10.Tab
