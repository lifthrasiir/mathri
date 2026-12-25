/-
The reduction and the table kernel of `mathri_expf_cr` (`Mathri.Exp.Tab`) in round-to-nearest alone, for every
`|x| < 104`: below `-103.98` the result is 0, and from `88.8` up `+∞`. As there, but `s` comes from
`x + 2^-24`, so that no subnormal `x` reaches the FMA (`Mathri.FastM.shiftF`); `r` is of `x` itself, and
as exact as before. `mathri_expf_p0` and `mathri_expf_in` run it.
-/
module

public import Mathri.Exp.F32.CR.TabSpec
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.Tab

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

/-- `s`, from `x + 2^-24`. -/
noncomputable def sN (x : Binary32) : Binary32 := redFS .nearest 8 wC32 (shiftF x)

/-- The reduction around the rest of a kernel, in the context `[ux, x]`. -/
def redNIR (tail : Exp [.f64, .f64, .f32, .u32, .f32] .f64) : Exp [.u32, .f32] .f64 :=
  .note (.rem "s = 1.5*2^15 + k/256, k = x*256/log(2) rounded; r = x/log(2) - k/256;") <|
  .note (.rem "te = 2^(k/256) from a table by the bits of s.") <|
  .let_ "s" (.fma (.add (v# 1) (.f32 wShift)) (.f32 wC32) (.f32 (wBig 8)))
  (.let_ "r" (.fma64 (.ext (v# 2)) (.f64 wC64) (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 8))))))
  (.let_ "te" (teIR T8 44 (v# 1)) tail))

/-- The kernel. -/
noncomputable def kNF (x : Binary32) : Binary64 :=
  tail8F .nearest C2 (teF T8 44 (sN x)) (rF .nearest x (sN x))

/-- The MathriIR of the kernel. -/
def kNIR : Exp [.u32, .f32] .f64 := redNIR (tail8IR C2)

theorem kNIR_evalM (ux : BitVec 32) (x : Binary32) :
    kNIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kNF x := (rfl)

/-- The reduction: `log 2·r` against `x - (k/256)·log 2`, for `|x| < 104`. -/
theorem red_near {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 104) :
    ∃ k : ℤ, |k| ≤ 38500 ∧ (ExecFloat.Binary.toNatBits (sN x) : ℤ) = wBig 8 + k ∧
      Fin64 (rF .nearest x (sN x)) ∧ |val (rF .nearest x (sN x))| ≤ 198 / 100000 ∧
      |Real.log 2 * val (rF .nearest x (sN x)) - (F32.val x - k / (2 ^ 8 : ℕ) * Real.log 2)| ≤
        (3 / 1000 + 65 / 1000 * |F32.val x|) / 2 ^ 52 := by
  have e8 : (2 : ℝ) ^ (-((8 : ℕ) : ℤ)) = 1 / 256 := by norm_num
  obtain ⟨cf, cv⟩ := c32
  obtain ⟨df, dv⟩ := c64
  obtain ⟨gf, gv⟩ := shiftF_spec hx hhi
  set X := F32.val x with hX
  set X₁ := F32.val (shiftF x) with hX₁
  have hz : |X₁ * (12102203 / 8388608)| ≤ 1502 / 10 := by
    have := abs_le_of_sub gv
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12102203 / 8388608)]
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
  have hz' : |X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256))| ≤ 197 / 100000 := by
    have e : X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)) =
        X * (3248660424278399 / 2251799813685248 - 12102203 / 8388608) +
          (X₁ * (12102203 / 8388608) - k * (1 / 256)) - (X₁ - X) * (12102203 / 8388608) := by ring
    have h1 := pm hhi.le (show |(3248660424278399 / 2251799813685248 - 12102203 / 8388608 : ℝ)| ≤ 1 / 2 ^ 25 by
      rw [abs_le]; constructor <;> norm_num)
    have h2 := pm gv (show |(12102203 / 8388608 : ℝ)| ≤ 3 / 2 by rw [abs_le]; constructor <;> norm_num)
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [h1, h2, hkx]
  obtain ⟨rf, re⟩ := fmaM_err' .nearest xf df hnf (by
    rw [xv, dv, hnv]
    exact hz'.trans ((by norm_num : (197 / 100000 : ℝ) ≤ 1).trans
      (one_le_zpow₀ (by norm_num) (by norm_num))))
  rw [xv, dv, hnv, two_u] at re
  have hη := two_η
  have re' : |val (rF .nearest x s) - (X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)))| ≤
      198 / 100000 / 2 ^ 52 := by
    have n : (1 : ℝ) / 2 ^ 52 * (197 / 100000) + 1 / 2 ^ 1000 ≤ 198 / 100000 / 2 ^ 52 := by norm_num
    have := mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    exact re.trans (by linarith only [this, hη, n])
  refine ⟨k, ?_, hb, rf, ?_, ?_⟩
  · have h1 := abs_le.1 hz
    have h2 := abs_le.1 hkx
    have a1' : (k : ℝ) < 38500 := by linarith only [h1.2, h2.1]
    have a2' : (-38500 : ℝ) < k := by linarith only [h1.1, h2.2]
    have b1 : k < 38500 := by exact_mod_cast a1'
    have b2 : -38500 < k := by exact_mod_cast a2'
    rw [abs_le]; constructor <;> omega
  · have := abs_le_of_sub re'
    have n : (198 : ℝ) / 100000 / 2 ^ 52 + 197 / 100000 ≤ 198 / 100000 := by norm_num
    linarith only [this, hz', n]
  · have hL : |Real.log 2| ≤ 7 / 10 := by
      rw [abs_of_pos Mathri.Real.log2_pos]
      refine Mathri.Real.ln2_mem.2.trans ?_
      unfold Mathri.Real.ln2Hi; push_cast; norm_num
    have e : Real.log 2 * val (rF .nearest x s) - (X - k / (2 ^ 8 : ℕ) * Real.log 2) =
        Real.log 2 * (val (rF .nearest x s) -
          (X * (3248660424278399 / 2251799813685248) + -(k * (1 / 256)))) +
        X * (3248660424278399 / 2251799813685248 * Real.log 2 - 1) := by push_cast; ring
    rw [e]
    have h1 := pm hL re'
    have h2 := pm (le_refl |X|) c64_ln2
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2]

/-- **The kernel** for `|x| < 104`: within `(3.013 + 0.065·|x|)·2^-52·e^x` of `e^x`. -/
theorem kNF_err {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 104) :
    Fin64 (kNF x) ∧ |val (kNF x) - Real.exp (F32.val x)| ≤
      (3013 / 1000 + 65 / 1000 * |F32.val x|) / 2 ^ 52 * Real.exp (F32.val x) := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := red_near hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨yf, ye⟩ := tail8_spec .nearest T8_ok (by norm_num) C2_ok C2_poly (by norm_num) ln2_near
    (by norm_num) ln2_R hb (by omega) (by omega) hrf (hra.trans (by norm_num))
  refine ⟨yf, ?_⟩
  have h := exp_shift (Mathri.Real.two_rpow_pos _) (by linarith only [hhi]) (by norm_num)
    (by norm_num) hrd ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x - k / (2 ^ 8 : ℕ) * Real.log 2) = Real.exp (F32.val x) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  ring

end Mathri.Exp.Tab
