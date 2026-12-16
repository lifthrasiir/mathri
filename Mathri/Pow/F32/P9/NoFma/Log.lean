/-
The `log2` kernel of the FMA-free binary32 powers within `2^9` ulp (`Mathri.Pow.F32.P9.NoFma`):
the binary64 kernel of `log2f` that the FMA-free faithful powers run (`Mathri.Log2.l2KerF` on
`Mathri.Log2.F32.Inst.W`, the C function `powf_log2`), rounded to binary32.

`l2KerF` is within `7·2^-53·|log2 x| + 8η` of `log2 x` (`Mathri.Log2.l2Ker_spec`), and the rounding
adds `2^-24·|L| + 2^-150`; with `|log2 x| ≥ 2^-25` for a positive binary32 `x ≠ 1`, the kernel is
relatively within `2^-24 + 2^-40` (`lgN9_rel`).
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Log2.F32.Inst
import Mathri.Log2.F32.Kernel
import Mathri.Log2.F32.Spec
import Mathri.Log2.F32.P1.Red
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Pow

open Mathri.IR FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The `log2` kernel: that of the FMA-free faithful powers, rounded to binary32. -/
def lgN9 (x : Binary32) : Binary32 := F64.rndF (Log2.l2KerF Log2.F32.Inst.W x)

/-- The kernel, on `x` on top of the context: the call of `powf_log2`, then `rnd`. -/
def lgN9IR {Γ : List Ty} : Exp (.f32 :: Γ) .f32 :=
  .rnd (.call (ps := [.f32, .u32]) "powf_log2" .hot (Log2.l2KerIR Log2.F32.Inst.W)
    (.tcons (v# 0) (.tcons (.bits (v# 0)) .tnil)))

theorem lgN9_ok : PzOK (fun {Δ} => lgN9IR (Γ := Δ)) lgN9 := by
  intro Δ a ρ
  have h := Mathri.Log2.l2KerIR_eval Log2.F32.Inst.W (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) a
  simp only [lgN9IR, Exp.evalP, Env.get, Env.pushT]
  exact congrArg F64.rndF h

/-- The real part of `lgN9_rel`. -/
private theorem lgN9_real {ℓ L R U H : ℝ} (hℓ : 1 / 2 ^ 25 ≤ |ℓ|)
    (hL : |L - ℓ| ≤ 7 * (1 / 2 ^ 53) * |ℓ| + 8 * H) (hH : H ≤ 1 / 2 ^ 1000)
    (hR : |R - L| ≤ U * |L| + 1 / 2 ^ 150) (hU : U = 1 / 2 ^ 24) :
    |R - ℓ| ≤ (1 / 2 ^ 24 + 1 / 2 ^ 40) * |ℓ| := by
  subst hU
  have hLa : |L| ≤ |ℓ| + (7 * (1 / 2 ^ 53) * |ℓ| + 8 * H) := by
    have := abs_sub_abs_le_abs_sub L ℓ; linarith only [this, hL]
  have h1 := abs_sub_le R L ℓ
  have h2 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 120 * |ℓ| := by
    have := mul_le_mul_of_nonneg_left hℓ (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 120)
    linarith only [this]
  have h3 : 8 * H ≤ 1 / 2 ^ 900 * |ℓ| := by
    have := mul_le_mul_of_nonneg_left hℓ (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 900)
    linarith only [this, hH]
  linarith only [h1, hR, hL, hLa, h2, h3, abs_nonneg ℓ]

/-- **The kernel** is relatively within `2^-24 + 2^-40` of `log2 x`. -/
theorem lgN9_rel : PzLog lgN9 (1 / 2 ^ 24 + 1 / 2 ^ 40) := by
  intro x h1 h2 hx1
  obtain ⟨hf, hv⟩ := Mathri.Log2.f32_self h1 h2
  have hx0 : 0 < F32.val x := by
    rw [hv, Mathri.Log2.wordAbs32]
    exact mul_pos (by positivity) (zpow_pos (by norm_num) _)
  obtain ⟨hLf, hLb⟩ := Mathri.Log2.l2Ker_spec Log2.F32.Inst.inst hf hx0
  have hℓe : Real.log (F32.val x) / Real.log 2 = Real.logb 2 (F32.val x) := rfl
  rw [hℓe]
  set ℓ := Real.logb 2 (F32.val x) with hℓd
  set L := F64.val (Log2.l2KerF Log2.F32.Inst.W x) with hLd
  have hl := abs_log_ne_one32 hf hx0 hx1
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL21 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have hℓ25 : 1 / 2 ^ 25 ≤ |ℓ| := by
    rw [hℓd, Real.logb, abs_div, abs_of_pos hL2, le_div_iff₀ hL2]
    have := mul_le_mul_of_nonneg_left hL21.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 25)
    linarith only [this, hl]
  have hℓ150 := Mathri.Log2.abs_logb2_le hf hx0
  have hLb' : |L - ℓ| ≤ 7 * (1 / 2 ^ 53) * |ℓ| + 8 * F64.η := by
    refine hLb.trans ?_
    have : (if |F32.val x - 1| < 1 / 32 then (7 : ℝ) else 7 / 4) ≤ 7 := by split_ifs <;> norm_num
    have hu : (F64.u : ℝ) = 1 / 2 ^ 53 := by norm_num
    rw [hu]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)) (abs_nonneg ℓ)
    linarith only [this]
  have hH : (F64.η : ℝ) ≤ 1 / 2 ^ 1000 := by norm_num
  generalize (F64.η : ℝ) = H at hLb' hH
  have hLa : |L| ≤ 2 ^ (127 : ℤ) := by
    have := abs_sub_abs_le_abs_sub L ℓ
    have h8 : 8 * H ≤ 1 := by linarith only [hH]
    have h7 : 7 * (1 / 2 ^ 53 : ℝ) * |ℓ| ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hℓ150 (by norm_num : (0 : ℝ) ≤ 7 * (1 / 2 ^ 53))
      linarith only [this]
    have h127 : (152 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hLb', h8, h7, hℓ150, h127]
  obtain ⟨hrf, hrv⟩ := F64.rnd_spec hLf hLa
  refine ⟨hrf, ?_⟩
  have hR := F32.round_err L
  rw [show (F32.η : ℝ) = 1 / 2 ^ 150 by norm_num, ← hrv] at hR
  exact lgN9_real hℓ25 hLb' hH hR (by norm_num)

end Mathri.Pow
