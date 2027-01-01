/-
`log10p1f_p17` with FMA (`Mathri.Log10p1.l10p1_32Fn`) in any rounding mode `m`: the fast path of `log1pf_p16` in the
mode `m` (`Mathri.Log1p.fast1pM_spec`) times `RN(1/ln 10)`, which errs by an ulp instead of half of one
(`scaleM`, for `N ≥ 4`). So the program needs no guard (`l10p1_32Fn_specM`).
-/
module

public import Mathri.Log10p1.F32.PnSpec
public import Mathri.Log1p.F32.AnyMode.Pn
import Mathri.Log10p1.Real
import Mathri.Log1p.F32.PnCore
import Mathri.F32.ModeErr
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Decode
import Mathri.F32.Directed

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Log1p
open Mathri.Log2 (LP32Words d32)

/-- The bound in ulps of `Z`. -/
private theorem scale_realM {r yc y Y Z c lam U Uy η' : ℝ} {N : ℕ} (hN : 4 ≤ N)
    (hZ : Z = Y * lam) (hl1 : 4342 / 10000 < lam) (hc0 : 0 ≤ c - lam) (hc1 : c - lam ≤ 1 / 2 ^ 26)
    (hcl : c ≤ 4343 / 10000) (hyc : yc = y * c)
    (hr : |r - yc| ≤ 2 / 2 ^ 24 * |yc| + η') (hη : η' ≤ U)
    (hy : |y - Y| ≤ 2 ^ N * Uy) (hUy : Uy ≤ 4 * U) (hU : 1 / 2 ^ 24 * |Z| ≤ U) :
    |r - Z| ≤ 2 ^ N * 2 * U := by
  have hc0' : 0 < c := by linarith only [hl1, hc0]
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have hYZ : |Y| * lam = |Z| := by
    rw [hZ, abs_mul, abs_of_pos (show (0 : ℝ) < lam by linarith only [hl1])]
  have hY : |Y| ≤ 2304 / 1000 * |Z| := by
    have := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg Y); linarith only [this, hYZ, abs_nonneg Z]
  have e1 : |y * c - Y * c| ≤ c * (2 ^ N * (4 * U)) := by
    rw [← sub_mul, abs_mul, abs_of_pos hc0', mul_comm]
    exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hUy (by positivity)))
      hc0'.le
  have e2 : |Y * c - Z| ≤ |Y| / 2 ^ 26 := by
    rw [hZ, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_left hc1 (abs_nonneg Y)
    linarith only [this]
  have e3 : c * (2 ^ N * (4 * U)) ≤ 4343 / 10000 * 4 * (2 ^ N * U) := by
    have := mul_le_mul_of_nonneg_right hcl (by positivity : (0 : ℝ) ≤ 2 ^ N * (4 * U))
    linarith only [this]
  have hyc' : |yc| ≤ |Z| + |Y| / 2 ^ 26 + 4343 / 10000 * 4 * (2 ^ N * U) := by
    rw [hyc]
    have := abs_sub_le (y * c) (Y * c) Z
    linarith only [this, e1, e2, e3, abs_sub_abs_le_abs_sub (y * c) Z]
  have h8 : (16 : ℝ) ≤ 2 ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
  have h8U : 16 * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right h8 hU0
  have t1 := abs_sub_le r yc Z
  have t2 := abs_sub_le (y * c) (Y * c) Z
  rw [← hyc] at t2 e1
  rw [show (2 : ℝ) ^ N * 2 * U = 2 * (2 ^ N * U) by ring]
  set P := (2 : ℝ) ^ N * U
  linarith only [t1, t2, hr, hη, e1, e2, e3, hyc', hY, hU, h8U, hU0, abs_nonneg Z, abs_nonneg Y]

/-- `Mathri.Log10p1.l10p1_32_scale` in the mode `m`, for `N ≥ 4`. -/
private theorem scaleM (m : IR.Mode) {y : Binary32} {v : ℝ} {N : ℕ} (hN : 4 ≤ N) (hv : v ≠ 0)
    (h1 : -1 < v) (fy : Fin32 y)
    (ey : |val y - Real.log (1 + v)| ≤ 2 ^ (N : ℤ) * ulp (Real.log (1 + v))) :
    Fin32 (ExecFloat.Binary.mul y (d32 wInvLn10) m) ∧
      |val (ExecFloat.Binary.mul y (d32 wInvLn10) m) - l10p1 v| ≤ 2 ^ ((N : ℤ) + 1) * ulp (l10p1 v) := by
  obtain ⟨fC, vC⟩ := F32.of_decodes wInvLn10_dec
  obtain ⟨hc0, hc1, hl1⟩ := wInvLn10_err
  set c : ℝ := ((14572505 / 33554432 : ℚ) : ℝ) with hcd
  have hcp : (0 : ℝ) < c := by rw [hcd]; norm_num
  have hcl : c ≤ 4343 / 10000 := by rw [hcd]; norm_num
  set Y := Real.log (1 + v)
  set lam := 1 / Real.log 10
  have hZ : l10p1 v = Y * lam := l10p1_eq v
  have hY0 : Y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith only [h1]) fun h => hv (by linarith only [h])
  have hycb : |val y * val (d32 wInvLn10)| ≤ 2 ^ (127 : ℤ) := by
    rw [vC, abs_mul, abs_of_pos hcp]
    have hm := abs_val_le_max fy
    rw [F32.maxR, F32.posMax_eq] at hm
    have := mul_le_mul hm hcl hcp.le (by positivity)
    exact this.trans (by norm_num)
  obtain ⟨fr, er, -⟩ := mulM_big m fy fC hycb
  rw [vC] at er
  refine ⟨fr, ?_⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  rw [zpow_natCast] at ey
  have hU := ulp_le_four hl1 hZ hY0
  have hUg := ulp_ge (l10p1 v)
  have hUg' : 1 / 2 ^ 24 * |l10p1 v| ≤ F32.ulp (l10p1 v) := by
    have : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [← this]; exact hUg
  have hη : 2 * ((1 : ℝ) / 2 ^ 150) ≤ F32.ulp (l10p1 v) := by
    obtain ⟨c, hc, hu, -⟩ := ulp_spec (l10p1 v)
    rw [hu, show 2 * ((1 : ℝ) / 2 ^ 150) = 2 ^ (-149 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) hc
  exact scale_realM hN hZ hl1 hc0 hc1 hcl rfl er hη ey hU hUg'

/-- The program in the mode `m` is the model. -/
theorem l10p1_32Fn_runM (m : IR.Mode) (P : LP32Words) (g : Fn1) (name : String) :
    (l10p1_32Fn P g.body name).runM m =
      l1p32F true (fun x => ExecFloat.Binary.mul (fast1pM m P x) (d32 wInvLn10) m) (g.runM m) := by
  funext x
  have h1 := l1p32FastIR_evalM m P x .nil
  unfold l10p1_32Fn Fn1.runM l1p32F
  simp only [Exp.evalM, l1p32TIR_evalM, decide_eq_true_eq, h1]

/-- **`log10p1f_pN` with FMA in the mode `m`**, around an `f0` faithful in it. -/
theorem l10p1_32Fn_specM (m : IR.Mode) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ} (hN : 4 ≤ N)
    (hI : L1P32Inst false P ch cs φ N) (hb : 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 17 ≤ 2 ^ N / 2 ^ 24)
    {f0 : Fn1} (hs : Log10p1Spec32 (f0.runM m) 0) (name : String) :
    Log10p1Spec32 ((l10p1_32Fn P f0.body name).runM m) ((N : ℤ) + 1) := by
  rw [l10p1_32Fn_runM]
  generalize hF : (fun x => ExecFloat.Binary.mul (fast1pM m P x) (d32 wInvLn10) m) = F
  have hslow : ∀ x, ¬ l1p32T true x = 1#32 → l1p32F true F (f0.runM m) x = f0.runM m x := fun x h => by
    unfold l1p32F; rw [ite_eq_right h]
  obtain ⟨hs1, hm1, hlt, hinf, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, fun x h hi => ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p32T true x = 1#32
    · obtain ⟨-, hd, -⟩ := l1p32T_dom ht
      unfold l1p32F; rw [ite_eq_left ht, ← hF]
      obtain ⟨fy, ey⟩ := fast1pM_spec m hI hb hx hd.2 h1
      rw [Log2.baseL_false, div_one] at ey
      exact scaleM m hN hd.pos h1 fy ey
    · rw [hslow x ht]
      exact F32.close_mono (hs1 x hx h1) (by omega)
  · rw [hslow _ (l1p32T_special _ (by decide))]; exact hm1
  · rw [hslow x (fun ht => by
      obtain ⟨hf, -, g⟩ := l1p32T_dom ht
      exact h ⟨hf, g.le⟩)]
    exact hlt x h hi
  · rw [hslow _ (l1p32T_special _ (by decide))]; exact hinf
  · rw [hslow x (fun ht => by
      obtain ⟨-, hd, -⟩ := l1p32T_dom ht
      exact hd.pos h0)]
    exact hz x hx h0

end Mathri.Log10p1
