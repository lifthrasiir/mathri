/-
The binary32 `log2p1` `p0` programs: the shell (`Mathri.Log2p1.lpShellIR`) with the last rounding
`Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other modes), the
small arm and the main arm around a `log2` kernel called as a C function (`lpFnP0`).

`lpFnP0_faithful`: with a kernel within `0.6·2^-26·|log2 y| + 16η` of `log2 y` in the mode `m`
(`Mathri.Log2.l2qKerM_spec`, `Mathri.Log2.l2nKerM_spec`), the program is faithful in `m`: the arm
is within `2^-25.9·|log2 (1 + x)|` of `log2 (1 + x)` (`Mathri.Log2p1.lpArm_err`).
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
public import Mathri.F32.RndB
import Mathri.Log2p1.F32.Shell
import Mathri.Log2p1.F32.Arm
import Mathri.Log2p1.F32.Main
import Mathri.F64.Err
import Mathri.F32.EFT
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The `p0` program around the kernel `ker`, called as the C function `kname`. -/
def lpFnP0 (kname : String) (ker : Exp [.u32, .f32] .f64) (name : String) : Fn1 :=
  ⟨name, lpShellIR (fun e => F32.rndBIR e) (lpSmallIR lpW) (lpMainIR kname ker lpW)⟩

/-- **The program in the mode `m` is the model.** -/
theorem lpFnP0_runM (m : Mode) (kname : String) {ker : Exp [.u32, .f32] .f64}
    {kerF : Binary32 → Binary64}
    (hk : ∀ (ux : BitVec 32) (x : Binary32),
      ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF x)
    (name : String) :
    (lpFnP0 kname ker name).runM m =
      lpShell (fun _ k => F32.rndBF m k) (fun _ x => lpSmallM m lpW x) (lpMainM m kerF lpW) :=
  funext fun x => lpShellIR_evalM m (fun e _ _ => F32.rndBIR_evalM m _ e _)
    (fun _ x => lpSmallIR_evalM m lpW _ x) (fun ux x => lpMainIR_evalM m kname hk lpW ux x) x

/-- `|log2 (1 + x)| ≤ 130` for a finite binary32 `x > -1`. -/
theorem abs_log2p1_le {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) :
    |log2p1R (F32.val x)| ≤ 130 := by
  have hV := one_add_ge hx hl
  have hb := F32.abs_val_lt x hx
  have hb' : 1 + F32.val x ≤ 2 ^ 130 := by
    have := (le_abs_self (F32.val x)).trans hb.le
    have h2 : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ 129 := by norm_num
    linarith
  rw [abs_le, log2p1R]
  constructor
  · have h1 : Real.logb 2 ((2 : ℝ) ^ (-24 : ℤ)) = -24 := by
      rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.logb 2 ((2 : ℝ) ^ (-24 : ℤ)) ≤ Real.logb 2 (1 + F32.val x) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num; linarith)
    linarith
  · have h1 : Real.logb 2 ((2 : ℝ) ^ (130 : ℕ)) = 130 := by rw [Real.logb_pow]; simp
    have h2 : Real.logb 2 (1 + F32.val x) ≤ Real.logb 2 ((2 : ℝ) ^ (130 : ℕ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hb'
    linarith

/-- **Faithful in the mode `m`**, around a kernel within `0.6·2^-26·|log2 y| + 16η` of `log2 y`. -/
theorem lpFnP0_faithful (m : Mode) {kerF : Binary32 → Binary64}
    (hK : ∀ y : Binary32, F32.Fin32 y → 0 < F32.val y → Fin64 (kerF y) ∧
      |val (kerF y) - Real.logb 2 (F32.val y)| ≤ 6 / 10 / 2 ^ 26 * |Real.logb 2 (F32.val y)| + 16 * η) :
    Log2p1Spec32 (lpShell (fun _ k => F32.rndBF m k) (fun _ x => lpSmallM m lpW x)
      (lpMainM m kerF lpW)) 0 := by
  refine ⟨fun x hx hl h0 => ?_, lpShell_ends _ _ _⟩
  rw [lpShell_dom _ _ _ hx hl h0, zpow_zero, one_mul]
  obtain ⟨fy, ey⟩ := lpArm_err m (eK := 6 / 10 / 2 ^ 26) (by norm_num) (by norm_num) hK hx hl h0
  set y := if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
    else lpMainM m kerF lpW (F32.wordOf x) x
  set G := log2p1R (F32.val x)
  have hE : max (4 / 2 ^ 52 : ℝ) (6 / 10 / 2 ^ 26 * (1 + 1 / 2 ^ 9) + 5 / 4 / 2 ^ 52) ≤ 1 / 2 ^ 25 :=
    max_le (by norm_num) (by norm_num)
  have hG0 := abs_nonneg G
  have ey' : |val y - G| ≤ 1 / 2 ^ 25 * |G| := ey.trans (mul_le_mul_of_nonneg_right hE hG0)
  have h130 := abs_log2p1_le hx hl
  have hy : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have := abs_le_of_sub ey'
    have : (130 : ℝ) + 1 / 2 ^ 25 * 130 ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    nlinarith only [this, h130, hG0, abs_le_of_sub ey']
  obtain ⟨f', hw⟩ := F32.rndBF_spec m fy hy
  have e25 : 1 / 2 ^ 25 * |G| = (2 : ℝ) ^ (-25 : ℤ) * |G| := by norm_num
  exact ⟨f', F32.faithful_of_le hw ((ey'.trans e25.le).trans (F32.half_ulp_rel G))⟩

/-- A program faithful in every mode is in round-to-nearest. -/
theorem log2p1Spec32_rn {f : Fn1} {p : ℤ} (h : Log2p1Spec32 (f.runM .nearest) p) : Log2p1Spec32 f.run p := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Log2p1
