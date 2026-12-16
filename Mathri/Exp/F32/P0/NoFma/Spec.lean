/-
The FMA-free binary32 `exp` of `Mathri.Exp.F32.P0.NoFma.Fn` is faithful in every rounding mode,
with no axiom (`efnFn_faithful`): its kernel is within `2^-25·e^x` of `e^x` (`efnKerM_spec`, from
the reduction `efnRedM` and the core of the FMA-free `exp2`, `e2nCoreM_spec`), which is half an
ulp, and the last rounding `Mathri.F32.rndBF` is at least as close as `RN`.
-/
module

public import Mathri.Exp.F32.Spec
public import Mathri.Exp.F32.Kernel
public import Mathri.Exp.F32.P0.NoFma.Red
public import Mathri.Exp2.F32.P0.NoFma.Core
import Mathri.Exp2.F32.P0.NoFma.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Decode
import Mathri.F32.RndB
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- **The kernel in any mode**: within `2^-25·e^x` of `e^x` for `-150 < x/log 2 < 129`. -/
theorem efnKerM_spec (m : Mode) {E : EfnWords} {n : ℕ} {il c1 c2 : ℚ}
    (hR : EfRedInst E.E n il) (hI : E2nInst E.W c1 c2)
    {x : Binary32} (hx : F32.Fin32 x)
    (hlo : -150 < F32.val x / Real.log 2) (hhi : F32.val x / Real.log 2 < 129) :
    Fin64 (efnKerM m E x) ∧
      |val (efnKerM m E x) - Real.exp (F32.val x)| ≤ 1 / 2 ^ 25 * Real.exp (F32.val x) := by
  obtain ⟨k, hk1, hk2, hrf, hra, hrd, hbits⟩ := efnRedM m hR hx hlo hhi
  obtain ⟨hf, hc⟩ := e2nCoreM_spec m hI (toNatBits_lt64 _) (by omega) (by omega) hbits hrf hra
  refine ⟨hf, ?_⟩
  rw [Mathri.Real.exp_eq_two_rpow]
  refine e2nKer_close ?_ hc
  convert hrd using 2; ring

/-- The ends and the non-finite inputs, for any last step. -/
private theorem efW_ends (fin : Binary32 → Binary32) : ExpSpecEnds32 (e2FGW wHiE32 wLoE32 fin) := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHiE32 wLoE32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (ef_hi' hx h), fun x hx h => ?_, hn, hi, hni⟩
  have h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := ef_lo' hc
    rw [lt_div_iff₀ Mathri.Real.log2_pos] at this
    linarith
  exact e2FGW_lo fin hHf hLf hx (h2.trans wLo_lt_wHi) h2

/-- **Faithful in every rounding mode**, with no axiom. -/
theorem efnFn_faithful {E : EfnWords} {n : ℕ} {il c1 c2 : ℚ} (hR : EfRedInst E.E n il)
    (hI : E2nInst E.W c1 c2) (name : String) (m : Mode) :
    ExpSpec32 ((efnFn E name).runM m) 0 := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  rw [show (efnFn E name).runM m = _ from funext (efnFn_runM m E name)]
  refine ⟨?_, efW_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 := ef_hi_of hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have h0 := Real.exp_pos (F32.val x)
    have := F32.faithful (z := Real.exp (F32.val x)) (s := Real.exp (F32.val x))
      (by rw [sub_self, abs_zero]; linarith [le_trans (by positivity) (F32.ulp_ge (Real.exp (F32.val x)))])
    rw [roundAt_exp_tiny (ef_lo hx h2)] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hX := ef_hi hx h1
    obtain ⟨hf, hb⟩ := efnKerM_spec m hR hI hx (ef_lo' h2) (by linarith)
    have hr : |val (efnKerM m E x) - (2 : ℝ) ^ (F32.val x / Real.log 2)| ≤
        1 / 2 ^ 25 * (2 : ℝ) ^ (F32.val x / Real.log 2) := by
      rw [← Mathri.Real.exp_eq_two_rpow]; exact hb
    obtain ⟨f', hw⟩ := F32.rndBF_spec m hf (e2_range25 hX hr)
    refine ⟨f', F32.faithful_of_le hw (hb.trans ?_)⟩
    have h := F32.half_ulp_rel (Real.exp (F32.val x))
    rw [abs_of_pos (Real.exp_pos (F32.val x))] at h
    have e : (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 := by norm_num
    rw [e] at h
    exact h

end Mathri.Exp
