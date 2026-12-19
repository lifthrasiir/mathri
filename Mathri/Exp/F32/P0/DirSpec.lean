/-
A program correctly rounded in a mode `m` (`ExpSpec32RM m`, as `mathri_expf_cr` is in every mode)
keeps the promise of `mathri_expf_p0` in `m` inside the shell of the family's ends
(`Mathri.Exp2.e2FGW` with the thresholds of `expf`): `efDir_spec`. Below the upper threshold
`e^x` is at most `MAX`, so its rounding in any direction is finite and within one ulp
(`Mathri.Exp2.isRound_err_ulp`); below the lower one `+0` is within one ulp of `e^x`.
`efFnGC_spec`: the same with `|x| < 88` as the hot path (`Mathri.Exp2.e2FnGC`).
-/
module

public import Mathri.Exp.F32.CR.Spec
public import Mathri.Exp.F32.Fn
public import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Exp.F32.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- The ends and the non-finite inputs, for any last step. -/
private theorem efD_ends (fin : Binary32 → Binary32) : ExpSpecEnds32 (e2FGW wHiE32 wLoE32 fin) := by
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

/-- **A correctly rounded program inside the family's ends is faithful** in its mode. -/
theorem efDir_spec {m : Mode} {f : Binary32 → Binary32} (h : ExpSpec32RM m f) :
    ExpSpec32 (e2FGW wHiE32 wLoE32 f) 0 := by
  obtain ⟨hHf, -⟩ := wHiE_spec
  obtain ⟨hLf, -⟩ := wLoE_spec
  refine ⟨?_, efD_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 := ef_hi_of hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoE32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := Real.exp (F32.val x)) (s := Real.exp (F32.val x))
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge (Real.exp (F32.val x)))])
    rw [roundAt_exp_tiny (ef_lo hx h2)] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    have hM : Real.exp (F32.val x) ≤ F32.maxR := by
      rw [Mathri.Real.exp_eq_two_rpow]; exact two_rpow_le_maxR (ef_hi hx h1)
    exact isRound_err_ulp (h.1 x hx) (Real.exp_pos _).le hM

/-- **The program in the shell**, `e2FnGC` with `|x| < 88` as the test of the hot path, keeps
`p0`'s promise in every mode. -/
theorem efFnGC_spec {f : Fn1} (h : ∀ m : Mode, ExpSpec32RM m (f.runM m)) (fname name : String)
    (m : Mode) : ExpSpec32 ((e2FnGC 0x42b00000 wHiE32 wLoE32 f fname name).runM m) 0 := by
  rw [e2FnGC_eq m (by norm_num) (by norm_num) wHiE_spec.1 wLoE_spec.1 ?_]
  · exact efDir_spec (h m)
  · intro x _ ha
    have h88 : F32.wordAbs32 0x42b00000 = 88 := by norm_num [F32.wordAbs32]
    obtain ⟨a1, a2⟩ := abs_lt.1 (ha.trans_eq h88)
    rw [wHiE_spec.2, wLoE_spec.2]
    constructor <;> norm_num <;> linarith only [a1, a2]

end Mathri.Exp
