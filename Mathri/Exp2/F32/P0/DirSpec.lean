/-
A program correctly rounded in a mode `m` (`Exp2Spec32RM m`, as `mathri_exp2f_cr` is in every
mode) keeps the promise of `mathri_exp2f_p0` in `m` inside the shell of the family's ends
(`Mathri.Exp2.e2FGW`): `e2Dir_spec`. Below `128` `2^x` is at most `MAX`, so its rounding in any
direction is finite and within one ulp (`Mathri.Exp2.isRound_err_ulp`); from `-150` down `+0` is
within one ulp of `2^x`. `e2FnGCD_spec`: the same with `|x| < 128` as the hot path
(`Mathri.Exp2.e2FnGC`).
-/
module

public import Mathri.Exp2.F32.CR.Spec
public import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Cmp
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- The ends and the non-finite inputs of `exp2`, for any last step. -/
private theorem e2D_ends (fin : Binary32 → Binary32) : Exp2SpecEnds32 (e2FGW wHi32 wLo32 fin) := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  obtain ⟨hn, hi, hni⟩ := e2FGW_special wHi32 wLo32 fin
  refine ⟨fun x hx h => e2FGW_hi fin hHf hx (by rw [hHv]; exact h),
    fun x hx h => e2FGW_lo fin hHf hLf hx (by rw [hHv]; linarith) (by rw [hLv]; linarith), hn, hi,
    hni⟩

/-- **A correctly rounded program inside the family's ends is faithful** in its mode. -/
theorem e2Dir_spec {m : Mode} {f : Binary32 → Binary32} (h : Exp2Spec32RM m f) :
    Exp2Spec32 (e2FGW wHi32 wLo32 f) 0 := by
  obtain ⟨hHf, hHv⟩ := wHi_spec
  obtain ⟨hLf, hLv⟩ := wLo_spec
  refine ⟨?_, e2D_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHi32 : Binary32) := by
    rw [hHv]; exact hhi
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLo32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    have hl : F32.val x ≤ -150 := f32_le_m150 hx (by rw [hLv] at h2; exact h2)
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (2 : ℝ) ^ F32.val x) (s := (2 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((2 : ℝ) ^ F32.val x))])
    rw [roundAt_two_rpow_tiny hl] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    exact isRound_err_ulp (h.1 x hx) (Mathri.Real.two_rpow_pos _).le
      (two_rpow_le_maxR (f32_lt_128 hx hhi))

/-- **The program in the shell**, `e2FnGC` with `|x| < 128` as the test of the hot path, keeps
`p0`'s promise in every mode. -/
theorem e2FnGCD_spec {f : Fn1} (h : ∀ m : Mode, Exp2Spec32RM m (f.runM m)) (fname name : String)
    (m : Mode) : Exp2Spec32 ((e2FnGC 0x43000000 wHi32 wLo32 f fname name).runM m) 0 := by
  rw [e2FnGC_eq m (by norm_num) (by norm_num) wHi_spec.1 wLo_spec.1 ?_]
  · exact e2Dir_spec (h m)
  · intro x _ ha
    have h128 : F32.wordAbs32 0x43000000 = 128 := by norm_num [F32.wordAbs32]
    obtain ⟨a1, a2⟩ := abs_lt.1 (ha.trans_eq h128)
    rw [wHi_spec.2, wLo_spec.2]
    constructor <;> norm_num <;> linarith only [a1, a2]

end Mathri.Exp2
