/-
A program correctly rounded in a mode `m` (`Exp10Spec32RM m`, as `mathri_exp10f_cr` is in every
mode) keeps the promise of `mathri_exp10f_p0` in `m` inside the shell of the family's ends
(`Mathri.Exp2.e2FGW` with the thresholds of `exp10`): `e10Dir_spec`. Between the thresholds
`10^x` is at most `MAX`, so its rounding in any direction is finite and within one ulp
(`Mathri.Exp2.isRound_err_ulp`); below the lower one `+0` is within one ulp of `10^x`; the ends
are the shell's (`e10W_ends`).
-/
module

public import Mathri.Exp10.F32.CR.Spec
public import Mathri.Exp10.F32.P0.Spec
public import Mathri.Exp2.F32.AnyMode.CREnds
public import Mathri.Exp10.F32.PnFn
import Mathri.Exp2.F32.AnyMode.Spec
import Mathri.F32.Decode
import Mathri.F32.Bits
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (zero32)

/-- `10^x` below `128·log10 2` is at most the largest binary32. -/
theorem exp10_le_maxR {x : Binary32} (hx : F32.Fin32 x)
    (h : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32)) :
    (10 : ℝ) ^ F32.val x ≤ F32.maxR := by
  have hX := e10_hi hx h
  have hv := e10_range45 hX (y := (10 : ℝ) ^ F32.val x)
    (by rw [exp10_eq_two_rpow, sub_self, abs_zero]; positivity)
  rw [abs_of_pos (exp10_pos _)] at hv
  rw [F32.maxR]; exact hv

/-- **A correctly rounded program inside the family's ends is faithful** in its mode. -/
theorem e10Dir_spec {m : Mode} {f : Binary32 → Binary32} (h : Exp10Spec32RM m f) :
    Exp10Spec32 (e2FGW wHiT32 wLoT32 f) 0 := by
  obtain ⟨hHf, -⟩ := wHiT_spec
  obtain ⟨hLf, -⟩ := wLoT_spec
  refine ⟨?_, e10W_ends _⟩
  intro x hx hhi
  rw [zpow_zero, one_mul]
  have hhi' := mul_log10_lt_iff.1 hhi
  have h1 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) := by
    by_contra hc
    push Not at hc
    have := e10_hi_ge hc
    linarith
  by_cases h2 : F32.val x < F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32)
  · rw [e2FGW_lo _ hHf hLf hx h1 h2]
    obtain ⟨hzf, hzv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine ⟨hzf, ?_⟩
    have := F32.faithful (z := (10 : ℝ) ^ F32.val x) (s := (10 : ℝ) ^ F32.val x)
      (by rw [sub_self, abs_zero]
          linarith [le_trans (by positivity) (F32.ulp_ge ((10 : ℝ) ^ F32.val x))])
    rw [roundAt_exp10_tiny (e10_lo hx h2).le] at this
    rw [zero32, hzv]; push_cast; exact this
  · push Not at h2
    rw [e2FGW_main _ hHf hLf hx h1 h2]
    exact isRound_err_ulp (h.1 x hx) (exp10_pos _).le (exp10_le_maxR hx h1)

/-- **The program in the shell**, `e2FnGC` with `|x| < 37.5` as the test of the hot path, keeps
`p0`'s promise in every mode. -/
theorem e10FnGC_spec {f : Fn1} (h : ∀ m : Mode, Exp10Spec32RM m (f.runM m)) (fname name : String)
    (m : Mode) : Exp10Spec32 ((e2FnGC 0x42160000 wHiT32 wLoT32 f fname name).runM m) 0 := by
  rw [show (e2FnGC 0x42160000 wHiT32 wLoT32 f fname name).runM m = _ from
    funext (e2FnGC_runM m _ _ _ f fname name)]
  have hG := e10Dir_spec (h m)
  have hH := wHiT_spec.2
  have hL := wLoT_spec.2
  -- the hot path is far from the ends
  have hc : ∀ x : Binary32, e10pCond x → F32.Fin32 x ∧
      F32.val x < F32.val (ExecFloat.Binary.ofNatBits wHiT32 : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits wLoT32 : Binary32) < F32.val x := by
    intro x hx
    obtain ⟨hf, ha⟩ := Mathri.Exp10.e10p_cond hx
    obtain ⟨a1, a2⟩ := abs_lt.1 ha
    refine ⟨hf, ?_, ?_⟩
    · rw [hH]; linarith only [a2]
    · rw [hL]; linarith only [a1]
  have hne : ∀ x : Binary32, ¬ e10pCond x →
      (if e10pCond x then f.runM m x else e2FGW wHiT32 wLoT32 (f.runM m) x) =
        e2FGW wHiT32 wLoT32 (f.runM m) x := fun x hx => ite_eq_right_iff.2 (fun h => absurd h hx)
  have hw : ∀ w : ℕ, w < 2 ^ 32 → 0x42160000 ≤ w % 2 ^ 31 →
      ¬ e10pCond (ExecFloat.Binary.ofNatBits w : Binary32) := by
    intro w hw1 hw2 hcx
    unfold e10pCond at hcx
    rw [F32.toNatBits_ofNatBits32 w hw1, F32.word_abs_toNat _ hw1] at hcx
    exact absurd hcx (by simp only [BitVec.toNat_ofNat]; omega)
  obtain ⟨hmain, hhi, hlo, hnan, hinf, hninf⟩ := hG
  show Exp10Spec32 (fun x => if e10pCond x then f.runM m x else e2FGW wHiT32 wLoT32 (f.runM m) x) 0
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx hle => ?_, fun x hx => ?_, ?_, ?_⟩
  all_goals beta_reduce
  · by_cases hcx : e10pCond x
    · rw [ite_eq_left_iff.2 (fun h => absurd hcx h), zpow_zero, one_mul]
      obtain ⟨-, h1, -⟩ := hc x hcx
      exact isRound_err_ulp ((h m).1 x hx) (exp10_pos _).le (exp10_le_maxR hx h1)
    · simp only [hne x hcx]; exact hmain x hx hlt
  · have hcx : ¬ e10pCond x := fun hcx => by
      have := e10_hi' hx (le_mul_log10_iff.1 hge)
      linarith only [this, (hc x hcx).2.1]
    simp only [hne x hcx]; exact hhi x hx hge
  · have hcx : ¬ e10pCond x := fun hcx => by
      have := e10_lo' (hc x hcx).2.2.le
      have := mul_log10_le_iff.1 hle
      linarith
    simp only [hne x hcx]; exact hlo x hx hle
  · have hcx : ¬ e10pCond x := fun hcx => by
      have hf := (hc x hcx).1
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    simp only [hne x hcx]; exact hnan x hx
  · unfold F32.inf32; rw [hne _ (hw _ (by norm_num) (by norm_num))]; exact hinf
  · unfold F32.ninf32; rw [hne _ (hw _ (by norm_num) (by norm_num))]; exact hninf

end Mathri.Exp10
