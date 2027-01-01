/-
`mathri_atan2f_cr` (docs/atan2f.md, "Rows"): one division and a table of 401 centres
(`Mathri.Atan2.Row.gateFn`; without FMA `Mathri.Atan2.Row.ir`), and the program with Ziv's test and the accurate path
(`Mathri.Atan2.F32.Inst.atan2f_cr`) where that one's rounding test fails and outside its range, called
as a cold function. The fast path needs no axiom; the cold one has `Mathri.TMD.atan2f_tmd`. The
directed rounding modes come from `mathri_atan2f_in` (`Mathri.Atan2.F32.IN.Gen`).
-/
module

public import Mathri.Atan2.F32.CR.Row.Rows
public import Mathri.Atan2.F32.Inst
public import Mathri.Atan2.Row.Gate32

@[expose] public section

namespace Mathri.Atan2.F32.CR.Row.Gen

open Mathri.IR Mathri.Atan2 Mathri.Atan2.Row FloatLib.Floats

/-- `mathri_atan2f_cr` without FMA; with it (`fm`) a work version. -/
def fn (fm : Bool) : Fn2 := ⟨"mathri_atan2f_cr", ir Data.K (Inst.atan2f_cr.fn.cold "atan2f_cr_slow") fm⟩

theorem fn_run (fm : Bool) : (fn fm).run = fun y x => model Data.K Inst.atan2f_cr.fn.run y x fm :=
  ir_cold_run (by decide +kernel) (by decide +kernel) _ _ _ fm

/-- **`mathri_atan2f_cr` is correctly rounded** in round-to-nearest. -/
def cert (fm : Bool) (theorem_ : String) : CertifiedAtan2fCR where
  fn := fn fm
  theorem_ := theorem_
  sound := by
    have h := fun y x => model_cases tab (by decide +kernel) Inst.atan2f_cr.fn.run y x fm
    rw [fn_run]
    obtain ⟨s1, s2⟩ := Inst.atan2f_cr.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · dsimp only; rw [h]; exact s1 y x hy hx hy0 hx0
    · rw [one_mul] at h2; exact ⟨h1, h2⟩

/-- `mathri_atan2f_cr` with FMA. -/
def cr : CertifiedAtan2fCR where
  fn := gateFn Data.K Inst.atan2f_cr.fn "atan2f_cr_slow" "mathri_atan2f_cr"
  theorem_ := "Mathri.Atan2.F32.CR.Row.Gen.cr"
  sound := by
    have h := fun y x => gateFn_cases tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Inst.atan2f_cr.fn "atan2f_cr_slow" "mathri_atan2f_cr" y x
    obtain ⟨s1, s2⟩ := Inst.atan2f_cr.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact s1 y x hy hx hy0 hx0
    · rw [one_mul] at h2; exact ⟨h1, h2⟩

/-- `mathri_atan2f_cr` with FMA in SPMD code, where the second test of `cr` would run for a whole vector whenever
one lane needs it: that test alone (`Mathri.Atan2.Row.zivFn`). -/
def crV : CertifiedAtan2fCR where
  fn := zivFn Data.K false Inst.atan2f_cr.fn "atan2f_cr_slow" "mathri_atan2f_cr"
  theorem_ := "Mathri.Atan2.F32.CR.Row.Gen.crV"
  sound := by
    have h := fun y x => zivFn_cases .nearest tab (by decide +kernel) (by decide +kernel) (by decide +kernel)
      Inst.atan2f_cr.fn "atan2f_cr_slow" "mathri_atan2f_cr" y x
    simp only [Fn2.runM_nearest] at h
    obtain ⟨s1, s2⟩ := Inst.atan2f_cr.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact s1 y x hy hx hy0 hx0
    · have := isRound_rn h1 h2
      rwa [one_mul] at this

/-- `mathri_atan2f_cr` without FMA. -/
def crNoFma : CertifiedAtan2fCR := cert false "Mathri.Atan2.F32.CR.Row.Gen.crNoFma"

end Mathri.Atan2.F32.CR.Row.Gen
