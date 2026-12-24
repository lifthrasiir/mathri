/-
`mathri_atan2pif_cr` (docs/atan2pif.md, "Rows"): one division and a table of 401 centres
(`Mathri.Atan2.Row.ir` with the tables of `arctan/π`), and the program with Ziv's test and the
accurate path (`Mathri.Atanpi.F32.CR.Atan2Gen.cr`) where that one's rounding test fails and outside its
range, called as a cold function. The fast path needs no axiom; the cold one has
`Mathri.TMD.atan2pif_tmd`. The directed rounding modes come from `mathri_atan2pif_in`
(`Mathri.Atanpi.F32.IN.Atan2Gen`).
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Row.Rows
public import Mathri.Atanpi.F32.CR.Atan2Gen

@[expose] public section

namespace Mathri.Atanpi.F32.CR.Atan2Row.Gen

open Mathri.IR Mathri.Atanpi Mathri.Atan2.Row FloatLib.Floats

/-- `mathri_atan2pif_cr`. -/
def fn : Fn2 := ⟨"mathri_atan2pif_cr", ir Data.K (Atan2Gen.cr.fn.cold "atan2pif_cr_slow")⟩

theorem fn_run : fn.run = model Data.K Atan2Gen.cr.fn.run :=
  ir_cold_run (by decide +kernel) (by decide +kernel) _ _ _

/-- **`mathri_atan2pif_cr` is correctly rounded** in round-to-nearest. -/
def cr : CertifiedAtan2pifCR where
  fn := fn
  theorem_ := "Mathri.Atanpi.F32.CR.Atan2Row.Gen.cr"
  sound := by
    have h := fun y x => model_cases tab Atan2Gen.cr.fn.run y x
    rw [fn_run]
    obtain ⟨s1, s2⟩ := Atan2Gen.cr.sound
    refine ⟨fun y x hy hx hy0 hx0 => ?_, ends_of_slow (fun y x => (h y x).imp id
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) s2⟩
    rcases h y x with h | ⟨-, -, -, -, h1, h2⟩
    · rw [h]; exact s1 y x hy hx hy0 hx0
    · rw [one_div_mul_eq_div] at h2; exact ⟨h1, h2⟩

end Mathri.Atanpi.F32.CR.Atan2Row.Gen
