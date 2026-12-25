/-
`mathri_atan2f_in` with FMA (docs/atan2f.md, "Interval version"): the rows of `mathri_atan2f_cr` and
the neighbour test (`Mathri.Atan2.Row.rowInFn32`), and the program of `Mathri.Atan2.F32.IN.Gen` where
the test fails and outside the rows, called as a cold function, which alone needs the axiom
`Mathri.TMD.atan2f_in_tmd`.
-/
module

public import Mathri.Atan2.F32.IN.Gen
public import Mathri.Atan2.F32.IN.RowPoly
public import Mathri.Atan2.Row.In32
import Mathri.Atan2.EndsIn

@[expose] public section

namespace Mathri.Atan2.F32.IN.Row

open Mathri.Atan2 Mathri.Atan2.Row

/-- `mathri_atan2f_in`. -/
def certified : CertifiedAtan2fIn where
  fn := rowInFn32 CR.Row.Data.K false RowPoly.pe Gen.certified.fn "atan2f_in_slow" "mathri_atan2f_in"
  theorem_ := "Mathri.Atan2.F32.IN.Row.certified"
  sound := by
    refine spec32In_of (fun y x => ?_) Gen.certified.sound
    have h := rowInFn32_cases CR.Row.tab (by decide +kernel) (by decide +kernel) (by decide +kernel) RowPoly.pe_ok
      RowPoly.poly (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      Gen.certified.fn "atan2f_in_slow" "mathri_atan2f_in" y x
    rwa [one_mul] at h

end Mathri.Atan2.F32.IN.Row
