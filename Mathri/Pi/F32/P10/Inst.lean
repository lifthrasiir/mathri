/-
`mathri_tanpif_p10`, within `2^10` ulps, in round-to-nearest for scalar code on targets with FMA: the
quotient of two linear forms from the table of `cr` (`Mathri.Pi.F32.RowLow`).
-/
module

public import Mathri.Pi.F32.AnyRow.LowKer
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.Promise
import Mathri.Pi.F32.AnyRow.P0Spec

@[expose] public section

namespace Mathri.Pi.F32.P10.Inst

open Mathri.Pi Mathri.Pi.AnyRow

def tanpif_p10 : CertifiedPi32 where
  which := .tan
  fn := ⟨"mathri_tanpif_p10", arIR .tan (.rn 0x47c00000 2) kTan1 false none (hiOf .tan) P0.WideInst.tanpif_p0.fn "tanpif_p10_slow"⟩
  p := some 10
  theorem_ := "Mathri.Pi.F32.P10.Inst.tanpif_p10"
  sound := by
    rw [lowRow_run]
    exact tanG (Q := fun y v => Acc32 (some 10) y v) rn_tRed (piSpec32_weaken (w := .tan) (a := .p 0) (b := .p 10) P0.WideInst.tanpif_p0.sound (by decide)) (tan_main_low (f := k1T) rfl k1T_low rn_tRed)
      (tan_tiny_rn (by norm_num))

end Mathri.Pi.F32.P10.Inst
