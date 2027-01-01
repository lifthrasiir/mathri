/-
`mathri_{sin,cos,tan}pif_p0_row`: the faithful binary32 functions in round-to-nearest for scalar code on
targets with FMA, on the tables of `cr` (`Mathri.Pi.F32.RowLow`, in the shell of `Mathri.Pi.F32.AnyRow.Fn`): a cubic
in each row for `sinpif` and `cospif`, a quotient of two linear forms for `tanpif`. The table-free
program (`Mathri.Pi.F32.P0.WideInst`) runs in the slow path.
-/
module

public import Mathri.Pi.F32.AnyRow.LowKer
public import Mathri.Pi.F32.P0.WideInst
import Mathri.Pi.F32.AnyRow.P0Spec

@[expose] public section

namespace Mathri.Pi.F32.P0.RowInst

open Mathri.Pi Mathri.Pi.AnyRow

def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := ⟨"mathri_sinpif_p0_row", arIR .sin (.rn 0x48400000 3) kSin3 false none (hiOf .sin) P0.WideInst.sinpif_p0.fn "sinpif_p0_slow"⟩
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.sinpif_p0"
  sound := by
    rw [lowRow_run]
    exact sinG (Q := fun y v => Acc32 (some 0) y v) rn_sRed_sin P0.WideInst.sinpif_p0.sound (sin_main_low (f := k3) rfl k3_low rn_sRed_sin)
      (sin_tiny_rn (by norm_num))

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := ⟨"mathri_cospif_p0_row", arIR .cos (.rn 0x48400020 3) kSin3 false none (hiOf .cos) P0.WideInst.cospif_p0.fn "cospif_p0_slow"⟩
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.cospif_p0"
  sound := by
    rw [lowRow_run]
    exact cosG (Q := fun y v => Acc32 (some 0) y v) rn_sRed_cos P0.WideInst.cospif_p0.sound (acc_one _ rfl) (cos_main_low (f := k3) rfl k3_low rn_sRed_cos)
      (cos_tiny_rn (by norm_num))

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := ⟨"mathri_tanpif_p0_row", arIR .tan (.rn 0x47c00000 2) kTanQ false none (hiOf .tan) P0.WideInst.tanpif_p0.fn "tanpif_p0_slow"⟩
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.tanpif_p0"
  sound := by
    rw [lowRow_run]
    exact tanG (Q := fun y v => Acc32 (some 0) y v) rn_tRed P0.WideInst.tanpif_p0.sound (tan_main_low (f := k0T) rfl k0T_low rn_tRed)
      (tan_tiny_rn (by norm_num))

end Mathri.Pi.F32.P0.RowInst
