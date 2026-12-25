/-
`mathri_{sin,cos,tan}pif_p0_row`: the faithful binary32 functions in round-to-nearest for scalar code on
targets with FMA, on the tables of `cr` (`Mathri.Pi.F32.RowLow`): a cubic in each row for `sinpif` and
`cospif`, a quotient of two linear forms for `tanpif`. The table-free
program (`Mathri.Pi.F32.P0.WideInst`) runs in the slow path.
-/
module

public import Mathri.Pi.F32.RowLowFn
public import Mathri.Pi.F32.P0.WideInst

@[expose] public section

namespace Mathri.Pi.F32.P0.RowInst

open Mathri.Pi

def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := lowFn .sin k3IR P0.WideInst.sinpif_p0.fn "sinpif_p0_slow" "mathri_sinpif_p0_row"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.sinpif_p0"
  sound := lowFn_sin k3IR_ok k3_low P0.WideInst.sinpif_p0.sound _ _

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := lowFn .cos k3IR P0.WideInst.cospif_p0.fn "cospif_p0_slow" "mathri_cospif_p0_row"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.cospif_p0"
  sound := lowFn_cos k3IR_ok k3_low (by decide +kernel) P0.WideInst.cospif_p0.sound _ _

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := lowTFn k0TIR P0.WideInst.tanpif_p0.fn "tanpif_p0_slow" "mathri_tanpif_p0_row"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.RowInst.tanpif_p0"
  sound := lowTFn_tan k0TIR_ok k0T_low P0.WideInst.tanpif_p0.sound _ _

end Mathri.Pi.F32.P0.RowInst
