/-
`mathri_{sin,cos}pif_p0_row`: the faithful `sinpif` and `cospif` in round-to-nearest for scalar code on
targets with FMA: a cubic in each row of the table of `cr` (`Mathri.Pi.F32.RowLow`). The table-free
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

end Mathri.Pi.F32.P0.RowInst
