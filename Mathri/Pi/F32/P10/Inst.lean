/-
`mathri_tanpif_p10`, within `2^10` ulps, in round-to-nearest for scalar code on targets with FMA: the
quotient of two linear forms from the table of `cr` (`Mathri.Pi.F32.RowLow`).
-/
module

public import Mathri.Pi.F32.RowLowFn
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F32.P10.Inst

open Mathri.Pi

def tanpif_p10 : CertifiedPi32 where
  which := .tan
  fn := lowTFn k1TIR P0.WideInst.tanpif_p0.fn "tanpif_p10_slow" "mathri_tanpif_p10"
  p := some 10
  theorem_ := "Mathri.Pi.F32.P10.Inst.tanpif_p10"
  sound := lowTFn_tan k1TIR_ok k1T_low (piSpec32_weaken (w := .tan) (a := .p 0) (b := .p 10) P0.WideInst.tanpif_p0.sound (by decide)) _ _

end Mathri.Pi.F32.P10.Inst
