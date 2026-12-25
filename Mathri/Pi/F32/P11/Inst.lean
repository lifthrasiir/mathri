/-
`mathri_sinpif_p11` and `mathri_cospif_p11`, within `2^11` ulps, in round-to-nearest for scalar code on
targets with FMA: a quadratic in each row of the table of `cr` (`Mathri.Pi.F32.RowLow`).
-/
module

public import Mathri.Pi.F32.RowLowFn
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F32.P11.Inst

open Mathri.Pi

def sinpif_p11 : CertifiedPi32 where
  which := .sin
  fn := lowFn .sin k2IR P0.WideInst.sinpif_p0.fn "sinpif_p11_slow" "mathri_sinpif_p11"
  p := some 11
  theorem_ := "Mathri.Pi.F32.P11.Inst.sinpif_p11"
  sound := lowFn_sin k2IR_ok k2_low (piSpec32_weaken (w := .sin) (a := .p 0) (b := .p 11) P0.WideInst.sinpif_p0.sound (by decide)) _ _

def cospif_p11 : CertifiedPi32 where
  which := .cos
  fn := lowFn .cos k2IR P0.WideInst.cospif_p0.fn "cospif_p11_slow" "mathri_cospif_p11"
  p := some 11
  theorem_ := "Mathri.Pi.F32.P11.Inst.cospif_p11"
  sound := lowFn_cos k2IR_ok k2_low (by decide +kernel) (piSpec32_weaken (w := .cos) (a := .p 0) (b := .p 11) P0.WideInst.cospif_p0.sound (by decide)) _ _

end Mathri.Pi.F32.P11.Inst
