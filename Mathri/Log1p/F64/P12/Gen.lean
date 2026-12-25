/-
`mathri_log1p_p12`: within 2^12 ulp, the kernel of `mathri_log1p_cr`'s fast path without compensation and with a
cubic (`Mathri.Log1p.F64.DDMid`) for `2^-26 ≤ |x| < 2^1019`, with `Mathri.Log1p.F64.P0.Inst.log1p_p0` elsewhere.
It needs FMA. No axiom.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P12.Gen

open Mathri.Log1p Mathri.Log1p

def p12 : CertifiedLog1p where
  fn := ddMidFn true false DDData.Q3 0x3e50000000000000#64 P0.Inst.log1p_p0.fn "log1p_p0_full" "mathri_log1p_p12"
  p := 12
  theorem_ := "Mathri.Log1p.F64.P12.Gen.p12"
  sound := midProg_spec DDData.instQ3 P0.Inst.log1p_p0.sound (by decide +kernel) _ _

end Mathri.Log1p.F64.P12.Gen
