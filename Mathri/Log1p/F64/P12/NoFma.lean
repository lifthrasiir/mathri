/-
The FMA-free variant of `mathri_log1p_p12`: within 2^12 ulp, as the quartic's
(`Mathri.Log1p.F64.NoFma.Mid`) with a cubic. No axiom.
-/
module

public import Mathri.Log1p.F64.DDProg
public import Mathri.Log1p.F64.DDData
public import Mathri.Log1p.F64.P0.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P12.NoFma

open Mathri.Log1p Mathri.Log1p.F64

def p12 : CertifiedLog1p where
  fn := dnMidFn true false DDData.Q3 0x3e50000000000000#64 P0.Inst.log1p_p0NoFma.fn "log1p_p0_full_nf" "mathri_log1p_p12"
  p := 12
  theorem_ := "Mathri.Log1p.F64.P12.NoFma.p12"
  sound := midProgN_spec DDData.instQ3 P0.Inst.log1p_p0NoFma.sound (by decide +kernel) _ _

end Mathri.Log1p.F64.P12.NoFma
