/-
`mathri_sinh_p5`, the binary64 `sinh` within 32 ulp: one table lookup for each exponential and a cubic
(`Mathri.Sinh.sinhP5Fn`), and `Mathri.Sinh.F64.Inst.sinh_p0` for the other inputs. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P5.Hyp

@[expose] public section

namespace Mathri.Sinh.F64.P5.GenSinh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedSinh where
  fn := sinhP5Fn QuickData.T512 Inst.sinh_p0.fn "sinh_p0_full" "mathri_sinh_p5"
  p := 5
  theorem_ := "Mathri.Sinh.F64.P5.GenSinh.certified"
  sound := sinhP5Fn_spec QuickData.tabOK Inst.sinh_p0.sound _ _

end Mathri.Sinh.F64.P5.GenSinh
