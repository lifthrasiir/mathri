/-
`mathri_tan_p0_spmd`: the binary64 `tan` of the SPMD versions of `mathri_tan_p0`, faithful (within one ulp), on every input, with no axiom:
the short path of `mathri_tan_p0`, and for any other input the program of the directed modes, whose Payne–Hanek
reduction is in binary64 (`Mathri.Tan.tanFullFn`).
-/
module

public import Mathri.Tan.F64.AnyMode.Full
public import Mathri.Tan.F64.P0.Gen
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot

@[expose] public section

namespace Mathri.Tan.F64.P0.GenSpmd

open Mathri.Sin Mathri.Tan Mathri.Tan.F64 Mathri.Sin.F64.TableData

/-- The program of the inputs the short path leaves. -/
def full : CertifiedTan64 where
  fn := tanFullFn "mathri_tan_p0_fullv" (tanWNearFn true T.ws "mathri_tan_p0_fullv")
  p := 0
  theorem_ := "Mathri.Tan.F64.P0.GenSpmd.full"
  sound := tanWNearFull_spec (by norm_num) T_ok d1TabCR_ok T_rot true _ _

def certified : CertifiedTan64 where
  fn := tqP0Fn "mathri_tan_p0_spmd" T.ws "tan_p0_fullv" full.fn
  p := 0
  theorem_ := "Mathri.Tan.F64.P0.GenSpmd.certified"
  sound := tqP0Fn_spec T_ok d1TabCR_ok T_rot full.sound _ _

end Mathri.Tan.F64.P0.GenSpmd
