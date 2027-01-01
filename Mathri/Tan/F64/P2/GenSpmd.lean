/-
`mathri_tan_p2_spmd`: the binary64 `tan` of the SPMD versions of `mathri_tan_p2`, within 4 ulps, on every input, with no axiom:
the short path of `mathri_tan_p2`, and for any other input the program of the directed modes, whose Payne–Hanek
reduction is in binary64 (`Mathri.Tan.tanFullFn`).
-/
module

public import Mathri.Tan.F64.AnyMode.Full
public import Mathri.Tan.F64.P2.Gen
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot
import Mathri.Tan.F64.Short
import Mathri.Tan.F64.P2.Short

@[expose] public section

namespace Mathri.Tan.F64.P2.GenSpmd

open Mathri.Sin Mathri.Tan Mathri.Tan.F64 Mathri.Sin.F64.TableData

/-- The program of the inputs the short path leaves. -/
def full : CertifiedTan64 where
  fn := tanFullFn "mathri_tan_p2_fullv" (tanWNearFn true T.ws "mathri_tan_p2_fullv")
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.GenSpmd.full"
  sound := tanWNearFull_spec (by norm_num) T_ok d1TabCR_ok T_rot true _ _

def certified : CertifiedTan64 where
  fn := shFn "mathri_tan_p2_spmd" 0x3e50000000000000#64 0#32 "tan_p2_short_kernel" (sh2TanIR T.ws) "tan_p2_fullv"
    full.fn
  p := 2
  theorem_ := "Mathri.Tan.F64.P2.GenSpmd.certified"
  sound := by
    rw [funext (shFn_run (sh2TanIR_eval T.ws) _ _ _ _ _ _)]
    exact shTan_spec (sh2Tan_ok T_sh) full.sound

end Mathri.Tan.F64.P2.GenSpmd
