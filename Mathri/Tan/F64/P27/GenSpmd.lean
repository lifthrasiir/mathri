/-
`mathri_tan_p27_spmd`: the binary64 `tan` of the SPMD versions of `mathri_tan_p27`, within `2^27` ulps, on every input, with no axiom:
the short path of `mathri_tan_p27`, and for any other input the program of the directed modes, whose Payne–Hanek
reduction is in binary64 (`Mathri.Tan.tanFullFn`).
-/
module

public import Mathri.Tan.F64.AnyMode.Full
public import Mathri.Tan.F64.P27.Gen
import Mathri.Sin.F64.CR.FastTable
import Mathri.Tan.F64.TableRot
import Mathri.Tan.F64.Short

@[expose] public section

namespace Mathri.Tan.F64.P27.GenSpmd

open Mathri.Sin Mathri.Tan Mathri.Tan.F64 Mathri.Sin.F64.TableData

/-- The program of the inputs the short path leaves. -/
def full : CertifiedTan64 where
  fn := tanFullFn "mathri_tan_p27_fullv" (tanLowFn true T.ws "mathri_tan_p27_fullv")
  p := 27
  theorem_ := "Mathri.Tan.F64.P27.GenSpmd.full"
  sound := tanLowFull_spec (by norm_num) T_ok d1TabCR_ok T_rot true _ _

def certified : CertifiedTan64 where
  fn := shFn "mathri_tan_p27_spmd" 0x3e50000000000000#64 0#32 "tan_p27_short_kernel" (shLowIR T.ws sh26Sn sh26Cs shLowTanE)
    "tan_p27_fullv" full.fn
  p := 27
  theorem_ := "Mathri.Tan.F64.P27.GenSpmd.certified"
  sound := by
    rw [funext (shFn_run (sh26Tan_eval T.ws) _ _ _ _ _ _)]
    exact shTan_spec (sh26Tan_ok T_sh) full.sound

end Mathri.Tan.F64.P27.GenSpmd
