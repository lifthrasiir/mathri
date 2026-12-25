/-
The faithful binary64 `sind`, `cosd` and `tand`, `mathri_{sin,cos,tan}d_p0`, with no axiom: the
kernels of `mathri_{sin,cos,tan}pi_p0` (`Mathri.Pi.F64.Inst`) on the reduction of
`Mathri.Special.Deg.F64.Red`. With FMA.
-/
module

public import Mathri.Special.Deg.F64.Spec
public import Mathri.Pi.F64.Fn
public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.Fn
import Mathri.Sin.F64.CR.FastTable
import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Special.Deg.F64.P0.Inst

open Mathri.Pi Mathri.Sin Mathri.Sin.F64.TableData Mathri.Tan Mathri.IR

theorem d1_ok : D1KerOK (d1Ker T.ws) 0 (1 / 2 ^ 62) := d1Ker_ok T_ok

theorem ker_ok : (fn : PiFn) → PPKerOK fn (ppKer T.ws fn) 0
  | .sin => ppKerOK_sin d1_ok (by norm_num)
  | .cos => ppKerOK_cos d1_ok (by norm_num)
  | .tan => ppKerOK_tan (tanKer_ok (c64FKP_ok T_ok d1TabCR_ok))

theorem spec (fn : PiFn) (name : String) :
    DegSpec64 fn (dhFn (fun {_} => dhKtIR (fun {_} => ppKerIR T.ws fn)) fn name).run (some 0) :=
  dhFn_spec (dhKtIR_eval (fun i rh rl ρ => ppKerIR_eval T.ws fn i rh rl ρ))
    (dhKt_ok dhDD_ok (ker_ok fn)) le_rfl name

def sind_p0 : CertifiedDeg64 where
  which := .sin
  fn := dhFn (fun {_} => dhKtIR (fun {_} => ppKerIR T.ws .sin)) .sin "mathri_sind_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.P0.Inst.sind_p0"
  sound := spec .sin _

def cosd_p0 : CertifiedDeg64 where
  which := .cos
  fn := dhFn (fun {_} => dhKtIR (fun {_} => ppKerIR T.ws .cos)) .cos "mathri_cosd_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.P0.Inst.cosd_p0"
  sound := spec .cos _

def tand_p0 : CertifiedDeg64 where
  which := .tan
  fn := dhFn (fun {_} => dhKtIR (fun {_} => ppKerIR T.ws .tan)) .tan "mathri_tand_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F64.P0.Inst.tand_p0"
  sound := spec .tan _

end Mathri.Special.Deg.F64.P0.Inst
