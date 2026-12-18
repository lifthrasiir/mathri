/-
`mathri_log1p_p0`: faithful with no axiom (`Mathri.Log1p.log1p64F_faithful`), on the kernel data
of the binary64 `log2` (`Mathri.Log2.F64.Inst`, `Mathri.Log2.F64.Data`): with FMA (`log1p_p0`, the
kernel `Mathri.Log1p.lnAddP` on `log2_p0`'s kernel), and its FMA-free variant under the same name
(`log1p_p0NoFma`, the kernel `Mathri.Log1p.lnAddD`), a program of its own. Both run in
round-to-nearest.
-/
module

public import Mathri.Log1p.F64.P0.Spec
public import Mathri.Log1p.F64.P0.LnAddP
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Log1p.F64.P0.Inst

open Mathri.Log1p Mathri.Log2.F64.Data

def log1p_p0 : CertifiedLog1p where
  fn := log1p64FnK (lnAddPIR W) "mathri_log1p_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F64.P0.Inst.log1p_p0"
  sound := by
    rw [show (log1p64FnK (lnAddPIR W) "mathri_log1p_p0").run = log1p64F (lnAddP W) from
      funext (log1p64FnK_run (fun pool x c ρ => lnAddPIR_eval W pool x c ρ) _)]
    exact log1p64F_faithful
      (fun x c => lnAddP_ok Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.pinst x c)

def log1p_p0NoFma : CertifiedLog1p where
  fn := log1p64Fn true W "mathri_log1p_p0"
  p := 0
  theorem_ := "Mathri.Log1p.F64.P0.Inst.log1p_p0NoFma"
  sound := by
    rw [show (log1p64Fn true W "mathri_log1p_p0").run = log1p64F (lnAddN true W) from
      funext (log1p64Fn_run true W _)]
    exact log1p64F_faithful (fun x c => lnAddD_ok Mathri.Log2.F64.Inst.inst x c)

end Mathri.Log1p.F64.P0.Inst
