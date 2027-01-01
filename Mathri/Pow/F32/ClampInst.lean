/-
The binary32 `pow`, `powr` and `pown` at `p0`, `p7` and `p14` on the clamped kernel of
`Mathri.Pow.F32.ClampFns`, with FMA (as `Mathri.Pow.F32.FastInst`) and without (`NoFma`, as
`Mathri.Pow.F32.NoFma`), under the same C names. No axiom but those of the programs they call cold.
-/
module

public import Mathri.Pow.F32.ClampFns
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Pow.F32.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F32.ClampInst

open Mathri.Pow Mathri.Pow.F32.Fast Mathri.Pow.F32.Clamp

def pownf_p0_f64 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) "mathri_pownf_p0_f64" "pownf_p0_full"
    "Mathri.Pow.F32.ClampInst.pownf_p0_f64" P0.Inst.pownf_p0 (by decide)

def pownf_p7 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn "mathri_pownf_p7" "pownf_p0_full"
    "Mathri.Pow.F32.ClampInst.pownf_p7" P0.Inst.pownf_p0 (by decide)

def pownf_p14_f64 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_pownf_p14_f64" "pownf_p0_full"
    "Mathri.Pow.F32.ClampInst.pownf_p14_f64" P0.Inst.pownf_p0 (by decide)

end Mathri.Pow.F32.ClampInst

namespace Mathri.Pow.F32.ClampInst.NoFma

open Mathri.Pow Mathri.Pow.F32.Fast Mathri.Pow.F32.Clamp

def powf_p0_f64 : CertifiedPowf :=
  powfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_powf_p0_f64" "powf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powf_p0_f64" Inst.powf_p0 (by decide) true

def powf_p7 : CertifiedPowf :=
  powfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_powf_p7" "powf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powf_p7" Inst.powf_p0 (by decide) true

def powf_p14_f64 : CertifiedPowf :=
  powfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powf_p14_f64" "powf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powf_p14_f64" Inst.powf_p0 (by decide) true

def powrf_p0_f64 : CertifiedPowrf :=
  powrfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_powrf_p0_f64" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powrf_p0_f64" Inst.powrf_p0 (by decide) true

def powrf_p7 : CertifiedPowrf :=
  powrfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_powrf_p7" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powrf_p7" Inst.powrf_p0 (by decide) true

def powrf_p14_f64 : CertifiedPowrf :=
  powrfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powrf_p14_f64" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.powrf_p14_f64" Inst.powrf_p0 (by decide) true

def pownf_p0_f64 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_pownf_p0_f64" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.pownf_p0_f64" Inst.pownf_p0 (by decide) true

def pownf_p7 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_pownf_p7" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.pownf_p7" Inst.pownf_p0 (by decide) true

def pownf_p14_f64 : CertifiedPownf :=
  pownfPNc Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_pownf_p14_f64" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.ClampInst.NoFma.pownf_p14_f64" Inst.pownf_p0 (by decide) true

end Mathri.Pow.F32.ClampInst.NoFma
