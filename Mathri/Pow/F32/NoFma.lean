/-
The binary32 `pow`, `powr` and `pown` without FMA on the binary64 kernel of `Mathri.Pow.F32.FastRed`: `cr`, the interval
versions, `p0`, `p7` and `p14` (`_f64`: the SPMD versions of `p14` are in binary32 arithmetic, `P14.NoFma`). They
call the programs of `Mathri.Pow.F32.Inst` and `IN.Inst` cold.
-/
module

public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.ClampIn
public import Mathri.Pow.F32.Inst
public import Mathri.Pow.F32.IN.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F32.NoFma

open Mathri.Pow Mathri.Pow.F32.Fast


def powf_cr : CertifiedPowfCR :=
  Fast.powfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powf_cr" "powf_cr_nofma_full"
    "Mathri.Pow.F32.NoFma.powf_cr" Inst.powf_cr true

def powf_in : CertifiedPowfIn :=
  Clamp.powfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powf_in" "powf_in_nofma_full"
    "Mathri.Pow.F32.NoFma.powf_in" IN.Inst.powf_in true

def powf_p0_f64 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_powf_p0_f64" "powf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powf_p0_f64" Inst.powf_p0 (by decide) true

def powf_p7 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_powf_p7" "powf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powf_p7" Inst.powf_p0 (by decide) true

def powf_p14_f64 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powf_p14_f64" "powf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powf_p14_f64" Inst.powf_p0 (by decide) true

def powrf_cr : CertifiedPowrfCR :=
  Fast.powrfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powrf_cr" "powrf_cr_nofma_full"
    "Mathri.Pow.F32.NoFma.powrf_cr" Inst.powrf_cr true

def powrf_in : CertifiedPowrfIn :=
  Clamp.powrfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powrf_in" "powrf_in_nofma_full"
    "Mathri.Pow.F32.NoFma.powrf_in" IN.Inst.powrf_in true

def powrf_p0_f64 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_powrf_p0_f64" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powrf_p0_f64" Inst.powrf_p0 (by decide) true

def powrf_p7 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_powrf_p7" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powrf_p7" Inst.powrf_p0 (by decide) true

def powrf_p14_f64 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powrf_p14_f64" "powrf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.powrf_p14_f64" Inst.powrf_p0 (by decide) true

def pownf_cr : CertifiedPownfCR :=
  Fast.pownfCR Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_pownf_cr" "pownf_cr_nofma_full"
    "Mathri.Pow.F32.NoFma.pownf_cr" Inst.pownf_cr true

def pownf_in : CertifiedPownfIn :=
  Clamp.pownfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_pownf_in" "pownf_in_nofma_full"
    "Mathri.Pow.F32.NoFma.pownf_in" IN.Inst.pownf_in true

def pownf_p0_f64 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0n_pn le_rfl) "mathri_pownf_p0_f64" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.pownf_p0_f64" Inst.pownf_p0 (by decide) true

def pownf_p7 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7n_pn "mathri_pownf_p7" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.pownf_p7" Inst.pownf_p0 (by decide) true

def pownf_p14_f64 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_pownf_p14_f64" "pownf_p0_nofma_full"
    "Mathri.Pow.F32.NoFma.pownf_p14_f64" Inst.pownf_p0 (by decide) true

end Mathri.Pow.F32.NoFma
