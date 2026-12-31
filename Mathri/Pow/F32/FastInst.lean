/-
The binary32 `pow`, `powr` and `pown` with FMA on the binary64 kernel of `powf_cr`'s fast path (`Mathri.Pow.F32.FastRed`):
the interval versions, and `p0`, `p7` and `p14` (`_f64`: there are programs in binary32 arithmetic of these
accuracies too, of which the SPMD versions of `p14` run `P14.Inst`). They call the programs of `Mathri.Pow.F32.IN.Inst` and `P0.Inst` cold. No axiom
but those of the former.
-/
module

public import Mathri.Pow.F32.FastFns
public import Mathri.Pow.F32.ClampIn
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Pow.F32.IN.Inst
public import Mathri.Log2.F64.Inst
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F32.FastInst

open Mathri.Pow Mathri.Pow.F32.Fast

def powf_in : CertifiedPowfIn :=
  Clamp.powfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powf_in" "powf_in_full"
    "Mathri.Pow.F32.FastInst.powf_in" IN.Inst.powf_in

def powf_p0_f64 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) "mathri_powf_p0_f64" "powf_p0_full"
    "Mathri.Pow.F32.FastInst.powf_p0_f64" P0.Inst.powf_p0 (by decide)

def powf_p7 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn "mathri_powf_p7" "powf_p0_full"
    "Mathri.Pow.F32.FastInst.powf_p7" P0.Inst.powf_p0 (by decide)

def powf_p14_f64 : CertifiedPowf :=
  Fast.powfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powf_p14_f64" "powf_p0_full"
    "Mathri.Pow.F32.FastInst.powf_p14_f64" P0.Inst.powf_p0 (by decide)

def powrf_in : CertifiedPowrfIn :=
  Clamp.powrfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_powrf_in" "powrf_in_full"
    "Mathri.Pow.F32.FastInst.powrf_in" IN.Inst.powrf_in

def powrf_p0_f64 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) "mathri_powrf_p0_f64" "powrf_p0_full"
    "Mathri.Pow.F32.FastInst.powrf_p0_f64" P0.Inst.powrf_p0 (by decide)

def powrf_p7 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn "mathri_powrf_p7" "powrf_p0_full"
    "Mathri.Pow.F32.FastInst.powrf_p7" P0.Inst.powrf_p0 (by decide)

def powrf_p14_f64 : CertifiedPowrf :=
  Fast.powrfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_powrf_p14_f64" "powrf_p0_full"
    "Mathri.Pow.F32.FastInst.powrf_p14_f64" P0.Inst.powrf_p0 (by decide)

def pownf_in : CertifiedPownfIn :=
  Clamp.pownfIn Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK "mathri_pownf_in" "pownf_in_full"
    "Mathri.Pow.F32.FastInst.pownf_in" IN.Inst.pownf_in

def pownf_p0_f64 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK (t0_pn le_rfl) "mathri_pownf_p0_f64" "pownf_p0_full"
    "Mathri.Pow.F32.FastInst.pownf_p0_f64" P0.Inst.pownf_p0 (by decide)

def pownf_p7 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t7_pn "mathri_pownf_p7" "pownf_p0_full"
    "Mathri.Pow.F32.FastInst.pownf_p7" P0.Inst.pownf_p0 (by decide)

def pownf_p14_f64 : CertifiedPownf :=
  Fast.pownfPN Log2.F64.Inst.inst.tab Exp2.F64.P0.Data.tab256OK t14_pn "mathri_pownf_p14_f64" "pownf_p0_full"
    "Mathri.Pow.F32.FastInst.pownf_p14_f64" P0.Inst.pownf_p0 (by decide)

end Mathri.Pow.F32.FastInst
