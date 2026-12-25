/-
The binary64 `pow`, `powr` and `pown` without FMA on the kernel in plain binary64 (`Mathri.Pow.F64.LiteRed`): `p12` and
`p25`. They call the FMA-free programs of `Mathri.Pow.F64.P0.Inst` cold. No axiom.
-/
module

public import Mathri.Pow.F64.LiteFns
public import Mathri.Pow.F64.P0.Inst
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.NoFma

open Mathri.Pow

def pow_p12 : CertifiedPow :=
  Fs.powPN (Lite.powL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier12n_ok le_rfl le_rfl) "mathri_pow_p12" "pow_p0_nofma_full" "Mathri.Pow.F64.NoFma.pow_p12"
    P0.Inst.pow_p0NoFma (by decide)

def pow_p25 : CertifiedPow :=
  Fs.powPN (Lite.powL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25n_ok (by norm_num) (by norm_num)) "mathri_pow_p25" "pow_p0_nofma_full" "Mathri.Pow.F64.NoFma.pow_p25"
    P0.Inst.pow_p0NoFma (by decide)

def powr_p12 : CertifiedPowr :=
  Fs.powrPN (Lite.powL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier12n_ok le_rfl le_rfl) "mathri_powr_p12" "powr_p0_nofma_full" "Mathri.Pow.F64.NoFma.powr_p12"
    P0.Inst.powr_p0NoFma (by decide)

def powr_p25 : CertifiedPowr :=
  Fs.powrPN (Lite.powL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25n_ok (by norm_num) (by norm_num)) "mathri_powr_p25" "powr_p0_nofma_full" "Mathri.Pow.F64.NoFma.powr_p25"
    P0.Inst.powr_p0NoFma (by decide)

def pown_p12 : CertifiedPown :=
  Fs.pownPN (Lite.pownL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier12n_ok le_rfl le_rfl) "mathri_pown_p12" "pown_p0_nofma_full" "Mathri.Pow.F64.NoFma.pown_p12"
    P0.Inst.pown_p0NoFma (by decide)

def pown_p25 : CertifiedPown :=
  Fs.pownPN (Lite.pownL_KOK (nf := true) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25n_ok (by norm_num) (by norm_num)) "mathri_pown_p25" "pown_p0_nofma_full" "Mathri.Pow.F64.NoFma.pown_p25"
    P0.Inst.pown_p0NoFma (by decide)

end Mathri.Pow.F64.NoFma
