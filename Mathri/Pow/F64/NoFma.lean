/-
The binary64 `pow`, `powr` and `pown` without FMA on the kernel in plain binary64 (`Mathri.Pow.F64.LiteRed`): `p12` and
`p25`; and `p0`, `cr` and the interval versions on the kernel of `pow_cr`'s fast path (`Mathri.Pow.F64.CR.FastRed`). They
call the FMA-free programs of `Mathri.Pow.F64.P0.Inst`, `CR.Inst` and `IN.Inst` cold.
The interval versions have `Mathri.Pow.F64.IN.Outer` beside that kernel.
-/
module

public import Mathri.Pow.F64.LiteFns
public import Mathri.Pow.F64.P0.Inst
public import Mathri.Pow.F64.CR.Inst
public import Mathri.Pow.F64.IN.Inst
public import Mathri.Pow.F64.IN.Outer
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

def pow_p0 : CertifiedPow :=
  Fs.powPN (Fs.powP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl true) "mathri_pow_p0"
    "pow_p0_nofma_full" "Mathri.Pow.F64.NoFma.pow_p0" P0.Inst.pow_p0NoFma le_rfl

def pow_cr : CertifiedPowCR :=
  Fs.powCR CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pow_cr" "pow_cr_nofma_full"
    "Mathri.Pow.F64.NoFma.pow_cr" CR.Inst.pow_crNoFma true

def pow_in : CertifiedPowIn :=
  IN.powIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pow_in" "pow_in_nofma_full"
    "Mathri.Pow.F64.NoFma.pow_in" IN.Inst.pow_inNoFma true

def powr_p0 : CertifiedPowr :=
  Fs.powrPN (Fs.powP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl true) "mathri_powr_p0"
    "powr_p0_nofma_full" "Mathri.Pow.F64.NoFma.powr_p0" P0.Inst.powr_p0NoFma le_rfl

def powr_cr : CertifiedPowrCR :=
  Fs.powrCR CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_powr_cr" "powr_cr_nofma_full"
    "Mathri.Pow.F64.NoFma.powr_cr" CR.Inst.powr_crNoFma true

def powr_in : CertifiedPowrIn :=
  IN.powrIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_powr_in" "powr_in_nofma_full"
    "Mathri.Pow.F64.NoFma.powr_in" IN.Inst.powr_inNoFma true

def pown_p0 : CertifiedPown :=
  Fs.pownPN (Fs.pownP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl true) "mathri_pown_p0"
    "pown_p0_nofma_full" "Mathri.Pow.F64.NoFma.pown_p0" P0.Inst.pown_p0NoFma le_rfl

def pown_cr : CertifiedPownCR :=
  Fs.pownCR CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pown_cr" "pown_cr_nofma_full"
    "Mathri.Pow.F64.NoFma.pown_cr" CR.Inst.pown_crNoFma true

def pown_in : CertifiedPownIn :=
  IN.pownIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pown_in" "pown_in_nofma_full"
    "Mathri.Pow.F64.NoFma.pown_in" IN.Inst.pown_inNoFma true

end Mathri.Pow.F64.NoFma
