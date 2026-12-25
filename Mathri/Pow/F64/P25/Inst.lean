/-
`mathri_pow_p25`, `mathri_powr_p25` and `mathri_pown_p25` with FMA: the kernel in plain binary64
(`Mathri.Pow.F64.Lite.tier25`), and the programs of `Mathri.Pow.F64.P0.Inst` and `Mathri.Pow.F64.P0.LnInstN`
behind it, in a cold call. No axiom.
-/
module

public import Mathri.Pow.F64.LiteFns
public import Mathri.Pow.F64.P0.Inst
public import Mathri.Pow.F64.P0.LnInstN
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.P25.Inst

open Mathri.Pow

def pow_p25 : CertifiedPow :=
  Fs.powPN (Lite.powL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25_ok (by norm_num) (by norm_num)) "mathri_pow_p25" "pow_p0_full" "Mathri.Pow.F64.P25.Inst.pow_p25" P0.Inst.pow_p0
    (by decide)

def powr_p25 : CertifiedPowr :=
  Fs.powrPN (Lite.powL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25_ok (by norm_num) (by norm_num)) "mathri_powr_p25" "powr_p0_full" "Mathri.Pow.F64.P25.Inst.powr_p25" P0.Inst.powr_p0
    (by decide)

def pown_p25 : CertifiedPown :=
  Fs.pownPN (Lite.pownL_KOK (nf := false) CR.DdData.ok CR.DdData.ok4 Exp2.F64.P0.Data.tab256OK CR.DdData.expOK
    Lite.tier25_ok (by norm_num) (by norm_num)) "mathri_pown_p25" "pown_p0_full" "Mathri.Pow.F64.P25.Inst.pown_p25" P0.LnInstN.pown_p0
    (by decide)

end Mathri.Pow.F64.P25.Inst
