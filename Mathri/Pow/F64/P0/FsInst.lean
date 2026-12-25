/-
`mathri_pow_p0`, `mathri_powr_p0` and `mathri_pown_p0` with FMA: the kernel of `pow_cr`'s fast path
without its rounding test (`Mathri.Pow.F64.Fs.powPN`, …), and the programs of `Mathri.Pow.F64.P0.Inst`
and `Mathri.Pow.F64.P0.LnInstN` behind it, in a cold call. No axiom.
-/
module

public import Mathri.Pow.F64.P0.Inst
public import Mathri.Pow.F64.P0.LnInstN
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.P0.FsInst

open Mathri.Pow

def pow_p0 : CertifiedPow :=
  Fs.powPN (Fs.powP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl) "mathri_pow_p0"
    "pow_p0_full" "Mathri.Pow.F64.P0.FsInst.pow_p0" Inst.pow_p0 le_rfl

def powr_p0 : CertifiedPowr :=
  Fs.powrPN (Fs.powP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl) "mathri_powr_p0"
    "powr_p0_full" "Mathri.Pow.F64.P0.FsInst.powr_p0" Inst.powr_p0 le_rfl

def pown_p0 : CertifiedPown :=
  Fs.pownPN (Fs.pownP0_ok CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK le_rfl) "mathri_pown_p0"
    "pown_p0_full" "Mathri.Pow.F64.P0.FsInst.pown_p0" LnInstN.pown_p0 le_rfl

end Mathri.Pow.F64.P0.FsInst
