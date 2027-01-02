/-
`mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in` with FMA: the kernel of `pow_cr`'s fast path with
the neighbour test and what stands beside it (`Mathri.Pow.F64.IN.powIn`, …), and the programs of `Mathri.Pow.F64.IN.Inst` behind
it, in a cold call. The axioms `Mathri.TMD.pow_in_tmd` and `Mathri.TMD.pown_in_tmd` serve only those,
and only to prove that no run with `y` (`n`) an integer from `-180` to `13113`, or beyond `±2^53`, fails.
-/
module

public import Mathri.Pow.F64.IN.Inst
public import Mathri.Pow.F64.IN.Outer
public import Mathri.Pow.F64.CR.DdData
public import Mathri.Exp2.F64.P0.Data

@[expose] public section

namespace Mathri.Pow.F64.IN.FsInst

open Mathri.Pow

def pow_in : CertifiedPowIn :=
  IN.powIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pow_in" "pow_in_full"
    "Mathri.Pow.F64.IN.FsInst.pow_in" Inst.pow_in

def powr_in : CertifiedPowrIn :=
  IN.powrIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_powr_in" "powr_in_full"
    "Mathri.Pow.F64.IN.FsInst.powr_in" Inst.powr_in

def pown_in : CertifiedPownIn :=
  IN.pownIn CR.DdData.ok Exp2.F64.P0.Data.tab256OK CR.DdData.expOK "mathri_pown_in" "pown_in_full"
    "Mathri.Pow.F64.IN.FsInst.pown_in" Inst.pown_in

end Mathri.Pow.F64.IN.FsInst
