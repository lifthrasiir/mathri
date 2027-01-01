/-
The scalar `mathri_pow_p0`, `mathri_pow_p12` and `mathri_pow_p25` with FMA: the programs of
`Mathri.Pow.F64.SelP0Inst` and `SelInst`, which their SPMD versions run, behind the test of `y` of
`Mathri.Pow.F64.Early`; and `mathri_pown_p12` and `mathri_pown_p25`, behind the multiplications for a small `n` of
`Mathri.Pow.F64.Small`; for a small `n` and an extreme `x` these call the program of the SPMD versions, cold, so that
both give one result. No axiom.
-/
module

public import Mathri.Pow.F64.Early
public import Mathri.Pow.F64.Small
public import Mathri.Pow.F64.SelInst
public import Mathri.Pow.F64.SelP0Inst

@[expose] public section

namespace Mathri.Pow.F64.EarlyInst

open Mathri.Pow Mathri.Pow.F64.Sel

def pow_p0 : CertifiedPow := powE SelP0Inst.pow_p0 P0.FsInst.pow_p0 le_rfl (by decide) "pow_p0_cold"
  "Mathri.Pow.F64.EarlyInst.pow_p0"

def pow_p12 : CertifiedPow := powE SelInst.pow_p12 P12.LiteInst.pow_p12 le_rfl (by decide) "pow_p12_cold"
  "Mathri.Pow.F64.EarlyInst.pow_p12"

def pow_p25 : CertifiedPow := powE SelInst.pow_p25 P25.Inst.pow_p25 le_rfl (by decide) "pow_p25_cold"
  "Mathri.Pow.F64.EarlyInst.pow_p25"

def pown_p12 : CertifiedPown := pownE SelInst.pown_p12 SelInst.pown_p12 le_rfl (by decide) "pown_p12_extreme"
  "Mathri.Pow.F64.EarlyInst.pown_p12"

def pown_p25 : CertifiedPown := pownE SelInst.pown_p25 SelInst.pown_p25 le_rfl (by decide) "pown_p25_extreme"
  "Mathri.Pow.F64.EarlyInst.pown_p25"

end Mathri.Pow.F64.EarlyInst
