/-
The `betainc_reg_invf`, `betaincc_reg_invf`, `betainc_reg_inv` and `betaincc_reg_inv` families (docs/betainc_reg_inv.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.BetaincInv.Promise
public import Mathri.Special.BetaincInv.F32.P0.Gen
public import Mathri.Special.BetaincInv.Promise64
public import Mathri.Special.BetaincInv.F64.P3.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_betainc_reg_invf_*`. -/
def betaincRegInvf : Fam where
  F := BetaincInv.betainc_reg_invf
  ladder := [prog BetaincInv.of32 BetaincInv.F32.P0.Gen.p0]
  ladderNoFma := [prog BetaincInv.of32 BetaincInv.F32.P0.Gen.p0NoFma]

/-- `mathri_betaincc_reg_invf_*`. -/
def betainccRegInvf : Fam where
  F := BetaincInv.betaincc_reg_invf
  ladder := [prog BetaincInv.ofc32 BetaincInv.F32.P0.Gen.c]
  ladderNoFma := [prog BetaincInv.ofc32 BetaincInv.F32.P0.Gen.cNoFma]

/-- `mathri_betainc_reg_inv_*`. -/
def betaincRegInv : Fam where
  F := BetaincInv.betainc_reg_inv
  ladder := [prog BetaincInv.of64 BetaincInv.F64.P3.Gen.p]
  ladderNoFma := [prog BetaincInv.of64 BetaincInv.F64.P3.Gen.pNoFma]
  minP := 3

/-- `mathri_betaincc_reg_inv_*`. -/
def betainccRegInv : Fam where
  F := BetaincInv.betaincc_reg_inv
  ladder := [prog BetaincInv.ofc64 BetaincInv.F64.P3.Gen.q]
  ladderNoFma := [prog BetaincInv.ofc64 BetaincInv.F64.P3.Gen.qNoFma]
  minP := 3

def betaincInvEntries : Entries where
  fams := [betaincRegInvf, betainccRegInvf, betaincRegInv, betainccRegInv]

end Mathri.Registry
