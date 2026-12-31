/-
The `gamma_p_invf`, `gamma_q_invf`, `gamma_p_inv` and `gamma_q_inv` families (docs/gamma_p_inv.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.GammaIncInv.Promise
public import Mathri.Special.GammaIncInv.F32.P0.Gen
public import Mathri.Special.GammaIncInv.Promise64
public import Mathri.Special.GammaIncInv.F64.P2.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_gamma_p_invf_*`: one program, with no FMA. -/
def gammaPInvf : Fam where
  F := GammaIncInv.gamma_p_invf
  ladder := [prog GammaIncInv.ofP32 GammaIncInv.F32.P0.Gen.p]
  ladderNoFma := [prog GammaIncInv.ofP32 GammaIncInv.F32.P0.Gen.p]

/-- `mathri_gamma_q_invf_*`: likewise. -/
def gammaQInvf : Fam where
  F := GammaIncInv.gamma_q_invf
  ladder := [prog GammaIncInv.ofQ32 GammaIncInv.F32.P0.Gen.q]
  ladderNoFma := [prog GammaIncInv.ofQ32 GammaIncInv.F32.P0.Gen.q]

/-- `mathri_gamma_p_inv_*`. -/
def gammaPInv : Fam where
  F := GammaIncInv.gamma_p_inv
  ladder := [prog GammaIncInv.ofP64 GammaIncInv.F64.P2.Gen.p]
  ladderNoFma := [prog GammaIncInv.ofP64 GammaIncInv.F64.P2.Gen.pNoFma]
  minP := 2

/-- `mathri_gamma_q_inv_*`. -/
def gammaQInv : Fam where
  F := GammaIncInv.gamma_q_inv
  ladder := [prog GammaIncInv.ofQ64 GammaIncInv.F64.P2.Gen.q]
  ladderNoFma := [prog GammaIncInv.ofQ64 GammaIncInv.F64.P2.Gen.qNoFma]
  minP := 2

def gammaIncInvEntries : Entries where
  fams := [gammaPInvf, gammaQInvf, gammaPInv, gammaQInv]

end Mathri.Registry
