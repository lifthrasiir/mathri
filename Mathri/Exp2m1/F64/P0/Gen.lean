/-
`mathri_exp2m1_p0`: the binary64 `2^x - 1`, faithful in round-to-nearest with no axiom, around the
kernel of `exp2` (`Mathri.Exp2.F64.Inst`): with FMA (`e64KerIR`) and without (`e64nKerIR`), each
proved on its own (`Mathri.Exp2m1.p0DFn_spec`).
With FMA the kernel of `Mathri.Exp2m1.ker2` (`Mathri.Expm1.m1WPFn`) comes first, and `full` is the
slow path.
Without FMA `Mathri.Exp2m1.kerN2` (`Mathri.Expm1.m1WPFn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp2m1.F64.Spec
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp2m1.F64.Ker
public import Mathri.Exp2m1.F64.NoFma.Ker
public import Mathri.Exp2m1.F64.Quick

@[expose] public section

namespace Mathri.Exp2m1.F64.P0.Gen

open Mathri.Exp2 Mathri.Exp2m1 Mathri.Expm1

/-- The slow path of `mathri_exp2m1_p0`: faithful. -/
def full : CertifiedExp2m1 where
  fn := p0DFn (e64KerIR Mathri.Exp2.F64.Data.W) "mathri_exp2m1_p0_full"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.full"
  sound := p0DFn_spec (e64KerIR_Eval _) (e64Ker_good Mathri.Exp2.F64.Inst.ker) _

/-- `mathri_exp2m1_p0`: faithful. -/
def certified : CertifiedExp2m1 where
  fn := m1WPFn true (ker2 Mathri.Exp2.F64.CR.QuickData.C Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoP0 quick2HiW quick2HpW
    (m1NegFn quick2wn full.fn)
    "mathri_exp2m1_p0"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.certified"
  sound := quick2P0_spec true (fun _ => ker2_ok Mathri.Exp2.F64.CR.QuickData.inst Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) full.sound _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp2m1 where
  fn := p0DFn (e64nKerIR Mathri.Exp2.F64.Data.W) "mathri_exp2m1_p0_full"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.fullNoFma"
  sound := p0DFn_spec (e64nKerIR_Eval _)
    (fun _ hx hlo hhi _ => e64nKer_ok Mathri.Exp2.F64.Inst.inst hx hlo hhi) _

/-- The faithful function without FMA. -/
def noFma : CertifiedExp2m1 where
  fn := m1WPFn false (kerN2 Mathri.Exp2.F64.CR.QuickHData.H512) quick2LoP0 quick2HiW quick2HpW
    (m1NegFn quick2wn fullNoFma.fn)
    "mathri_exp2m1_p0"
  p := 0
  theorem_ := "Mathri.Exp2m1.F64.P0.Gen.noFma"
  sound := quick2P0_spec false (fun _ => kerN2_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) fullNoFma.sound _

end Mathri.Exp2m1.F64.P0.Gen
