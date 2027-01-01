/-
`mathri_exp10m1_p0`: the binary64 `exp10m1`, faithful in round-to-nearest with no axiom, around
the kernels of the binary64 `exp10` (`Mathri.Exp10.F64.Inst`): with FMA (`e10Ker64`) and without
(`e10nKer64`), each proved on its own (`Mathri.Exp10m1.p0EFn_spec`).
With FMA the kernel of `Mathri.Exp10m1.ker10` (`Mathri.Expm1.m1WPFn`) comes first, then the tiny and the huge
arguments (`ends10Fn`), and `full` is the slow path.
Without FMA `Mathri.Exp10m1.kerN10` (`Mathri.Expm1.m1WPFn`) comes before `fullNoFma`.
-/
module

public import Mathri.Exp10m1.F64.Spec
public import Mathri.Exp10m1.F64.Cert
public import Mathri.Exp10m1.Spec
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp10m1.F64.Ker
public import Mathri.Exp10m1.F64.NoFma.Ker
public import Mathri.Exp10m1.F64.Quick
public import Mathri.Exp10m1.F64.PnEnds

@[expose] public section

namespace Mathri.Exp10m1.F64.P0.Gen

open Mathri.Exp10m1 Mathri.Exp10 Mathri.Expm1

/-- The slow path of `mathri_exp10m1_p0`: faithful. -/
def full : CertifiedExp10m1 where
  fn := p0EFn Mathri.Exp10m1.F64.Data.W (e10Ker64IR Mathri.Exp10.F64.Inst.E) "mathri_exp10m1_p0_full"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.full"
  sound := p0EFn_spec Mathri.Exp10m1.F64.Cert.inst (e10Ker64IR_Eval _)
    (fun _ hx hl hhi => e10Ker64_spec Mathri.Exp10.F64.Inst.inst hx hl hhi) _

/-- `mathri_exp10m1_p0`: faithful. -/
def certified : CertifiedExp10m1 where
  fn := m1WPFn true (ker10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoP0 quick10mHiW quick10mHpW
    (ends10Fn (m1NegFn quick10mwn full.fn))
    "mathri_exp10m1_p0"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.certified"
  sound := quick10mP0_core true (fun _ => ker10_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) (ends10_spec le_rfl (quick10mNeg_spec full.sound)) _

/-- The slow path without FMA: the program over the whole range. -/
def fullNoFma : CertifiedExp10m1 where
  fn := p0EFn Mathri.Exp10m1.F64.Data.W (e10nKer64IR Mathri.Exp10.F64.Inst.En) "mathri_exp10m1_p0_full"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.fullNoFma"
  sound := p0EFn_spec Mathri.Exp10m1.F64.Cert.inst (e10nKer64IR_Eval _)
    (fun _ hx hl hhi => e10nKer64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN hx hl
      hhi) _

/-- The faithful function without FMA. -/
def noFma : CertifiedExp10m1 where
  fn := m1WPFn false (kerN10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoP0 quick10mHiW quick10mHpW
    (m1NegFn quick10mwn fullNoFma.fn)
    "mathri_exp10m1_p0"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.noFma"
  sound := quick10mP0_spec false (fun _ => kerN10_ok Mathri.Exp2.F64.CR.QuickHData.tabOK Mathri.Exp2.F64.CR.QuickHData.shortOK)
    (by unfold macβ; norm_num) fullNoFma.sound _

end Mathri.Exp10m1.F64.P0.Gen
