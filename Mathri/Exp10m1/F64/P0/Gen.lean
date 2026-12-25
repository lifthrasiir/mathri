/-
`mathri_exp10m1_p0`: the binary64 `exp10m1`, faithful in round-to-nearest with no axiom, around
the kernels of the binary64 `exp10` (`Mathri.Exp10.F64.Inst`): with FMA (`e10Ker64`) and without
(`e10nKer64`), each proved on its own (`Mathri.Exp10m1.p0EFn_spec`).
With FMA the kernel of `Mathri.Exp10m1.ker10` (`Mathri.Expm1.m1PFn`) comes first, and `full` is the
slow path.
-/
module

public import Mathri.Exp10m1.F64.Spec
public import Mathri.Exp10m1.F64.Cert
public import Mathri.Exp10m1.Spec
public import Mathri.Exp10.F64.Inst
public import Mathri.Exp10.F64.NoFma
public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Exp10m1.F64.Quick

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
  fn := m1PFn (ker10 Mathri.Exp2.F64.CR.QuickHData.H512) quick10mLoP0 quick10mHi full.fn
    "exp10m1_p0_full" "mathri_exp10m1_p0"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.certified"
  sound := quick10mP0_spec Mathri.Exp2.F64.CR.QuickHData.tabOK
    Mathri.Exp2.F64.CR.QuickHData.shortOK full.sound _ _

/-- `mathri_exp10m1_p0` without FMA: faithful. -/
def noFma : CertifiedExp10m1 where
  fn := p0EFn Mathri.Exp10m1.F64.Data.W (e10nKer64IR Mathri.Exp10.F64.Inst.En) "mathri_exp10m1_p0"
  p := 0
  theorem_ := "Mathri.Exp10m1.F64.P0.Gen.noFma"
  sound := p0EFn_spec Mathri.Exp10m1.F64.Cert.inst (e10nKer64IR_Eval _)
    (fun _ hx hl hhi => e10nKer64_spec Mathri.Exp10.F64.Inst.inst Mathri.Exp10.F64.Inst.instN hx hl
      hhi) _

end Mathri.Exp10m1.F64.P0.Gen
