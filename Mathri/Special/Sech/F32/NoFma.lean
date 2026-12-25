/-
The binary64 `cosh_p0`, `sinh_p0` and `tanh_p0` without FMA (`Mathri.Sinh.F64.NoFma.Fn`) and their
promises, for the FMA-free `sechf`, `cschf` and `cothf`. They are the programs and theorems of
`Mathri.Sinh.F64.NoFma`, which also holds the correctly rounded ones: from here those, their tables
and their axioms are not imported.
-/
module

public import Mathri.Sinh.F64.NoFma.Fn
public import Mathri.Sinh.Spec
public import Mathri.Exp.F64.Inst
import Mathri.Sinh.F64.Spec
import Mathri.Sinh.F64.SinhSpec
import Mathri.Sinh.F64.TanhSpec
import Mathri.Sinh.F64.NoFma.Div
import Mathri.Sinh.F64.NoFma.Poly
import Mathri.F64.Dekker

@[expose] public section

namespace Mathri.Special.Sech.F32.NoFma

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Exp Mathri.Sinh

private theorem sq_good : SqGood dkE := by
  intro t ft h1 h4
  obtain ⟨-, fd, -, vd⟩ := dk_spec ft (le_trans (by norm_num) h1) (le_trans h4 (by norm_num))
  exact ⟨fd, by rw [vd, sq]⟩

private theorem ker_good : ChKerGood (efnKer64 Exp.F64.Inst.En) :=
  fun _ hx hl hhi => efnKer64_spec Exp.F64.Inst.inst Exp.F64.Inst.instN hx hl hhi

/-- `cosh_p0` without FMA. -/
def cosh_p0 : CertifiedCosh where
  fn := nfCoshFn64 Exp.F64.Inst.En "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F32.NoFma.cosh_p0"
  sound := by
    rw [show (nfCoshFn64 Exp.F64.Inst.En "mathri_cosh_p0").run = _ from
      funext (nfCoshFn64_run Exp.F64.Inst.En _)]
    exact coshK_spec ker_good sq_good

/-- `sinh_p0` without FMA. -/
def sinh_p0 : CertifiedSinh where
  fn := nfSinhFn64 Exp.F64.Inst.En "mathri_sinh_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F32.NoFma.sinh_p0"
  sound := by
    rw [show (nfSinhFn64 Exp.F64.Inst.En "mathri_sinh_p0").run = _ from
      funext (nfSinhFn64_run Exp.F64.Inst.En _)]
    exact sinhK_spec ker_good sq_good

/-- `tanh_p0` without FMA. -/
def tanh_p0 : CertifiedTanh where
  fn := nfTanhFn64 Exp.F64.Inst.En "mathri_tanh_p0"
  p := 0
  theorem_ := "Mathri.Special.Sech.F32.NoFma.tanh_p0"
  sound := by
    rw [show (nfTanhFn64 Exp.F64.Inst.En "mathri_tanh_p0").run = _ from
      funext (nfTanhFn64_run Exp.F64.Inst.En _)]
    exact tanhK_spec nfThPoly_spec ker_good nfThDivF_good

end Mathri.Special.Sech.F32.NoFma
