/-
The binary64 interval versions `mathri_asinh_in`, `mathri_acosh_in` and `mathri_atanh_in`: the shells
of `Mathri.Asinh.F64.IN.Fn` on the kernel words of the binary64 `log2` (`Mathri.Log2.F64.Data`) around
the accurate paths of `Mathri.Asinh.F64.IN.AccIn` (on the data of `log2`'s accurate kernel and of
`atan`'s square root, `Mathri.Atan.F64.CR.AccData`), under the axioms `Mathri.TMD.asinh_in_tmd`,
`acosh_in_tmd` and `atanh_in_tmd`. The programs need FMA; their FMA-free variants (`…NoFma`) run the
same shells with `nf`: the arguments on Dekker's products and the fast path of
`Mathri.Asinh.F64.IN.NoFma.Fast`, around the same accurate paths.
-/
module

public import Mathri.Asinh.F64.IN.Spec
public import Mathri.Asinh.F64.IN.AccIn
public import Mathri.Log2.F64.Inst
public import Mathri.Atan.F64.CR.Inst
import Mathri.IR.Lin

@[expose] public section

namespace Mathri.Asinh.F64.IN.Inst

open Mathri.Asinh Mathri.Log2.F64.Data Mathri.F64 FloatLib.Floats

/-- The accurate path of `asinh_in` keeps its promise. -/
theorem asAccOK : AsInAccSpec (asInAccF Mathri.Atan.F64.CR.AccData.D D) := fun _ hx hlo =>
  asInAccCall_eval Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
    Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin _ _ (Mathri.IR.Lin.word_cons_zero .nil _) hx hlo

/-- The accurate path of `acosh_in` keeps its promise. -/
theorem acAccOK : AcInAccSpec (acInAccF Mathri.Atan.F64.CR.AccData.D D) := fun _ hx h1 =>
  acInAccCall_eval Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
    Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin _ _ (Mathri.IR.Lin.word_cons_zero .nil _) hx h1

/-- The accurate path of `atanh_in` keeps its promise. -/
theorem atAccOK : AtInAccSpec (atInAccF Mathri.Atan.F64.CR.AccData.D D) := fun _ hx hlo hhi =>
  atInAccCall_eval Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK Mathri.Log2.F64.Inst.linOK
    Mathri.Atan.F64.CR.AccData.inst Mathri.Atan.F64.CR.Inst.lin _ _ (Mathri.IR.Lin.word_cons_zero .nil _) hx hlo
    hhi

/-- `asinh_in` (axiom `Mathri.TMD.asinh_in_tmd`). -/
def asinh_in : CertifiedAsinhIn where
  fn := asInFn false W (asInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.asinh_in"
  sound := asInFn_spec false Mathri.Log2.F64.Inst.inst (asInAccCall_ir _ _) asAccOK _

/-- `acosh_in` (axiom `Mathri.TMD.acosh_in_tmd`). -/
def acosh_in : CertifiedAcoshIn where
  fn := acInFn false W (acInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.acosh_in"
  sound := acInFn_spec false Mathri.Log2.F64.Inst.inst (acInAccCall_ir _ _) acAccOK _

/-- `atanh_in` (axiom `Mathri.TMD.atanh_in_tmd`). -/
def atanh_in : CertifiedAtanhIn where
  fn := atInFn false W (atInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.atanh_in"
  sound := atInFn_spec false Mathri.Log2.F64.Inst.inst (atInAccCall_ir _ _) atAccOK _

/-! ## Without FMA -/

/-- `mathri_asinh_in` without FMA. -/
def asinh_inNoFma : CertifiedAsinhIn where
  fn := asInFn true W (asInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_asinh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.asinh_inNoFma"
  sound := asInFn_spec true Mathri.Log2.F64.Inst.inst (asInAccCall_ir _ _) asAccOK _

/-- `mathri_acosh_in` without FMA. -/
def acosh_inNoFma : CertifiedAcoshIn where
  fn := acInFn true W (acInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_acosh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.acosh_inNoFma"
  sound := acInFn_spec true Mathri.Log2.F64.Inst.inst (acInAccCall_ir _ _) acAccOK _

/-- `mathri_atanh_in` without FMA. -/
def atanh_inNoFma : CertifiedAtanhIn where
  fn := atInFn true W (atInAccCall Mathri.Atan.F64.CR.AccData.D D) "mathri_atanh_in"
  theorem_ := "Mathri.Asinh.F64.IN.Inst.atanh_inNoFma"
  sound := atInFn_spec true Mathri.Log2.F64.Inst.inst (atInAccCall_ir _ _) atAccOK _

end Mathri.Asinh.F64.IN.Inst
