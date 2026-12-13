/-
The binary32 `tan`, on the tables and the kernel of the correctly rounded `sinf`
(`Mathri.Sin.F32.CR.Gen`): `mathri_tanf_p0`, faithful in every rounding mode with no axiom
(`Mathri.Tan.F32.AnyMode`), and `mathri_tanf_cr`, correctly rounded under `Mathri.TMD.tanf_tmd`,
with its hard cases as exceptions.
-/
module

public import Mathri.Tan.F32.Fn
public import Mathri.Tan.F32.AnyMode.Spec
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Tan.F32.CR.TMD

@[expose] public section

namespace Mathri.Tan.F32.Inst

open Mathri.Sin Mathri.F64 Mathri.Sin.F32.CR.Gen

/-- The obligations of the `sinf` instance. -/
theorem inst : CRInst P W :=
  ⟨P_ok, ⟨_, W_ok⟩, Mathri.Sin.TableEncl.encl, hoc, hos⟩

/-- The hard cases of the axiom, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.tanfHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

/-- The hash of the exceptions (`tools/exhash.py --list tanfHard`). -/
def exH : Mathri.IR.ExHash := ⟨0xd7d6e077#32, 9⟩

theorem exH_ok : exH.use ex = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.tanfHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : tfHardOK W ex Mathri.TMD.tanfHard = true := by
  float_decide [tfHardOK, tfF, tfMainQ, tfQ, crExF, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF,
    cvt64F, W, ex, Mathri.TMD.tanfHard]

/-- The faithful function, in every rounding mode. -/
def p0 : CertifiedTanFull where
  fn := tfFnW W "mathri_tanf_p0"
  p := 0
  theorem_ := "Mathri.Tan.F32.Inst.p0"
  sound := tfFnW_faithful_rn inst _

/-- `mathri_tanf_p0` is faithful in every rounding mode. -/
theorem p0_any (m : Mathri.IR.Mode) : TanSpecFull (p0.fn.runM m) 0 :=
  tfFnW_faithful inst _ m

/-- The correctly rounded function. -/
def cr : CertifiedTanCR where
  fn := tfFn W ex "mathri_tanf_cr" exH
  theorem_ := "Mathri.Tan.F32.Inst.cr"
  sound := tfFn_cr inst ex _ ex_ok Mathri.TMD.tanf_tmd hard_ok

end Mathri.Tan.F32.Inst
