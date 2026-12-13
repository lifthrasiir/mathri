/-
`mathri_cosf_cr`: the correctly rounded binary32 `cos` on every input (`p = -1`), from the
explicit axiom `Mathri.TMD.cosf_tmd`. The table, the kernel and the reductions are those of
`mathri_sinf_cr` (`Mathri.Sin.F32.CR.Gen`); only the exceptions differ: the one hard case of
`Mathri.TMD.cosfHard` that the program rounds the wrong way.
-/
module

public import Mathri.Cos.F32.CR.Fn
public import Mathri.Sin.F32.CR.Gen

@[expose] public section

namespace Mathri.Cos.F32.CR.Gen

open Mathri.Sin Mathri.Cos Mathri.F64

/-- The words of `mathri_sinf_cr` with the exceptions of `cos`. -/
def W : CRWords := { Mathri.Sin.F32.CR.Gen.W with ex := [(0x7908cd73#32, 0x3f798bb5#32)] }

set_option maxHeartbeats 4000000 in
theorem W_ok : W.ok Mathri.Sin.F32.CR.Gen.P Mathri.TMD.cosfHard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : crCosHardOK W Mathri.TMD.cosfHard = true := by
  float_decide [crCosHardOK, crCosF, crCosMainF, crCosExF, crKerF, crKF, crRedF, crPHF, crPHW, extF,
    rndF, cvt64F, W, Mathri.Sin.F32.CR.Gen.W, Mathri.TMD.cosfHard]

/-- The certified function. -/
def certified : CertifiedCosCR where
  fn := crCosFn W "mathri_cosf_cr"
  theorem_ := "Mathri.Cos.F32.CR.Gen.certified"
  sound := crCosFn_spec Mathri.Sin.F32.CR.Gen.P W "mathri_cosf_cr" Mathri.Sin.F32.CR.Gen.P_ok W_ok
    Mathri.Sin.TableEncl.encl Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos Mathri.TMD.cosf_tmd hard_ok

end Mathri.Cos.F32.CR.Gen
