/-
`mathri_cosf_cr`: the correctly rounded binary32 `cos` on every input (`p = -1`), from the
explicit axiom `Mathri.TMD.cosf_tmd`. The table, the kernel and the reductions are those of
`mathri_sinf_cr` (`Mathri.Gen.MathriSinfCR`); only the exceptions differ: the one hard case of
`Mathri.TMD.cosfHard` that the program rounds the wrong way.
-/
import Mathri.Cos.F32CR
import Mathri.Gen.MathriSinfCR

namespace Mathri.Gen.MathriCosfCR

open Mathri.Sin Mathri.Cos Mathri.F64

/-- The words of `mathri_sinf_cr` with the exceptions of `cos`. -/
def W : CRWords := { MathriSinfCR.W with ex := [(0x7908cd73#32, 0x3f798bb5#32)] }

set_option maxHeartbeats 4000000 in
theorem W_ok : W.ok MathriSinfCR.P Mathri.TMD.cosfHard = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : crCosHardOK W Mathri.TMD.cosfHard = true := by
  float_decide [crCosHardOK, crCosF, crCosMainF, crCosExF, crKerF, crKF, crRedF, crPHF, crPHW, extF,
    rndF, cvt64F, W, MathriSinfCR.W, Mathri.TMD.cosfHard]

/-- The certified function. -/
def certified : CertifiedCosCR where
  fn := crCosFn W "mathri_cosf_cr"
  theorem_ := "Mathri.Gen.MathriCosfCR.certified"
  sound := crCosFn_spec MathriSinfCR.P W "mathri_cosf_cr" MathriSinfCR.P_ok W_ok
    Mathri.Gen.SinPi128.encl MathriSinfCR.hoc MathriSinfCR.hos Mathri.TMD.cosf_tmd hard_ok

end Mathri.Gen.MathriCosfCR
