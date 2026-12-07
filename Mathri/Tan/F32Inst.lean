/-
The binary32 `tan`, on the tables and the kernel of the correctly rounded `sinf`
(`Mathri.Gen.MathriSinfCR`): `mathri_tanf_p0`, faithful with no axiom, and `mathri_tanf_cr`, correctly
rounded under `Mathri.TMD.tanf_tmd`, with its hard cases as exceptions.
-/
import Mathri.Tan.F32Fn
import Mathri.Gen.MathriSinfCR
import Mathri.TMD.Tanf

namespace Mathri.Tan.F32Inst

open Mathri.Sin Mathri.F64 Mathri.Gen.MathriSinfCR

/-- The obligations of the `sinf` instance. -/
theorem inst : CRInst P W :=
  ⟨P_ok, ⟨_, W_ok⟩, Mathri.Gen.SinPi128.encl, hoc, hos⟩

/-- The hard cases of the axiom, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.tanfHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.tanfHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : tfHardOK W ex Mathri.TMD.tanfHard = true := by
  float_decide [tfHardOK, tfF, tfMainQ, tfQ, crExF, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF,
    cvt64F, W, ex, Mathri.TMD.tanfHard]

/-- The faithful function. -/
def p0 : CertifiedTanFull where
  fn := tfFn W [] "mathri_tanf_p0"
  p := 0
  theorem_ := "Mathri.Tan.F32Inst.p0"
  sound := tfFn_faithful inst _

/-- The correctly rounded function. -/
def cr : CertifiedTanCR where
  fn := tfFn W ex "mathri_tanf_cr"
  theorem_ := "Mathri.Tan.F32Inst.cr"
  sound := tfFn_cr inst ex _ ex_ok Mathri.TMD.tanf_tmd hard_ok

end Mathri.Tan.F32Inst
