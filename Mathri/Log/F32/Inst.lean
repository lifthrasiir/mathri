/-
The binary32 `log` (`Mathri.Log.F32.Fn`): `mathri_logf_p0`, faithful with no axiom, and
`mathri_logf_cr`, correctly rounded under `Mathri.TMD.logf_tmd`, with its 27 hard cases as
exceptions.
The kernel is the binary32 `log2`'s, with its checked coefficients and tables
(`Mathri.Log2.F32.Inst`).
-/
import Mathri.Log.F32.Spec
import Mathri.Log2.F32.Inst

namespace Mathri.Log.F32.Inst

open Mathri.Log Mathri.Log2 Mathri.F64

/-- The words of `log2f`. -/
abbrev W : L2Words := Mathri.Log2.F32.Inst.W

/-- The hard cases of the axiom, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.logfHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.logfHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : lfHardOK W ex Mathri.TMD.logfHard = true := by
  float_decide [lfHardOK, l2Shell, Mathri.Exp2.e2ExF, lfKerF, l2KerF, l2PolyF, l2Tab, extF, rndF,
    cvt64F, f64w, wAdd, w1024, wOne, wLn2, W, Mathri.Log2.F32.Inst.W, ex, Mathri.TMD.logfHard]

/-- The faithful function. -/
def p0 : CertifiedLogf where
  fn := lfFn W [] "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.Inst.p0"
  sound := lfFn_faithful Mathri.Log2.F32.Inst.inst _

/-- The correctly rounded function. -/
def cr : CertifiedLogfCR where
  fn := lfFn W ex "mathri_logf_cr"
  theorem_ := "Mathri.Log.F32.Inst.cr"
  sound := lfFn_cr Mathri.Log2.F32.Inst.inst ex _ ex_ok Mathri.TMD.logf_tmd hard_ok

end Mathri.Log.F32.Inst
