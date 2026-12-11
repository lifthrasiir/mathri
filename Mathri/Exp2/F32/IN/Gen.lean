/-
`mathri_exp2f_in`, the enclosure of `2^x` under the punctured axiom `Mathri.TMD.exp2f_in_tmd`
(`Mathri.Exp2.e2InFn_spec`): the kernel of `mathri_exp2f_cr` (`Mathri.Exp2.F32.Inst`) inside the
interval shell of `Mathri.Exp2.F32.IN.Fn`, with the axiom's hard cases as exceptions.
-/
import Mathri.Exp2.F32.IN.Spec
import Mathri.Exp2.F32.Inst
import Mathri.Exp2.Promise

namespace Mathri.Exp2.F32.IN.Gen

open Mathri.Exp2 Mathri.F64 Mathri.Exp2.F32.Inst

/-- The hard cases of the axiom with their ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.exp2fInHard.map fun p =>
    (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.exp2fInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : e2InHardOK wHi32 wLoI32 (e2KerF W) ex Mathri.TMD.exp2fInHard = true := by
  float_decide [e2InHardOK, e2InFG, inTailF, m63, k46, e2InExF, exWordF, exEnds, exNone, e2TinyF, endsW, Mathri.F32.tailF, e2KerF, e2CoreF,
    e2PolyF, e2TabF, e2ScaleF, extF, rndF, f64w, wSH, wBias, wHi32, wLoI32, W, ex,
    Mathri.TMD.exp2fInHard]

/-- The enclosure. -/
def certified : CertifiedExp2fIn where
  fn := e2InFn W ex "mathri_exp2f_in"
  theorem_ := "Mathri.Exp2.F32.IN.Gen.certified"
  sound := e2InFn_spec inst ex _ ex_ok Mathri.TMD.exp2f_in_tmd hard_ok

end Mathri.Exp2.F32.IN.Gen
