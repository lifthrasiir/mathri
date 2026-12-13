/-
`mathri_exp2f_in`, the strict enclosure of `2^x` under the strict axiom `Mathri.TMD.exp2f_in_tmd`
(`Mathri.Exp2.e2InFn_spec`): the kernel of `mathri_exp2f_cr` (`Mathri.Exp2.F32.Inst`) inside the
interval shell of `Mathri.Exp2.F32.IN.Fn`, with the axiom's inexact hard cases as exceptions (at
the integers, where `2^x` is a binary32, the kernel's value is exact).
-/
module

public import Mathri.Exp2.F32.IN.Spec
public import Mathri.Exp2.F32.Inst
public import Mathri.Exp2.Promise

@[expose] public section

namespace Mathri.Exp2.F32.IN.Gen

open Mathri.Exp2 Mathri.F64 Mathri.Exp2.F32.Inst
open Mathri.F32 (endsW exEnds exNone exWordF inExF inTailF k46 m63)

/-- The inexact hard cases of the axiom with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  (Mathri.TMD.exp2fInHard.filter fun p => p.2.1 != p.2.2).map fun p =>
    (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.exp2fInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : e2InHardOK wHi32 wLoI32 (e2KerF W) ex Mathri.TMD.exp2fInHard = true := by
  float_decide [e2InHardOK, e2InFG, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, e2TinyF, endsW, F32.tailF, e2KerF, e2CoreF,
    e2PolyF, e2TabF, e2ScaleF, extF, rndF, f64w, wSH, wBias, wHi32, wLoI32, W, ex,
    Mathri.TMD.exp2fInHard]

/-- The lower ends of the hard cases are positive words. -/
theorem sgn_ok : Mathri.TMD.exp2fInHard.all (fun p => decide (p.2.1 < 2 ^ 31)) = true := by
  decide +kernel

/-- The enclosure. -/
def certified : CertifiedExp2fIn where
  fn := e2InFn W ex "mathri_exp2f_in"
  theorem_ := "Mathri.Exp2.F32.IN.Gen.certified"
  sound := e2InFn_spec inst ex _ ex_ok Mathri.TMD.exp2f_in_tmd hard_ok sgn_ok

end Mathri.Exp2.F32.IN.Gen
