/-
`mathri_log2f_in`, the strict enclosure of `log2 x` under the strict axiom
`Mathri.TMD.log2f_in_tmd` (`Mathri.Log2.l2InFn_spec`): the kernel of `mathri_log2f_cr`
(`Mathri.Log2.F32.Inst`) inside the interval shell of `Mathri.Log2.F32.IN.Fn`. The axiom lists only
the powers of two, whose `log2` the kernel computes exactly: no exceptions.
-/
module

public import Mathri.Log2.F32.IN.Spec
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.Promise

@[expose] public section

namespace Mathri.Log2.F32.IN.Gen

open Mathri.Log2 Mathri.Exp2 Mathri.F64 Mathri.Log2.F32.Inst
open Mathri.F32 (endsW exEnds exNone exWordF inExF inTailF k46 m63)

/-- The inexact hard cases of the axiom with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  (Mathri.TMD.log2fInHard.filter fun p => p.2.1 != p.2.2).map fun p =>
    (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.log2fInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : l2InHardOK (l2KerF W) ex Mathri.TMD.log2fInHard = true := by
  float_decide [l2InHardOK, l2InShell, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, endsW, F32.tailF, l2KerF, l2KerG, l2PolyTail, l2PolyF,
    l2Tab, extF, rndF, cvt64F, f64w, wAdd, w1024, wOne, W, ex, Mathri.TMD.log2fInHard]

set_option maxRecDepth 100000 in
/-- At `1` the program returns `[+0, +0]`. -/
theorem one_ok : l2InHardOK (l2KerF W) ex [(0x3f800000, 0, 0)] = true := by
  float_decide [l2InHardOK, l2InShell, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, endsW, F32.tailF, l2KerF, l2KerG, l2PolyTail, l2PolyF,
    l2Tab, extF, rndF, cvt64F, f64w, wAdd, w1024, wOne, W, ex, Mathri.TMD.log2fInHard]

/-- The enclosure. -/
def certified : CertifiedLog2fIn where
  fn := l2InFn W ex "mathri_log2f_in"
  theorem_ := "Mathri.Log2.F32.IN.Gen.certified"
  sound := l2InFn_spec inst ex _ ex_ok Mathri.TMD.log2f_in_tmd hard_ok one_ok

end Mathri.Log2.F32.IN.Gen
