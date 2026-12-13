/-
`mathri_logf_in`, the strict enclosure of `log x` under the strict axiom `Mathri.TMD.logf_in_tmd`
(`Mathri.Log.lfInFn_spec`): the kernel of `mathri_logf_cr` (`Mathri.Log.F32.Inst`) inside the
interval shell of `Mathri.Log2.F32.IN.Fn`, with the axiom's inexact hard cases as exceptions.
-/
module

public import Mathri.Log.F32.IN.Spec
public import Mathri.Log.F32.Inst
public import Mathri.Log.Promise

@[expose] public section

namespace Mathri.Log.F32.IN.Gen

open Mathri.Log2 Mathri.Exp2 Mathri.F64 Mathri.Log.F32.Inst
open Mathri.F32 (endsW exEnds exNone exWordF inExF inTailF k46 m63)

/-- The inexact hard cases of the axiom with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  (Mathri.TMD.logfInHard.filter fun p => p.2.1 != p.2.2).map fun p =>
    (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.logfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/exhash.py --list logfInHard`). -/
def exH : Mathri.IR.ExHash := ⟨0x4fd67027#32, 5⟩

private theorem exH_ok : exH.use ex = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : l2InHardOK (lfKerF W) ex Mathri.TMD.logfInHard = true := by
  float_decide [l2InHardOK, l2InShell, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, endsW, F32.tailF, lfKerF, l2KerF, l2KerG, wLn2, Mathri.Log2.F32.Inst.W, l2PolyTail, l2PolyF,
    l2Tab, extF, rndF, cvt64F, F64.f64w, wAdd, w1024, wOne, W, ex, Mathri.TMD.logfInHard]

set_option maxRecDepth 100000 in
/-- At `1` the program returns `[+0, +0]`. -/
theorem one_ok : l2InHardOK (lfKerF W) ex [(0x3f800000, 0, 0)] = true := by
  float_decide [l2InHardOK, l2InShell, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, endsW, F32.tailF, lfKerF, l2KerF, l2KerG, wLn2, Mathri.Log2.F32.Inst.W, l2PolyTail, l2PolyF,
    l2Tab, extF, rndF, cvt64F, F64.f64w, wAdd, w1024, wOne, W, ex, Mathri.TMD.logfInHard]

/-- The enclosure. -/
def certified : CertifiedLogfIn where
  fn := lfInFn W ex "mathri_logf_in" exH
  theorem_ := "Mathri.Log.F32.IN.Gen.certified"
  sound := lfInFn_spec Mathri.Log2.F32.Inst.inst ex _ ex_ok Mathri.TMD.logf_in_tmd hard_ok one_ok

end Mathri.Log.F32.IN.Gen
