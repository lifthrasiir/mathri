/-
`mathri_expf_in`, the strict enclosure of `e^x` under the strict axiom `Mathri.TMD.expf_in_tmd`
(`Mathri.Exp.efInFn_spec`): the kernel of `mathri_expf_cr` (`Mathri.Exp.F32.Inst`) inside the
interval shell of `Mathri.Exp2.F32.IN.Fn`, with the axiom's hard cases as exceptions.
-/
module

public import Mathri.Exp.F32.IN.Spec
public import Mathri.Exp.F32.Inst
public import Mathri.Exp.Promise

@[expose] public section

namespace Mathri.Exp.F32.IN.Gen

open Mathri.Exp Mathri.Exp2 Mathri.F64 Mathri.Exp.F32.Inst
open Mathri.F32 (endsW exEnds exNone exWordF inExF inTailF k46 m63)

/-- The hard cases of the axiom with their ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.expfInHard.map fun p =>
    (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem ex_ok : ex.all (fun p => (Mathri.TMD.expfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/exhash.py --list expfInHard`). -/
def exH : Mathri.IR.ExHash := ⟨0x40fb6ea7#32, 6⟩

private theorem exH_ok : exH.use ex = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hard_ok : e2InHardOK wHiE32 wLoEI32 (efKerF E) ex Mathri.TMD.expfInHard = true := by
  float_decide [e2InHardOK, e2InFG, inTailF, m63, k46, inExF, exWordF, exEnds, exNone, e2TinyF, endsW, F32.tailF, efKerF, e2CoreF,
    e2PolyF, e2TabF, e2ScaleF, extF, rndF, f64w, wSH, wBias, wHiE32, wLoEI32, E,
    Mathri.Exp2.F32.Inst.W, ex, Mathri.TMD.expfInHard]

/-- The lower ends of the hard cases are positive words. -/
theorem sgn_ok : Mathri.TMD.expfInHard.all (fun p => decide (p.2.1 < 2 ^ 31)) = true := by
  decide +kernel

/-- The enclosure. -/
def certified : CertifiedExpfIn where
  fn := efInFn E ex "mathri_expf_in" exH
  theorem_ := "Mathri.Exp.F32.IN.Gen.certified"
  sound := efInFn_spec inst ex _ ex_ok Mathri.TMD.expf_in_tmd hard_ok sgn_ok

end Mathri.Exp.F32.IN.Gen
