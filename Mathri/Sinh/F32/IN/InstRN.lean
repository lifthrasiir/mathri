/-
The round-to-nearest halves of `mathri_sinhf_in` and `mathri_coshf_in` (`Mathri.Sinh.F32.IN.Inst`,
by `Mathri.F32.dualInFn`), the strict enclosures of `sinh x` and `cosh x` in round-to-nearest
under the strict axioms of `Mathri.Sinh.F32.IN.TMD` (`Mathri.Sinh.sinhInFn_spec`,
`coshInFn_spec`): the binary64 kernels of
`mathri_<f>f_cr` (`Mathri.Sinh.F32.Inst`) inside the interval shell of `Mathri.Sin.F32.IN.Fn`, with
the axioms' hard cases as exceptions.
-/
module

public import Mathri.Sinh.F32.IN.Spec
public import Mathri.Sinh.F32.Inst
public import Mathri.Atan.F32.IN.Inst
import Mathri.IR.ExHashNodup

@[expose] public section

namespace Mathri.Sinh.F32.IN.InstRN

open FloatLib.Floats Mathri.Sin Mathri.Tan Mathri.Sinh Mathri.Exp Mathri.Exp2 Mathri.F64
open Mathri.F32 (absExF absInShell absTailF endsIs hardWords inHardOK signHard tinyAboveF
  tinyBelowF)
open Mathri.F32 (endsW exEnds exNone exWordF k46 m63)
open Mathri.F32 (ofW wordOf)
open Mathri.Sinh.F32.Inst
open Mathri.Atan (signedKerF)
open Mathri.Atan.F32.IN.Inst (exIn)

set_option maxRecDepth 100000

/-! ## `sinhf_in` -/

def sinhEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.sinhfInHard

theorem sinh_hw : hardWords Mathri.TMD.sinhfInHard = true := by decide +kernel

theorem sinh_ex : sinhEx.all (fun p => (Mathri.TMD.sinhfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem sinh_hard : inHardOK true (sinhInF S sinhEx) Mathri.TMD.sinhfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, sinhInG, bigF, signedKerF, wordOf, absInShell,
    absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, tinyAboveF, F32.tailF,
    sinhKerF, shEP, shEN, w32, shPolyF, efKerF, e2CoreF, e2PolyF, e2TabF, e2ScaleF, wSH, wBias,
    wHalf, ofW, extF, rndF, f64w, S, Mathri.Exp.F32.Inst.E, Mathri.Exp2.F32.Inst.W, sinhEx, exIn,
    Mathri.TMD.sinhfInHard]

/-- The hash of the exceptions (`tools/gen/common/exhash.py --list sinhfInHard`). -/
def sinhH : Mathri.IR.ExHash := ⟨0x17ea3977#32, 4⟩

private theorem sinhH_ok : sinhH.use sinhEx = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

/-- The enclosure of `sinh x`. -/
def sinhf_in : CertifiedSinhfIn where
  fn := sinhInFn S sinhEx "mathri_sinhf_in" sinhH
  theorem_ := "Mathri.Sinh.F32.IN.InstRN.sinhf_in"
  sound := sinhInFn_spec inst sinhEx _ sinh_hw sinh_ex Mathri.TMD.sinhf_in_tmd sinh_hard

/-! ## `coshf_in` -/

def coshEx : List (BitVec 32 × BitVec 32) := exIn Mathri.TMD.coshfInHard

theorem cosh_hw : hardWords Mathri.TMD.coshfInHard = true := by decide +kernel

theorem cosh_ex : coshEx.all (fun p => (Mathri.TMD.coshfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

theorem cosh_hard : inHardOK false (coshInF S coshEx) Mathri.TMD.coshfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, coshInG, bigEvenF, absKerF, wordOf, absInShell,
    absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, coshTinyF, F32.tailF,
    coshKerF, shEP, shEN, w32, efKerF, e2CoreF, e2PolyF, e2TabF, e2ScaleF, wSH, wBias, wHalf, ofW,
    extF, rndF, f64w, S, Mathri.Exp.F32.Inst.E, Mathri.Exp2.F32.Inst.W, coshEx, exIn,
    Mathri.TMD.coshfInHard]

/-- The enclosure of `cosh x`. -/
def coshf_in : CertifiedCoshfIn where
  fn := coshInFn S coshEx "mathri_coshf_in"
  theorem_ := "Mathri.Sinh.F32.IN.InstRN.coshf_in"
  sound := coshInFn_spec inst.exp coshEx _ cosh_hw cosh_ex Mathri.TMD.coshf_in_tmd cosh_hard

end Mathri.Sinh.F32.IN.InstRN
