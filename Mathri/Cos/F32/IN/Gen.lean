/-
`mathri_cosf_in`, the strict enclosure of `cos x` under the strict axiom `Mathri.TMD.cosf_in_tmd`
(`Mathri.Cos.cosInFn_spec`): the kernel of `mathri_cosf_cr` (`Mathri.Cos.F32.CR.Gen`) inside the
interval shell of `Mathri.Sin.F32.IN.Fn`, with the axiom's hard cases as exceptions.
-/
module

public import Mathri.Cos.F32.IN.Spec
public import Mathri.Sin.F32.CR.Gen
import Mathri.IR.ExHashNodup

@[expose] public section

namespace Mathri.Cos.F32.IN.Gen

open Mathri.Sin Mathri.Cos Mathri.F64 Mathri.Sin.F32.CR.Gen
open Mathri.F32 (absExF absInHardOK absInShell absTailF endsIs hardWords inHardOK signHard)
open Mathri.F32 (endsW exEnds exNone exWordF inExF k46 m63)

/-- The hard cases of the axiom (positive inputs) with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.cosfInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem hw_ok : hardWords Mathri.TMD.cosfInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.cosfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/gen/common/exhash.py --list cosfInHard`). -/
def exH : Mathri.IR.ExHash := ⟨0xd23c1e2b#32, 9⟩

private theorem exH_ok : exH.use ex = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem hard_ok : absInHardOK false cosTinyF (crCosVF W) ex Mathri.TMD.cosfInHard = true := by
  float_decide [absInHardOK, inHardOK, signHard, endsIs, absInShell, absTailF, absExF, m63, k46, inExF, exWordF, exEnds, exNone, endsW,
    cosTinyF, F32.tailF, crCosVF, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF, cvt64F, W,
    ex, Mathri.TMD.cosfInHard]

/-- The enclosure. -/
def certified : CertifiedCosfIn where
  fn := cosInFn W ex "mathri_cosf_in" exH
  theorem_ := "Mathri.Cos.F32.IN.Gen.certified"
  sound := cosInFn_spec P_ok W_ok Mathri.Sin.TableEncl.encl hoc hos ex _ hw_ok ex_ok
    Mathri.TMD.cosf_in_tmd hard_ok

end Mathri.Cos.F32.IN.Gen
