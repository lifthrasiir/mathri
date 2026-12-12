/-
`mathri_sinf_in`, the strict enclosure of `sin x` under the strict axiom `Mathri.TMD.sinf_in_tmd`
(`Mathri.Sin.sinInFn_spec`): the kernel of `mathri_sinf_cr` (`Mathri.Sin.F32.CR.Gen`) inside the
interval shell of `Mathri.Sin.F32.IN.Fn`, with the axiom's hard cases as exceptions.
-/
import Mathri.Sin.F32.IN.Spec
import Mathri.Sin.F32.CR.Gen

namespace Mathri.Sin.F32.IN.Gen

open Mathri.Sin Mathri.Exp2 Mathri.F64 Mathri.Sin.F32.CR.Gen

/-- The hard cases of the axiom (positive inputs) with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.sinfInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem hw_ok : hardWords Mathri.TMD.sinfInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.sinfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/exhash.py --list sinfInHard`). -/
def exH : Mathri.IR.ExHash := ⟨0x5bcfd815#32, 8⟩

theorem exH_ok : exH.use ex = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem hard_ok : trigInHardOK true sinTinyF (crSinVF W) ex Mathri.TMD.sinfInHard = true := by
  float_decide [trigInHardOK, inHardOK, signHard, endsIs, trigInShell, trigTailF, trigExF, m63, k46, e2InExF, exWordF, exEnds, exNone, endsW,
    sinTinyF, Mathri.F32.tailF, crSinVF, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF, cvt64F, W,
    ex, Mathri.TMD.sinfInHard]

/-- The enclosure. -/
def certified : CertifiedSinfIn where
  fn := sinInFn W ex "mathri_sinf_in" exH
  theorem_ := "Mathri.Sin.F32.IN.Gen.certified"
  sound := sinInFn_spec P_ok W_ok Mathri.Sin.TableEncl.encl hoc hos ex _ hw_ok ex_ok
    Mathri.TMD.sinf_in_tmd hard_ok

end Mathri.Sin.F32.IN.Gen
