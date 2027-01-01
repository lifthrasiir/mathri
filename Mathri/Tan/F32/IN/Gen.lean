/-
`mathri_tanf_in`, the strict enclosure of `tan x` under the strict axiom `Mathri.TMD.tanf_in_tmd`
(`Mathri.Tan.tanInFn_spec`): the binary64 quotient of `mathri_tanf_cr` (`Mathri.Tan.F32.Inst`) inside
the interval shell of `Mathri.Sin.F32.IN.Fn`, with the axiom's hard cases as exceptions.
-/
module

public import Mathri.Tan.F32.IN.Spec
public import Mathri.Tan.F32.Inst
import Mathri.IR.ExHashNodup

@[expose] public section

namespace Mathri.Tan.F32.IN.Gen

open FloatLib.Floats Mathri.Sin Mathri.Tan Mathri.F64 Mathri.Sin.F32.CR.Gen
open Mathri.F32 (absExF absInHardOK absInShell absTailF endsIs hardWords inHardOK signHard
  tinyAboveF)
open Mathri.F32 (endsW exEnds exNone exWordF inExF k46 m63)

/-- The hard cases of the axiom (positive inputs) with their lower ends, as words. -/
def ex : List (BitVec 32 × BitVec 32) :=
  Mathri.TMD.tanfInHard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

theorem hw_ok : hardWords Mathri.TMD.tanfInHard = true := by decide +kernel

theorem ex_ok : ex.all (fun p => (Mathri.TMD.tanfInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

/-- The hash of the exceptions (`tools/gen/common/exhash.py --list tanfInHard`). -/
def exH : Mathri.IR.ExHash := ⟨0x00a28453#32, 9⟩

private theorem exH_ok : exH.use ex = true :=
  Mathri.IR.ExHash.use_of_nodup (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem hard_ok : absInHardOK true tinyAboveF
    (fun x => tfMainQ W x (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) ex
    Mathri.TMD.tanfInHard = true := by
  float_decide [absInHardOK, inHardOK, signHard, endsIs, absInShell, absTailF, absExF, m63, k46, inExF, exWordF, exEnds, exNone, endsW,
    tinyAboveF, F32.tailF, tfMainQ, tfQ, crKerF, crKF, crRedF, crPHF, crPHW, extF, rndF, cvt64F,
    W, ex, Mathri.TMD.tanfInHard]

/-- The enclosure. -/
def certified : CertifiedTanfIn where
  fn := tanInFn W ex "mathri_tanf_in" exH
  theorem_ := "Mathri.Tan.F32.IN.Gen.certified"
  sound := tanInFn_spec Mathri.Tan.F32.Inst.inst ex _ hw_ok ex_ok Mathri.TMD.tanf_in_tmd hard_ok

end Mathri.Tan.F32.IN.Gen
