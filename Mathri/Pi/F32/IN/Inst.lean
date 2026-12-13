/-
`mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in`, the strict enclosures of `sin(πx)`,
`cos(πx)` and `tan(πx)` under the strict axioms `Mathri.TMD.{sin,cos,tan}pif_in_tmd`
(`Mathri.Pi.pfInFn_spec`): the kernel of `mathri_{sin,cos,tan}pif_cr` (`Mathri.Pi.F32.Inst`) inside
the interval program of `Mathri.Pi.F32.IN.Fn`, with the axioms' hard cases as exceptions.
-/
module

public import Mathri.Pi.F32.IN.Spec
public import Mathri.Pi.F32.Inst

@[expose] public section

namespace Mathri.Pi.F32.IN.Inst

open Mathri.Sin Mathri.Tan Mathri.Cos Mathri.Exp2 Mathri.F64 Mathri.TMD Mathri.Pi
open Mathri.F32 (absExF absTailF endsIs hardWords inHardOK signHard)
open Mathri.F32 (endsW exEnds exNone exWordF k46 m63)
open Mathri.Sin.F32.CR.Gen Mathri.Pi.F32.Inst

/-- The hard cases of an axiom (positive inputs) with their lower ends, as words. -/
def exOf (hard : List (ℕ × ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

def sinEx : List (BitVec 32 × BitVec 32) := exOf sinpifInHard
def cosEx : List (BitVec 32 × BitVec 32) := exOf cospifInHard
def tanEx : List (BitVec 32 × BitVec 32) := exOf tanpifInHard

theorem sin_hw : hardWords sinpifInHard = true := by decide +kernel
theorem cos_hw : hardWords cospifInHard = true := by decide +kernel
theorem tan_hw : hardWords tanpifInHard = true := by decide +kernel

theorem sin_ex : sinEx.all (fun p => (sinpifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel
theorem cos_ex : cosEx.all (fun p => (cospifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel
theorem tan_ex : tanEx.all (fun p => (tanpifInHard.lookup p.1.toNat).isSome) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sin_hard : inHardOK true (pfInF W .sin sinEx) sinpifInHard = true := by
  float_decide [inHardOK, signHard, endsIs, pfInF, pfInSmallF, pfInMainF, pfExactF, pfExMask,
    pfSVF, pfSign, pfPos, crCosExF, pfBig, PiFn.odd, absTailF, absExF, m63, k46, exWordF, exEnds,
    exNone, endsW, F32.tailF, pfVal, pfRed, pfIdx, tfQ, crKerF, crKF, rndF, extF, w128, wC, W,
    sinEx, exOf, sinpifInHard]

set_option maxRecDepth 100000 in
theorem cos_hard : inHardOK false (pfInF W .cos cosEx) cospifInHard = true := by
  float_decide [inHardOK, signHard, endsIs, pfInF, pfInSmallF, pfInMainF, pfExactF, pfExMask,
    pfSVF, pfSign, pfPos, crCosExF, pfBig, PiFn.odd, cosTinyF, absTailF, absExF, m63, k46, exWordF,
    exEnds, exNone, endsW, F32.tailF, pfVal, pfRed, pfIdx, tfQ, crKerF, crKF, rndF, extF, w128,
    wC, W, cosEx, exOf, cospifInHard]

set_option maxRecDepth 100000 in
theorem tan_hard : inHardOK true (pfInF W .tan tanEx) tanpifInHard = true := by
  float_decide [inHardOK, signHard, endsIs, pfInF, pfInSmallF, pfInMainF, pfExactF, pfExMask,
    pfSVF, pfSign, pfPos, crCosExF, pfBig, PiFn.odd, absTailF, absExF, m63, k46, exWordF, exEnds,
    exNone, endsW, F32.tailF, pfVal, pfRed, pfIdx, tfQ, crKerF, crKF, rndF, extF, w128, wC, W,
    tanEx, exOf, tanpifInHard]

set_option maxRecDepth 100000

/-- The interval functions. -/
def sinpif_in : CertifiedPi32In where
  which := .sin
  fn := pfInFn W .sin sinEx "mathri_sinpif_in"
  theorem_ := "Mathri.Pi.F32.IN.Inst.sinpif_in"
  axiom_ := "Mathri.TMD.sinpif_in_tmd"
  sound := pfInFn_spec ⟨ok_p0 .sin, sinpif_in_tmd, sin_hw, sin_ex, sin_hard⟩ _

def cospif_in : CertifiedPi32In where
  which := .cos
  fn := pfInFn W .cos cosEx "mathri_cospif_in"
  theorem_ := "Mathri.Pi.F32.IN.Inst.cospif_in"
  axiom_ := "Mathri.TMD.cospif_in_tmd"
  sound := pfInFn_spec ⟨ok_p0 .cos, cospif_in_tmd, cos_hw, cos_ex, cos_hard⟩ _

def tanpif_in : CertifiedPi32In where
  which := .tan
  fn := pfInFn W .tan tanEx "mathri_tanpif_in"
  theorem_ := "Mathri.Pi.F32.IN.Inst.tanpif_in"
  axiom_ := "Mathri.TMD.tanpif_in_tmd"
  sound := pfInFn_spec ⟨ok_p0 .tan, tanpif_in_tmd, tan_hw, tan_ex, tan_hard⟩ _

end Mathri.Pi.F32.IN.Inst
