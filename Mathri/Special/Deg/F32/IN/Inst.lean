/-
`mathri_sindf_in`, `mathri_cosdf_in` and `mathri_tandf_in`, the strict enclosures of the sine, cosine
and tangent of `x` degrees under the strict axioms `Mathri.TMD.{sin,cos,tan}df_in_tmd`
(`Mathri.Special.Deg.dgInFn_spec`), on the kernel of `mathri_{sin,cos,tan}df_cr`. No FMA.
-/
module

public import Mathri.Special.Deg.F32.IN.Spec
public import Mathri.Special.Deg.F32.Inst

@[expose] public section

namespace Mathri.Special.Deg.F32.IN.Inst

open Mathri.Pi Mathri.Sin Mathri.Tan Mathri.Cos Mathri.F64 Mathri.TMD Mathri.Sin.F32.CR.Gen
open Mathri.Special.Deg.F32.Inst
open Mathri.F32 (absExF absTailF endsIs hardWords inHardOK signHard endsW exEnds exNone exWordF k46 m63)

set_option maxRecDepth 100000 in
theorem half_ok : dgHalfOK W = true := by
  float_decide [dgHalfOK, dgHalves, y15, w45, pfVal, tfQ, crKerF, crKF, rndF, W]

/-- The hard cases of an axiom (positive inputs) with their lower ends, as words. -/
def exOf (hard : List (ℕ × ℕ × ℕ)) : List (BitVec 32 × BitVec 32) :=
  hard.map fun p => (BitVec.ofNat 32 p.1, BitVec.ofNat 32 p.2.1)

def sinEx : List (BitVec 32 × BitVec 32) := exOf sindfInHard
def cosEx : List (BitVec 32 × BitVec 32) := exOf cosdfInHard
def tanEx : List (BitVec 32 × BitVec 32) := exOf tandfInHard

/-- The hash of `tandf`'s exceptions (`tools/gen/common/exhash.py --list tandfInHard`). -/
def tanH : Mathri.IR.ExHash := ⟨0xa11a3f49#32, 5⟩

theorem sin_hw : hardWords sindfInHard = true := by decide +kernel
theorem cos_hw : hardWords cosdfInHard = true := by decide +kernel
theorem tan_hw : hardWords tandfInHard = true := by decide +kernel

theorem sin_ex : sinEx.all (fun p => (sindfInHard.lookup p.1.toNat).isSome) = true := by decide +kernel
theorem cos_ex : cosEx.all (fun p => (cosdfInHard.lookup p.1.toNat).isSome) = true := by decide +kernel
theorem tan_ex : tanEx.all (fun p => (tandfInHard.lookup p.1.toNat).isSome) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sin_hard : inHardOK true (dgInF W .sin sinEx) sindfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, dgInF, dgInFinF, dgInMainF, dgExactF, dgExactW, dgHalf, w15,
    wm15, dgTinyF, dgSV, dgW, dgRed, dgY, dgR, wI360, w360, wKD, w32, w45, pfExMask, pfSign, dgPos,
    crCosExF, PiFn.odd, cosTinyF, absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, F32.tailF,
    pfVal, pfIdx, tfQ, crKerF, crKF, rndF, extF, wC, W, sinEx, exOf, sindfInHard]

set_option maxRecDepth 100000 in
theorem cos_hard : inHardOK false (dgInF W .cos cosEx) cosdfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, dgInF, dgInFinF, dgInMainF, dgExactF, dgExactW, dgHalf, w15,
    wm15, dgTinyF, dgSV, dgW, dgRed, dgY, dgR, wI360, w360, wKD, w32, w45, pfExMask, pfSign, dgPos,
    crCosExF, PiFn.odd, cosTinyF, absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, F32.tailF,
    pfVal, pfIdx, tfQ, crKerF, crKF, rndF, extF, wC, W, cosEx, exOf, cosdfInHard]

set_option maxRecDepth 100000 in
theorem tan_hard : inHardOK true (dgInF W .tan tanEx) tandfInHard = true := by
  float_decide [inHardOK, signHard, endsIs, dgInF, dgInFinF, dgInMainF, dgExactF, dgExactW, dgHalf, w15,
    wm15, dgTinyF, dgSV, dgW, dgRed, dgY, dgR, wI360, w360, wKD, w32, w45, pfExMask, pfSign, dgPos,
    crCosExF, PiFn.odd, cosTinyF, absTailF, absExF, m63, k46, exWordF, exEnds, exNone, endsW, F32.tailF,
    pfVal, pfIdx, tfQ, crKerF, crKF, rndF, extF, wC, W, tanEx, exOf, tandfInHard]

def sindf_in : CertifiedDeg32In where
  which := .sin
  fn := dgInFn W .sin sinEx "mathri_sindf_in"
  theorem_ := "Mathri.Special.Deg.F32.IN.Inst.sindf_in"
  axiom_ := "Mathri.TMD.sindf_in_tmd"
  sound := dgInFn_spec ⟨ok_p0 .sin, half_ok, sindf_in_tmd, sin_hw, sin_ex, sin_hard, by decide +kernel⟩ _

def cosdf_in : CertifiedDeg32In where
  which := .cos
  fn := dgInFn W .cos cosEx "mathri_cosdf_in"
  theorem_ := "Mathri.Special.Deg.F32.IN.Inst.cosdf_in"
  axiom_ := "Mathri.TMD.cosdf_in_tmd"
  sound := dgInFn_spec ⟨ok_p0 .cos, half_ok, cosdf_in_tmd, cos_hw, cos_ex, cos_hard, by decide +kernel⟩ _

def tandf_in : CertifiedDeg32In where
  which := .tan
  fn := dgInFn W .tan tanEx "mathri_tandf_in" tanH
  theorem_ := "Mathri.Special.Deg.F32.IN.Inst.tandf_in"
  axiom_ := "Mathri.TMD.tandf_in_tmd"
  sound := dgInFn_spec ⟨ok_p0 .tan, half_ok, tandf_in_tmd, tan_hw, tan_ex, tan_hard, by decide +kernel⟩ _

end Mathri.Special.Deg.F32.IN.Inst
