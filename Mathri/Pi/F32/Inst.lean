/-
The binary32 `sinpi`, `cospi` and `tanpi`, on the tables and the kernel of the correctly rounded
`sinf` (`Mathri.Sin.F32.CR.Gen`): `mathri_{sin,cos,tan}pif_p0`, faithful with no axiom, and
`mathri_{sin,cos,tan}pif_cr`, correctly rounded under `Mathri.TMD.{sin,cos,tan}pif_tmd`, with their
hard cases as exceptions.
-/
import Mathri.Pi.F32.Spec
import Mathri.Sin.F32.CR.Gen

namespace Mathri.Pi.F32.Inst

open Mathri.Sin Mathri.Tan Mathri.F64 Mathri.TMD Mathri.Sin.F32.CR.Gen

/-- The obligations of the `sinf` instance. -/
theorem inst : CRInst P W :=
  ⟨P_ok, ⟨_, W_ok⟩, Mathri.Sin.TableEncl.encl, hoc, hos⟩

theorem sn : W.SN.length = 256 := by decide +kernel
theorem cs : W.CS.length = 256 := by decide +kernel

set_option maxRecDepth 100000 in
theorem zero_ok : pfZeroOK W = true := by
  float_decide [pfZeroOK, pfExact, pfVal, tfQ, crKerF, crKF, rndF, W]

theorem sin_hard_ok : pfHardOK sinpifHard = true := by
  float_decide [pfHardOK, pfExactPt, pfRed, pfIdx, extF, w128, wC, sinpifHard]

theorem cos_hard_ok : pfHardOK cospifHard = true := by
  float_decide [pfHardOK, pfExactPt, pfRed, pfIdx, extF, w128, wC, cospifHard]

theorem tan_hard_ok : pfHardOK tanpifHard = true := by
  float_decide [pfHardOK, pfExactPt, pfRed, pfIdx, extF, w128, wC, tanpifHard]

theorem ok_p0 (fn : PiFn) : PfOK P W fn [] (some 0) :=
  ⟨inst, sn, cs, zero_ok, rfl, ⟨rfl, rfl⟩⟩

/-- The faithful functions. -/
def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := pfFn W .sin (pfEx []) "mathri_sinpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.sinpif_p0"
  sound := pfFn_spec (ok_p0 .sin) _

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := pfFn W .cos (pfEx []) "mathri_cospif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.cospif_p0"
  sound := pfFn_spec (ok_p0 .cos) _

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := pfFn W .tan (pfEx []) "mathri_tanpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.tanpif_p0"
  sound := pfFn_spec (ok_p0 .tan) _

/-- The correctly rounded functions. -/
def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := pfFn W .sin (pfEx sinpifHard) "mathri_sinpif_cr"
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.sinpif_cr"
  axiom_ := some "Mathri.TMD.sinpif_tmd"
  sound := pfFn_spec (fn := .sin) (p := none) ⟨inst, sn, cs, zero_ok, sin_hard_ok, sinpif_tmd⟩ _

def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := pfFn W .cos (pfEx cospifHard) "mathri_cospif_cr"
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.cospif_cr"
  axiom_ := some "Mathri.TMD.cospif_tmd"
  sound := pfFn_spec (fn := .cos) (p := none) ⟨inst, sn, cs, zero_ok, cos_hard_ok, cospif_tmd⟩ _

def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := pfFn W .tan (pfEx tanpifHard) "mathri_tanpif_cr"
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.tanpif_cr"
  axiom_ := some "Mathri.TMD.tanpif_tmd"
  sound := pfFn_spec (fn := .tan) (p := none) ⟨inst, sn, cs, zero_ok, tan_hard_ok, tanpif_tmd⟩ _

end Mathri.Pi.F32.Inst
