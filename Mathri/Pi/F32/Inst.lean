/-
The binary32 `sinpi`, `cospi` and `tanpi`, on the tables and the kernel of the correctly rounded
`sinf` (`Mathri.Sin.F32.CR.Gen`): `mathri_{sin,cos,tan}pif_p0`, faithful in every rounding mode
with no axiom (`Mathri.Pi.F32.AnyMode`), and
`mathri_{sin,cos,tan}pif_cr`, correctly rounded under `Mathri.TMD.{sin,cos,tan}pif_tmd`, with their
hard cases as exceptions.

And in binary32 arithmetic on the polynomial kernels of `Mathri.Pi.F32.PolyCert`
(`Mathri.Pi.F32.PolyFn`): `mathri_{sin,cos}pif_p1` and `mathri_tanpif_p3`.
-/
module

public import Mathri.Pi.F32.Spec
public import Mathri.Pi.F32.AnyMode.Spec
public import Mathri.Sin.F32.CR.Gen
public import Mathri.Pi.F32.PolyCert

@[expose] public section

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

/-- The obligations of the round-to-nearest faithful program (`Mathri.Pi.pfFn`), which the
interval versions (`Mathri.Pi.F32.IN.Inst`) build on. -/
theorem ok_p0 (fn : PiFn) : PfOK P W fn [] (some 0) :=
  ⟨inst, sn, cs, zero_ok, rfl, ⟨rfl, rfl⟩⟩

/-! The positive path at the exact points, in each mode (checked in parallel). -/

set_option maxRecDepth 100000 in
private theorem zero_ok_rn : pfZeroOKM1 .nearest W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

set_option maxRecDepth 100000 in
private theorem zero_ok_na : pfZeroOKM1 .nearestAway W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

set_option maxRecDepth 100000 in
private theorem zero_ok_rz : pfZeroOKM1 .towardZero W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

set_option maxRecDepth 100000 in
private theorem zero_ok_ru : pfZeroOKM1 .up W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

set_option maxRecDepth 100000 in
private theorem zero_ok_rd : pfZeroOKM1 .down W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

set_option maxRecDepth 100000 in
private theorem zero_ok_ra : pfZeroOKM1 .away W = true := by
  float_decide [pfZeroOKM1, pfExact, pfValM, pfClean, pfKerM, pfKFM, pfRndF, pfRndInf, F32.rndWF, W]

theorem zero_okM : pfZeroOKM W := fun m => by
  cases m
  · exact zero_ok_rn
  · exact zero_ok_na
  · exact zero_ok_rz
  · exact zero_ok_ru
  · exact zero_ok_rd
  · exact zero_ok_ra

/-- The hashes of the exceptions (`tools/exhash.py --list sinpifHard`, and so on). -/
def sinH : Mathri.IR.ExHash := ⟨0x995975b5#32, 3⟩
def cosH : Mathri.IR.ExHash := ⟨0xf53f8385#32, 4⟩
def tanH : Mathri.IR.ExHash := ⟨0xc94bdd21#32, 5⟩

private theorem sinH_ok : sinH.use (pfEx sinpifHard) = true := by decide +kernel
private theorem cosH_ok : cosH.use (pfEx cospifHard) = true := by decide +kernel
private theorem tanH_ok : tanH.use (pfEx tanpifHard) = true := by decide +kernel

/-- The faithful functions, the same in every rounding mode. -/
def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := pfFnW W .sin "mathri_sinpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.sinpif_p0"
  sound := pfFnW_spec_rn inst sn cs zero_okM .sin _

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := pfFnW W .cos "mathri_cospif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.cospif_p0"
  sound := pfFnW_spec_rn inst sn cs zero_okM .cos _

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := pfFnW W .tan "mathri_tanpif_p0"
  p := some 0
  theorem_ := "Mathri.Pi.F32.Inst.tanpif_p0"
  sound := pfFnW_spec_rn inst sn cs zero_okM .tan _

/-- **`mathri_sinpif_p0` is faithful in every rounding mode.** -/
theorem sinpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .sin (sinpif_p0.fn.runM m) (some 0) :=
  pfFnW_spec m inst sn cs zero_okM .sin _

/-- **`mathri_cospif_p0` is faithful in every rounding mode.** -/
theorem cospif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .cos (cospif_p0.fn.runM m) (some 0) :=
  pfFnW_spec m inst sn cs zero_okM .cos _

/-- **`mathri_tanpif_p0` is faithful in every rounding mode.** -/
theorem tanpif_p0_any (m : Mathri.IR.Mode) : PiSpec32 .tan (tanpif_p0.fn.runM m) (some 0) :=
  pfFnW_spec m inst sn cs zero_okM .tan _

/-- The correctly rounded functions. -/
def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := pfFn W .sin (pfEx sinpifHard) "mathri_sinpif_cr" sinH
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.sinpif_cr"
  axiom_ := some "Mathri.TMD.sinpif_tmd"
  sound := pfFn_spec (fn := .sin) (p := none) ⟨inst, sn, cs, zero_ok, sin_hard_ok, sinpif_tmd⟩ _

def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := pfFn W .cos (pfEx cospifHard) "mathri_cospif_cr" cosH
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.cospif_cr"
  axiom_ := some "Mathri.TMD.cospif_tmd"
  sound := pfFn_spec (fn := .cos) (p := none) ⟨inst, sn, cs, zero_ok, cos_hard_ok, cospif_tmd⟩ _

def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := pfFn W .tan (pfEx tanpifHard) "mathri_tanpif_cr" tanH
  p := none
  theorem_ := "Mathri.Pi.F32.Inst.tanpif_cr"
  axiom_ := some "Mathri.TMD.tanpif_tmd"
  sound := pfFn_spec (fn := .tan) (p := none) ⟨inst, sn, cs, zero_ok, tan_hard_ok, tanpif_tmd⟩ _

/-! ## In binary32 arithmetic -/

open Mathri.Pi.F32.PolyCert in
theorem bound (fn : PiFn) (p : ℤ) (h : match fn with
    | .tan => (46 / 25 + 107 / 50 : ℝ) + 2 ≤ 2 ^ p ∧ (4 : ℝ) ≤ 2 ^ p
    | _ => (46 / 25 : ℝ) ≤ 2 ^ p ∧ (37 / 25 : ℝ) ≤ 2 ^ p ∧ (2 : ℝ) ≤ 2 ^ p) :
    PQBound εs εc εa fn p := by
  have e : ∀ x : ℝ, x / 2 ^ 24 * 2 ^ 24 = x := fun x => by ring
  cases fn <;> simp only [PQBound, εs, εc, εa, e] at h ⊢
  · exact h
  · exact ⟨h.1, h.2.1⟩
  · rw [show (46 / 25 / 2 ^ 24 + 107 / 50 / 2 ^ 24 : ℝ) * 2 ^ 24 = 46 / 25 + 107 / 50 by ring]
    exact h

def sinpif_p1 : CertifiedPi32 where
  which := .sin
  fn := pqFn PolyCert.ksIR PolyCert.kcIR wPI32 .sin "mathri_sinpif_p1"
  p := some 1
  theorem_ := "Mathri.Pi.F32.Inst.sinpif_p1"
  sound := pqFn_spec PolyCert.ksIR_ok PolyCert.kcIR_ok PolyCert.ker_ok
    (bound .sin 1 (by norm_num)) _

def cospif_p1 : CertifiedPi32 where
  which := .cos
  fn := pqFn PolyCert.ksIR PolyCert.kcIR wPI32 .cos "mathri_cospif_p1"
  p := some 1
  theorem_ := "Mathri.Pi.F32.Inst.cospif_p1"
  sound := pqFn_spec PolyCert.ksIR_ok PolyCert.kcIR_ok PolyCert.ker_ok
    (bound .cos 1 (by norm_num)) _

def tanpif_p3 : CertifiedPi32 where
  which := .tan
  fn := pqFn PolyCert.ksIR PolyCert.kcIR wPI32 .tan "mathri_tanpif_p3"
  p := some 3
  theorem_ := "Mathri.Pi.F32.Inst.tanpif_p3"
  sound := pqFn_spec PolyCert.ksIR_ok PolyCert.kcIR_ok PolyCert.ker_ok
    (bound .tan 3 (by norm_num)) _

end Mathri.Pi.F32.Inst
