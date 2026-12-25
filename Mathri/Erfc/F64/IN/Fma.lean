/-
The binary64 `erfc_in` with FMA as a MathriIR program (`ecfcInIRF`): the paths `ctInIR` and the
accurate path are those of `ecfcInIR`; the small path `csInIRF` takes erf's FMA kernel and the big
path `cfInIRF` the FMA cell and products of `erfc_cr` with FMA (`Mathri.Erfc.cfIRF`), with the
tails of `ecfcInIR`. `ecfcInFFn_run`: it computes `ecfcInMF`.
-/
module

public import Mathri.Erfc.F64.IN.Model
public import Mathri.Erfc.F64.CR.Fma.Fn
import Mathri.Sin.F64.IN.FastIR

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (e64KerMF e64KerIRF e64KerIRF_evalM e64IdxIR erfTab zivLb zivUb ecrE wTiny64
  wSmall64 wBig64)
open Mathri.Erf.F64.Data (words)
open Mathri.Exp10m1 (hornerFIR hornerFIR_evalM)
open Mathri.Erfc.F64.CR.SmallData (zEc Kc)

section
variable {Γ : List Ty}

/-- The step of the big path with FMA after `cfPreF`: `E`, `z`, and its ends or the accurate
path's. -/
def cfInTailF (B : Exp [.f64] .u64) (zE : List (BitVec 64)) :
    Exp cfCtxF (.tup [.f64, .f64]) :=
  -- E: [E, Lo, f, d, e, H, …]; z: [z, E, Lo, f, d, e, H, …, n (22), …, x (29)]
  .note (.rem "E = twice the relative bound of the cell; z = the step toward zero of H + Lo.\nThe ends come from z scaled by 2^-K, or from the accurate path if z is NaN.") <|
  .let_ "E" (.mul64 (.ofBits64 (.table "" zE (.trunc (.isub (.shr (v# 25) 48) (.word 0x3fdc#64)))))
    (.f64 wTwo)) <|
  .let_ "z" (stepCallE (v# 5) (v# 1) (v# 0)) <|
  .ite finIRe
    (.let_ "zs" (.mul64 (.mul64 (v# 0) (.ofBits64 (.shl (.isub (.word 1623#64) (.shr
      (v# 22) 8)) 52)))
      (.f64 wM600)) (.let_ "bz" (.bits64 (v# 0)) endsSIR))
    (accPairIR B (v# 29))

/-- `7/16 ≤ x < 26.5`, in the context `[ax, ux, x]`, with FMA. -/
def cfInIRF (B : Exp [.f64] .u64) (W : C64Words) (zE : List (BitVec 64)) :
    Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  cfPreF W (cfInTailF B zE)

/-- `2^-30 ≤ |x|`, `x < 7/16` or `-95/16 < x < 0`, in the context `[ax, ux, x]`, with FMA. -/
def csInIRF (B : Exp [.f64] .u64) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  csPre (e64KerIRF Erf.F64.Data.words) (csInTail B)

end

/-- The program with FMA. -/
def ecfcInIRF : Exp [.f64] (.tup [.f64, .f64]) :=
  ecfcInGG eacN0 (ctInIR eacN0) (csInIRF eacN0)
    (cfInIRF eacN0 F64.CR.FastData.words F64.CR.FastData.zE)

/-- `mathri_erfc_in` with FMA. -/
def ecfcInFFn : Fn1DI := ⟨"mathri_erfc_in", ecfcInIRF⟩

/-! ## What it computes -/

/-- The small path's model with FMA. -/
noncomputable def csInTF (nacc : Binary64 → BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Unit :=
  pathT nacc x (csInZP (Erf.e64KerMF .nearest words x) x) (csInZP (Erf.e64KerMF .nearest words x) x)

/-- The big path's model with FMA. -/
noncomputable def cfInTF (nacc : Binary64 → BitVec 64) (x : Binary64) :
    Binary64 × Binary64 × Unit :=
  pathT nacc x (cfInZG cfBigFM x) (cfInSG cfBigFM x)

/-- The program with FMA in round-to-nearest. -/
noncomputable def ecfcInMF (x : Binary64) : Binary64 × Binary64 :=
  ((ecfcInMGT (ctInT eacNR) (csInTF eacNR) (cfInTF eacNR) eacNR x).1,
    (ecfcInMGT (ctInT eacNR) (csInTF eacNR) (cfInTF eacNR) eacNR x).2.1)

section
variable (pool : Nat → Binary32)

theorem csInIRF_evalM (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Binary64) :
    (csInIRF B).evalM .nearest pool (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) =
      csInTF nacc x := by
  unfold csInIRF
  rw [csPre_evalM .nearest pool _ _ _ x (e64KerIRF_evalM .nearest pool _ x)]
  unfold csInTail csInTF pathT csInZP csInE csE ecrE csEnv c64SmallP
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, stepCallE_evalM,
    accPairIR_evalM pool B nacc hB, endsSIR_evalM', finIRe]
  rfl

theorem cfInIRF_evalM (B : Exp [.f64] .u64) (nacc : Binary64 → BitVec 64)
    (hB : ∀ x, B.evalM .nearest pool (.cons x .nil) = nacc x) (x : Binary64) :
    (cfInIRF B F64.CR.FastData.words F64.CR.FastData.zE).evalM .nearest pool
        (.cons (axw x) (.cons (bits64 x) (.cons x .nil))) = cfInTF nacc x := by
  unfold cfInIRF
  rw [cfPreF_evalM]
  unfold cfInTailF cfInTF pathT cfInZG cfInSG cfInE cfBigFM cfMulF cfNorm cfCombF cfWlF cfAF cfT1F
    cfKfF cfShF cfSqF c64J c64Scale c64Idx cfEnvF axw
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, stepCallE_evalM,
    accPairIR_evalM pool B nacc hB, endsSIR_evalM', finIRe]
  rfl

end

/-- The program with FMA computes `ecfcInMF`. -/
theorem ecfcInFFn_run (x : Binary64) : ecfcInFFn.run x = ecfcInMF x := by
  rw [← Fn1DI.runM_nearest]
  unfold Fn1DI.runM ecfcInFFn ecfcInIRF ecfcInMF
  simp only
  have hB : ∀ y, eacN0.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      eacNR y := fun y => rfl
  rw [ecfcInGG_evalM (fun w => ExecFloat.Binary.ofNatBits w) eacN0 _ _ _ eacNR (ctInT eacNR)
    (csInTF eacNR) (cfInTF eacNR) hB (ctInIR_evalM _ eacN0 eacNR hB)
    (csInIRF_evalM _ eacN0 eacNR hB) (cfInIRF_evalM _ eacN0 eacNR hB) x]

end Mathri.Erfc
