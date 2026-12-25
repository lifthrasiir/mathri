/-
`mathri_acospif_cr` (docs/acospif.md): `acospi x = arccos(x)/π`, correctly rounded in every
rounding mode, as a MathriIR program and its Lean model in the mode `m`:

    2^-25 ≤ |x| < 1:  y = acosK(x)·RN(1/π)      acosK: the kernel of mathri_acosf_cr without FMA
                                               (`Mathri.Atan.acosKerCPM`, docs/atanf.md "CellPoly")
    0 < |x| < 2^-25:  y = 1/2 - 2^-28 (x > 0), 1/2 + 2^-27 (x < 0)
    ±0: y = 1/2;  +1: y = 0;  -1: y = 1

then `rnd(y)`, behind the exceptions (`cpExc`, by a perfect hash) on the first arm; every other
input (`|x| > 1`, `±∞`, NaN) gives NaN, raising invalid. Every binary64 operation rounds in the
caller's mode, the final conversion included. The test `2^-25 ≤ |x| < 1` is one subtraction and one
comparison: `ax - 0x33000000 < 0x0c800000`.
-/
module

public import Mathri.Atanpi.F32.CR.Fn
public import Mathri.Atan.F32.CR.CellPoly.ArcFn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Atan FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `1/2 + 2^-27`. -/
def wAqpHalfHi : Nat := 0x3fe0000004000000

/-- `1`. -/
def wAqpOne : Nat := 0x3ff0000000000000

/-- The kernel on the word `ux` of `x`, `0 < |x| < 1`, in the mode `m`. -/
noncomputable def aqpKerM (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (ux : BitVec 32) : Binary64 :=
  mul64M m (acosKerCPM m W Tn ux) (f64w wAtpInvPi)

/-- The value of the tiny arm, `|x| < 2^-25`, on the words `ux` of `x` and `ax` of `|x|`. -/
def aqpTinyW (ux ax : BitVec 32) : Nat :=
  if ax = 0#32 then wAtpHalf else if ux.toNat < (0x80000000#32).toNat then wAtpHalfLo else wAqpHalfHi

/-- The value at `±1`. -/
def aqpOneW (ux : BitVec 32) : Nat :=
  if ux.toNat < (0x80000000#32).toNat then 0 else wAqpOne

/-- The model of `aqpIR` in the mode `m`. -/
noncomputable def aqpF (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (x : Binary32) :
    Binary32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x0c800000#32).toNat then
    cpExc m E ux (rndM m (aqpKerM m W Tn ux))
  else if (ux &&& 0x7fffffff#32).toNat < (0x33000000#32).toNat then
    rndM m (f64w (aqpTinyW ux (ux &&& 0x7fffffff#32)))
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then rndM m (f64w (aqpOneW ux))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The MathriIR of the program. -/
def aqpIR (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash) :
    Exp [.f32] .f32 :=
  .note (.rem "acos(x)/pi.") <|
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "2^-25 <= |x| < 1: the acos kernel times RN(1/pi).") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x33000000#32))
      (.word 0x0c800000#32))
    (cpExcIR H E (.rnd (.mul64 (acosKerCPIR W Tn) (.f64 wAtpInvPi))))
    (.note (.rem "|x| < 2^-25: 1/2, or 1/2 -+ a little, to round right; then 1 and -1.") <|
      .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x33000000#32))
      (.rnd (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.f64 wAtpHalf)
        (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wAtpHalfLo) (.f64 wAqpHalfHi))))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (.rnd (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 0) (.f64 wAqpOne)))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def aqpFn (W : ACPWords) (Tn : List (BitVec 64)) (E : List (Nat × Nat)) (H : ExHash)
    (name : String) : Fn1 :=
  ⟨name, aqpIR W Tn E H⟩

private theorem arcKIR_acos' (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) (t s a : Binary64)
    (ax ux : BitVec 32) (x : Binary32) :
    (arcKIR (Γ := [.f64, .f64, .u32, .u32, .f32]) W
      (.let_ "yp" (.add64 (.ofBits64 (.table "" W.T (v# 5))) (v# 0))
      (.let_ "yn" (.add64 (.ofBits64 (.table "" Tn (v# 6))) (.neg64 (v# 1)))
      (.ite (.ult (v# 13) (.word 0x80000000#32)) (v# 1) (v# 0))))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons t (.cons s (.cons a (.cons ax (.cons ux (.cons x .nil)))))) =
      if ux.toNat < (0x80000000#32).toNat then arcKerM m W W.T false t
      else arcKerM m W Tn true t := by
  simp only [arcKIR, arcIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold arcKerM arcVM arcRedM acpPolyM acpTab arcIdx arcK
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem acosKerCPIR_evalM' (m : Mode) (W : ACPWords) (Tn : List (BitVec 64))
    (ux : BitVec 32) (x : Binary32) :
    (acosKerCPIR W Tn).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      acosKerCPM m W Tn ux := by
  unfold acosKerCPIR arcSIR
  simp only [Exp.evalM]
  rw [arcKIR_acos']
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem aqpFn_runM (m : Mode) (W : ACPWords) (Tn : List (BitVec 64)) {E : List (Nat × Nat)}
    {H : ExHash} (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (aqpFn W Tn E H name).runM m x = aqpF m W Tn E x := by
  unfold aqpFn Fn1.runM aqpIR aqpF aqpKerM aqpTinyW aqpOneW
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acosKerCPIR_evalM']
  split_ifs <;> rfl

end Mathri.Atanpi
