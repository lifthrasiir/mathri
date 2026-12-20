/-
`mathri_asinpif_cr` (docs/asinpif.md): `asinpi x = arcsin(x)/π`, correctly rounded in every
rounding mode, as a MathriIR program and its Lean model in the mode `m`. On `a = |x|`:

    2^-12 ≤ a < 1:  y = asinK(a)·RN(1/π)       asinK: the kernel of mathri_asinf_cr without FMA
                                              (`Mathri.Atan.asinKerCP`, docs/atanf.md "CellPoly")
    0 < a < 2^-12:  y = a·(RN(1/π) + (a·a)·RN(1/(6π)))      asinpi a = a/π + a³/(6π) + O(a⁵)

then `rnd(±y)` behind the exceptions (`cpExc`, by a perfect hash); `±0` give themselves, `±1` give
`±1/2`, every other input (`|x| > 1`, `±∞`, NaN) NaN, raising invalid. Every binary64 operation
rounds in the caller's mode, the final conversion included. The test `0 < a < 1` is one
subtraction and one comparison: `ax - 1 < 0x3f7fffff` (`ax = 0` wraps).
-/
module

public import Mathri.Atanpi.F32.CR.Fn
public import Mathri.Atan.F32.CR.CellPoly.AsinSpec

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Atan FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `RN(1/(6π))`. -/
def wAspC3 : Nat := 0x3fab2995e7b7b604

section
variable (m : Mode)

/-- `a·(RN(1/π) + (a·a)·RN(1/(6π)))` on the word `ax` of `a`. -/
noncomputable def aspTinyM (ax : BitVec 32) : Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  mul64M m a (add64M m (f64w wAtpInvPi) (mul64M m (mul64M m a a) (f64w wAspC3)))

/-- `asinpi a` on the word `ax` of `a = |x|`, in the mode `m`. -/
noncomputable def aspAbsM (W : ACPWords) (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x39800000#32).toNat then aspTinyM m ax
  else mul64M m (asinKerCP m W ax) (f64w wAtpInvPi)

/-- The kernel on the word `ux` of `x`: `aspAbsM` on `|x|`, with the sign of `x`. -/
noncomputable def aspKerM (W : ACPWords) (ux : BitVec 32) : Binary64 :=
  acpSgn ux (aspAbsM m W (ux &&& 0x7fffffff#32))

end

/-- The model of `aspIR` in the mode `m`. -/
noncomputable def aspF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x3f7fffff#32).toNat then
    cpExc m E ux (rndM m (aspKerM m W ux))
  else if (ux &&& 0x7fffffff#32) = 0#32 then x
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then rndM m (acpSgn ux (f64w wAtpHalf))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The tiny arm in a context `[ux, x]`. -/
def aspTinyIR : Exp [.u32, .f32] .f64 :=
  .let_ (.ext (.ofBits (.and (v# 0) (.word 0x7fffffff#32))))
  (.mul64 (v# 0) (.add64 (.f64 wAtpInvPi) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 wAspC3))))

/-- The kernel on `|x|` in a context `[ux, x]`. -/
def aspAbsIR (W : ACPWords) : Exp [.u32, .f32] .f64 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) aspTinyIR
    (.mul64 (asinKerCPIR W) (.f64 wAtpInvPi))

/-- The MathriIR of the program. -/
def aspIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ (.bits (v# 0))
  (.ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x3f7fffff#32))
    (cpExcIR H E (.rnd (acpSgnIR (aspAbsIR W))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wAtpHalf))))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def aspFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, aspIR W E H⟩

private theorem acpSgnIR_evalM' (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

private theorem arcKIR_asin' (m : Mode) (W : ACPWords) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) :
    (arcKIR W (.add64 (.ofBits64 (.table W.T (v# 5))) (v# 0))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons t ρ) = arcKerM m W W.T false t := by
  simp only [arcKIR, arcIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold arcKerM arcVM arcRedM acpPolyM acpTab arcIdx arcK
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem asinKerCPIR_evalM' (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (asinKerCPIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      asinKerCP m W (ux &&& 0x7fffffff#32) := by
  unfold asinKerCPIR arcSIR asinKerCP
  simp only [Exp.evalM]
  rw [arcKIR_asin']
  rfl

private theorem aspAbsIR_evalM (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (aspAbsIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      aspAbsM m W (ux &&& 0x7fffffff#32) := by
  unfold aspAbsIR aspAbsM aspTinyIR aspTinyM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, asinKerCPIR_evalM']
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem aspFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (aspFn W E H name).runM m x = aspF m W E x := by
  unfold aspFn Fn1.runM aspIR aspF aspKerM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acpSgnIR_evalM',
    aspAbsIR_evalM]
  rfl

end Mathri.Atanpi
