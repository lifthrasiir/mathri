/-
`mathri_asinpif_cr` (docs/asinpif.md): `asinpi x = arcsin(x)/π`, correctly rounded in every
rounding mode, as a MathriIR program and its Lean model in the mode `m`. On `a = |x|`:

    2^-12 ≤ a < 1:  y = asinK(a)·RN(1/π)       asinK: the kernel of mathri_asinf_cr without FMA
                                              (`Mathri.Atan.asqAsinKerM true`, docs/atanf.md)
    0 < a < 2^-12:  y = a·(RN(1/π) + (a·a)·RN(1/(6π)))      asinpi a = a/π + a³/(6π) + O(a⁵)

then `rnd(±y)` behind the exceptions (`cpExc`, by a perfect hash); `±0` give themselves, `±1` give
`±1/2`, every other input (`|x| > 1`, `±∞`, NaN) NaN, raising invalid. Every binary64 operation
rounds in the caller's mode, the final conversion included. The test `0 < a < 1` is one
subtraction and one comparison: `ax - 1 < 0x3f7fffff` (`ax = 0` wraps).
-/
module

public import Mathri.Atanpi.F32.CR.Fn
public import Mathri.Atan.F32.CR.CellPoly.SqRun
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
noncomputable def aspAbsM (ax : BitVec 32) : Binary64 :=
  if ax.toNat < (0x39800000#32).toNat then aspTinyM m ax
  else mul64M m (asqAsinKerM true m ax) (f64w wAtpInvPi)

/-- The kernel on the word `ux` of `x`: `aspAbsM` on `|x|`, with the sign of `x`. -/
noncomputable def aspKerM (ux : BitVec 32) : Binary64 :=
  acpSgn ux (aspAbsM m (ux &&& 0x7fffffff#32))

end

/-- The model of `aspIR` in the mode `m`. -/
noncomputable def aspF (m : Mode) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x3f7fffff#32).toNat then
    cpExc m E ux (rndM m (aspKerM m ux))
  else if (ux &&& 0x7fffffff#32) = 0#32 then x
  else if (ux &&& 0x7fffffff#32) = 0x3f800000#32 then rndM m (acpSgn ux (f64w wAtpHalf))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The tiny arm in a context `[ux, x]`. -/
def aspTinyIR : Exp [.u32, .f32] .f64 :=
  .let_ "a" (.note (.rem "|x| < 2^-12: a*(1/pi + a^2/(6 pi)), the Taylor series of asin(a)/pi.")
      (.ext (.ofBits (.and (v# 0) (.word 0x7fffffff#32)))))
  (.mul64 (v# 0) (.add64 (.f64 wAtpInvPi) (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 wAspC3))))

/-- The kernel on `|x|` in a context `[ux, x]`. -/
def aspAbsIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "asin(|x|)/pi") <|
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) aspTinyIR
    (.mul64 (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
      (.let_ "ua" (.and (v# 0) (.word 0x7fffffff#32)) (asqAsinKerIR true))) (.f64 wAtpInvPi))

/-- The MathriIR of the program. -/
def aspIR (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.note (.rem "0 < |x| < 1: the kernel on |x|, with the sign of x.") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x3f7fffff#32))
    (cpExcIR H E (.rnd (acpSgnIR (aspAbsIR))))
    (.note (.rem "Zeros give themselves, +-1 give +-1/2; |x| > 1, infinities and NaN give NaN.") <|
      .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x3f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wAtpHalf))))
        (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def aspFn (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, aspIR E H⟩

theorem aspAbsIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    aspAbsIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      aspAbsM m (ux &&& 0x7fffffff#32) := by
  unfold aspAbsIR aspAbsM aspTinyIR aspTinyM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, asqAsinKerIR_evalM]
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem aspFn_runM (m : Mode) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (aspFn E H name).runM m x = aspF m E x := by
  unfold aspFn Fn1.runM aspIR aspF aspKerM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acpSgnIR_evalM',
    aspAbsIR_evalM]
  rfl

end Mathri.Atanpi
