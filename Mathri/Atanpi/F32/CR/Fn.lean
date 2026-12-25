/-
`mathri_atanpif_cr` (docs/atanpif.md): `atanpi x = arctan(x)/π`, correctly rounded in every
rounding mode, as a MathriIR program and its Lean model in the mode `m`. It runs the kernel of
`mathri_atanf_cr` (`Mathri.Atan.acpKerM`, docs/atanf.md "CellPoly") and multiplies by `RN(1/π)`:

    ux = bits(x), ax = ux & 0x7fffffff
    0 < ax < 2^25       → rnd(±y)          y = acpKerM(ax)·RN(1/π)  (`atpKerM`), behind the exceptions
                                            (`cpExc`, by a perfect hash)
    ax = 0              → x
    2^25 ≤ ax < ∞       → rnd(±(1/2 - 2^-28))   inside the cell just below `1/2`
    x = ±∞              → rnd(±1/2)
    x NaN               → NaN

Every binary64 operation rounds in the caller's mode, the final conversion included. The test
`0 < ax < 2^25` is one subtraction and one comparison: `ax - 1 < 2^25 - 1` (`ax = 0` wraps).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Atan FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `RN(1/π)`. -/
def wAtpInvPi : Nat := 0x3fd45f306dc9c883

/-- `1/2 - 2^-28`: inside the cell of the 25-bit grid just below `1/2`. -/
def wAtpHalfLo : Nat := 0x3fdffffffc000000

/-- `1/2`. -/
def wAtpHalf : Nat := 0x3fe0000000000000

section
variable (m : Mode)

/-- `atanpi a ≈ arctan(a)·RN(1/π)` on the word `ax` of `a = |x|`, in the mode `m`. -/
noncomputable def atpAbsM (W : ACPWords) (ax : BitVec 32) : Binary64 :=
  mul64M m (acpKerM m W ax) (f64w wAtpInvPi)

/-- The kernel on the word `ux` of `x`: `atpAbsM` on `|x|`, with the sign of `x`. -/
noncomputable def atpKerM (W : ACPWords) (ux : BitVec 32) : Binary64 :=
  acpSgn ux (atpAbsM m W (ux &&& 0x7fffffff#32))

end

/-- The model of `atpIR` in the mode `m`. -/
noncomputable def atpF (m : Mode) (W : ACPWords) (E : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := wordOf x
  if ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x4bffffff#32).toNat then
    cpExc m E ux (rndM m (atpKerM m W ux))
  else if (ux &&& 0x7fffffff#32) = 0#32 then x
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    rndM m (acpSgn ux (f64w wAtpHalfLo))
  else if (ux &&& 0x7fffffff#32) = 0x7f800000#32 then rndM m (acpSgn ux (f64w wAtpHalf))
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The kernel in a context `[ux, x]`. -/
def atpKerIR (W : ACPWords) : Exp [.u32, .f32] .f64 :=
  acpSgnIR (.mul64 (acpKerIR W) (.f64 wAtpInvPi))

/-- The MathriIR of the program. -/
def atpIR (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "ux" (.note (.rem "atan(x)/pi") (.bits (v# 0)))
  (.note (.rem "0 < |x| < 2^25: the atanf kernel times RN(1/pi).") <|
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x4bffffff#32))
    (cpExcIR H E (.rnd (atpKerIR W)))
    (.note (.rem "Zeros give themselves. From 2^25 on: just below 1/2, so that it rounds right.") <|
      .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
      (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.rnd (acpSgnIR (.opq64 (.f64 wAtpHalfLo))))
        (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
          (.rnd (acpSgnIR (.opq64 (.f64 wAtpHalf))))
          (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def atpFn (W : ACPWords) (E : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, atpIR W E H⟩

theorem acpSgnIR_evalM' (m : Mode) {Γ : List Ty} (y : Exp (.u32 :: Γ) .f64)
    (ux : BitVec 32) (ρ : Env Γ) :
    (acpSgnIR y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      acpSgn ux (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ)) := by
  simp only [acpSgnIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpSgn
  rfl

private theorem acpKerIR_evalM' (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (acpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = acpKerM m W (ux &&& 0x7fffffff#32) := by
  simp only [acpKerIR, acpIdxIR, Exp.evalM, Env.get, decide_eq_true_eq]
  unfold acpKerM acpRedM acpPolyM acpTab acpIdx
  split_ifs <;> rfl

theorem atpKerIR_evalM (m : Mode) (W : ACPWords) (ux : BitVec 32) (x : Binary32) :
    (atpKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons ux (.cons x .nil)) = atpKerM m W ux := by
  unfold atpKerIR atpKerM atpAbsM
  rw [acpSgnIR_evalM']
  simp only [Exp.evalM, acpKerIR_evalM']

/-- **The program in the mode `m` is the model.** -/
theorem atpFn_runM (m : Mode) (W : ACPWords) {E : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H E = true) (name : String) (x : Binary32) :
    (atpFn W E H name).runM m x = atpF m W E x := by
  unfold atpFn Fn1.runM atpIR atpF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, acpSgnIR_evalM',
    atpKerIR_evalM]
  rfl

end Mathri.Atanpi
