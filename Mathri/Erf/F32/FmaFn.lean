/-
`mathri_erff_cr` with FMA: the program of `Mathri.Erf.erfCRFn` with Horner's scheme one FMA per step
(`Mathri.Exp10m1.hornerFM`) in both paths of the kernel, as `erfKerFM`:

    a < 7/16:   w = za·za,  y = za·Q(w)               Q by FMAs
    otherwise:  i = ⌊16a⌋ - 7,  h = za - C[i]  exact,  y = P_i(h) by FMAs

The rest, the sign, the rounding and the exceptions, is the program of `Mathri.Erf.erfCRFn`.
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Erf.F32.HornerFma

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp10m1 (hornerFM hornerFIR hornerFIR_evalM)

/-- The kernel with FMAs on `ax = bits(x) & 0x7fffffff`. -/
def erfKerFM (m : Mode) (W : ErfWords) (ax : BitVec 32) : Binary64 :=
  erfKerG hornerFM m W ax

/-- The kernel with FMAs, with the sign of `x`. -/
def erfSgnFM (m : Mode) (W : ErfWords) (ux : BitVec 32) : Binary64 :=
  erfSgnG hornerFM m W ux

/-- The kernel with FMAs, in the context `[ax, …]`. -/
def erfKerFIR {Γ : List Ty} (W : ErfWords) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "za = |x|, exact in double. Below 7/16: erf x = za*Q(za^2)") <|
  .let_ "za" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wSmall)))
    (.let_ "w" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (hornerFIR (v# 0) W.Q)))
    (.note (.rem "\nElse the cell i = floor(16*|x|) - 7, taken from the bits of ax") <|
     .let_ "i" (.let_ "ax" (v# 1) erfIdxIR) <|
      .note (.rem
          "h = za - center of the cell i (exact), then the cell's polynomial of degree 7") <|
      .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
      hornerTFIR (v# 0) (v# 1) W.T)

theorem erfKerFIR_evalM (m : Mode) (W : ErfWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (erfKerFIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      erfKerFM m W ax := by
  simp only [erfKerFIR, erfIdxIR, Exp.evalM, Env.get, hornerFIR_evalM, hornerTFIR_evalM, erfKerFM,
    erfKerG, erfTabG, erfIdx, erfCoefs, erfTab, erfA, extM, decide_eq_true_eq]
  rfl

/-- The kernel with FMAs and the sign of `x`, in the context `[ux, …]`. -/
def erfSgnFIR {Γ : List Ty} (W : ErfWords) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "\nThe kernel on |x|, then the sign of x") <|
  .let_ "y" (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (erfKerFIR W)) <|
  .ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))

theorem erfSgnFIR_evalM (m : Mode) (W : ErfWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (erfSgnFIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfSgnFM m W ux := by
  simp only [erfSgnFIR, Exp.evalM, Env.get, erfKerFIR_evalM, erfSgnFM, erfSgnG, erfKerFM,
    decide_eq_true_eq]
  rfl

/-- The model of `erfCRFIR` in the mode `m`. -/
def erfCRFF (m : Mode) (W : ErfWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  erfCRG hornerFM m W X x

/-- The MathriIR of `mathri_erff_cr` with FMA. -/
def erfCRFIR (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded erf(x)") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem
        "\nBelow 0x1.f64p1: the kernel rounded, except for the inputs listed as hard to \
            round.\nAbove: erf x is within 2^-25 of +-1, so +-(1 - 2^-40) rounds as erf x \
            does.") <|
     .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig)))
      (cpExcIR H X (.rnd (erfSgnFIR W)))
      (.rnd (.opq64 (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wOneM) (.f64 wMOneM)))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def erfCRFFn (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, erfCRFIR W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem erfCRFFn_runM (m : Mode) (W : ErfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (erfCRFFn W X H name).runM m x = erfCRFF m W X x := by
  unfold erfCRFFn Fn1.runM erfCRFIR erfCRFF erfCRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, erfSgnFIR_evalM]
  rfl

end Mathri.Erf
