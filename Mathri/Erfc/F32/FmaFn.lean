/-
`mathri_erfcf_cr` with FMA: the program of `Mathri.Erfc.erfcCRFn` with one FMA per step in Horner's
scheme (`Mathri.Exp10m1.hornerFM`: the `erff` kernel of `1 ∓ K`, and the cells' polynomial), and
in the last step of `E ≈ e^X` (`Mathri.Erfc.expEF`: `fma(t, q, t)`). The branches, the exceptions
and the products `E·P`, `za·za` (exact) are those of `Mathri.Erfc.erfcCRFn`.
-/
module

public import Mathri.Erfc.F32.Fn
public import Mathri.Erfc.F32.ExpFma
public import Mathri.Erf.F32.FmaFn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Erf (ErfWords erfKerFM erfKerFIR erfKerFIR_evalM erfIdx erfIdxIR erfTab
  hornerTFIR hornerTFIR_evalM erfA)
open Mathri.Exp10m1 (hornerFM)

/-- The kernel of `7/16 ≤ a < 10.0625`, on `ax`, with FMAs. -/
noncomputable def erfcPosFM (m : Mode) (TE : List (BitVec 64)) (W : ErfcWords) (ax : BitVec 32) :
    Binary64 :=
  erfcPosG hornerFM expEF m TE W ax

/-- The binary64 value of a finite `x`, from its word `ux`, with FMAs. -/
noncomputable def erfcValFM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (ux : BitVec 32) : Binary64 :=
  erfcValG hornerFM expEF m WE TE W ux

/-- The model of `erfcCRFIR` in the mode `m`. -/
noncomputable def erfcCRFF (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  erfcCRG hornerFM expEF m WE TE W X x

/-- The kernel of `7/16 ≤ a < 10.0625`, in the context `[ax, …]`, with FMAs. -/
def erfcPosFIR (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "erfc(a) for 7/16 <= a < 10.0625: exp(-a^2) times a polynomial for erfcx(a).\nza = a in binary64, i = cell of a, h = za - center (exact).") <|
  .let_ "za" (.ext (.ofBits (v# 0))) <|
  .let_ "i" (.let_ "ax" (v# 1) erfIdxIR) <|
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  .note (.rem "P ~ erfcx(a) = exp(a^2)*erfc(a), degree 8 on the cell; E ~ exp(-za*za).") <|
  .let_ "P" (hornerTFIR (v# 0) (v# 1) W.T) <|
  .let_ "E" (.let_ "X" (.neg64 (.mul64 (v# 3) (v# 3))) (expEFIR TE)) <|
  .mul64 (v# 0) (v# 1)

theorem erfcPosFIR_evalM (m : Mode) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty}
    (ax : BitVec 32) (ρ : Env Γ) :
    (erfcPosFIR TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      erfcPosFM m TE W ax := by
  simp only [erfcPosFIR, erfcPosFM, erfcPosG, erfcTabG, Exp.evalM, Env.get, erfIdxIR,
    hornerTFIR_evalM, expEFIR_evalM, erfIdx, erfTab, erfA, extM]

/-- The binary64 value, in the context `[ux, …]`, with FMAs. -/
def erfcValFIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} :
    Exp (.u32 :: Γ) .f64 :=
  .note (.rem "erfc(x) of a finite x as a binary64, to be rounded once to binary32.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .note (.rem "0 < |x| < 2^-26: a value just below or above 1, on the right side of it") <|
  .ite (.ult (.isub (v# 0) (.word 1#32)) (.word (BitVec.ofNat 32 wNear0)))
    (.opq64 (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 wOneP))) <|
  .note (.rem "x >= 0: 1 - K(a) (K the kernel of erff), E*P or tiny. x < 0: 1 + K(a) or 2.") <|
  .ite (.ult (v# 1) (.word 0x80000000#32))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 Erf.wSmall)))
      (.sub64 (.f64 wOne) (erfKerFIR WE))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wTiny)))
        (erfcPosFIR TE W)
        (.opq64 (.f64 wTiny64))))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 Erf.wBig)))
      (.add64 (.f64 wOne) (erfKerFIR WE))
      (.opq64 (.f64 wTwoM)))

theorem erfcValFIR_evalM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (erfcValFIR WE TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfcValFM m WE TE W ux := by
  simp only [erfcValFIR, Exp.evalM, Env.get, erfKerFIR_evalM, erfcPosFIR_evalM, erfcValFM,
    erfcValG, Erf.erfKerFM, decide_eq_true_eq]
  rfl

/-- The MathriIR of `mathri_erfcf_cr` with FMA. -/
def erfcCRFIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "erfcf(x), correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem "Finite x: round the binary64 value, or the value listed for x if x is\none of the hard cases (a hash table on the word of x).")
      (cpExcIR H X (.rnd (erfcValFIR WE TE W))))
    (.note (.rem "+inf gives +0, -inf gives 2, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x00000000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x40000000#32))
        (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def erfcCRFFn (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1 :=
  ⟨name, erfcCRFIR WE TE W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem erfcCRFFn_runM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (erfcCRFFn WE TE W X H name).runM m x = erfcCRFF m WE TE W X x := by
  unfold erfcCRFFn Fn1.runM erfcCRFIR erfcCRFF erfcCRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, erfcValFIR_evalM]
  rfl

end Mathri.Erfc
