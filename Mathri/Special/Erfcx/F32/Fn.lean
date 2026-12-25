/-
The binary32 `erfcx` as a MathriIR program and its Lean model in the rounding mode `m`, every
operation rounding in the caller's mode, on `a = |x|`:

    a < 2^-26:                 y = 1 ∓ 2^-40 (the cell below or above 1), and 1 at ±0
    a < 7/16:                  y = E·(1 ∓ K(a))       K: the `erff` kernel (`Mathri.Erf.erfKerM`),
                                                      E = t + t·q ≈ e^(a²), a·a exact
                                                      (`Mathri.Exp.expE`)
    7/16 ≤ x < 10.0625:        y = P_i(a - C[i])      the cells of `erfcx` of `erfcf`
                                                      (`Mathri.Erfc.erfcTabM`)
    x ≥ 10.0625:               y = (1/√π)/a·Q(32/a²)  the asymptotic expansion
                                                      (`Mathri.Special.Erfcx.asymM`)
    -0x1.2c3cbep+3 < x ≤ -7/16: y = 2E - P_i(a - C[i])  as erfcx(-a) = 2·e^(a²) - erfcx a
    x ≤ -0x1.2c3cbep+3:        y = 2^200              (overflow, in the mode)

`mathri_erfcxf_cr` (`crF`): `rnd(y)` for finite `x`, or the exception's binary64
(`Mathri.CellPoly.cpExc`, by a perfect hash on the word of `x`); `+∞ → +0`, `-∞ → +∞`, NaN → NaN.
-/
module

public import Mathri.Erfc.F32.Fn
public import Mathri.Special.Erfcx.F32.Asym

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Erf (ErfWords erfKerM erfKerIR erfKerIR_evalM erfIdx erfIdxIR erfTab hornerTIR
  hornerTIR_evalM erfA)
open Mathri.Erfc (ErfcWords erfcTabM erfcTabG wTiny wOne wOneP)

/-- `2^-26`, as a word. -/
def wNear : Nat := 0x32800000

/-- `0x1.2c3cbep+3`, the least `a` with `erfcx (-a) ≥ 2^128`, as a word. -/
def wOver : Nat := 0x41161e5f

/-- `2^200`. -/
def wBig64 : Nat := 0x4c70000000000000

/-! ## The model -/

/-- `e^(za²)`. -/
noncomputable def sqE (m : Mode) (TE : List (BitVec 64)) (za : Binary64) : Binary64 :=
  Exp.expE TE m (mul64M m za za)

/-- The binary64 value of a finite `x`, from its word `ux`. -/
noncomputable def valM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < wNear then
    if ax = 0#32 then f64w wOne
    else if ux.toNat < 0x80000000 then f64w Erf.wOneM else f64w wOneP
  else
    let za := extM m (erfA ax)
    if ax.toNat < Erf.wSmall then
      if ux.toNat < 0x80000000 then
        mul64M m (sqE m TE za) (sub64M m (f64w wOne) (erfKerM m WE ax))
      else mul64M m (sqE m TE za) (add64M m (f64w wOne) (erfKerM m WE ax))
    else if ux.toNat < 0x80000000 then
      if ax.toNat < wTiny then erfcTabM m W za (erfIdx ax)
      else asymM m za
    else
      if ax.toNat < wOver then
        sub64M m (add64M m (sqE m TE za) (sqE m TE za)) (erfcTabM m W za (erfIdx ax))
      else f64w wBig64

/-- The model of `crIR` in the mode `m`. -/
noncomputable def crF (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    cpExc m X ux (rndM m (valM m WE TE W ux))
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- The cells' polynomial, on `[za, ax, …]`. -/
def cellIR (W : ErfcWords) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  -- i: [i, za, ax, …]
  .let_ "i" (.let_ "" (v# 1) erfIdxIR) <|
  -- h: [h, i, za, ax, …]
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  hornerTIR (v# 0) (v# 1) W.T

/-- `e^(za²)`, on `[za, …]`. -/
def sqEIR (TE : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0)) (Exp.expEIR TE)

/-- The binary64 value, in the context `[ux, …]`. -/
def valIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} :
    Exp (.u32 :: Γ) .f64 :=
  -- ax: [ax, ux, …]
  .let_ "za" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wNear)))
    (.opq64 (.ite (.eq (v# 0) (.word 0#32)) (.f64 wOne)
      (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 wOneP)))) <|
  -- za: [za, ax, ux, …]
  .let_ "E" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 Erf.wSmall)))
    -- E, then K: [K, E, za, ax, ux, …]
    (.let_ "" (sqEIR TE) <|
     .let_ "" (.let_ "" (v# 2) (erfKerIR WE)) <|
     .ite (.ult (v# 4) (.word 0x80000000#32))
       (.mul64 (v# 1) (.sub64 (.f64 wOne) (v# 0)))
       (.mul64 (v# 1) (.add64 (.f64 wOne) (v# 0)))) <|
  .ite (.ult (v# 2) (.word 0x80000000#32))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wTiny))) (cellIR W) asymIR)
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wOver)))
      -- E: [E, za, ax, ux, …]
      (.let_ "" (sqEIR TE) <| .sub64 (.add64 (v# 0) (v# 0)) (.let_ "" (v# 2) (.let_ "" (v# 2) (cellIR W))))
      (.opq64 (.f64 wBig64)))

theorem cellIR_evalM (m : Mode) (W : ErfcWords) {Γ : List Ty} (za : Binary64) (ax : BitVec 32)
    (ρ : Env Γ) :
    (cellIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons za (.cons ax ρ)) =
      erfcTabM m W za (erfIdx ax) := by
  simp only [cellIR, erfcTabM, erfcTabG, Exp.evalM, Env.get, erfIdxIR, hornerTIR_evalM, erfIdx,
    erfTab, f64w]

theorem sqEIR_evalM (m : Mode) (TE : List (BitVec 64)) {Γ : List Ty} (za : Binary64) (ρ : Env Γ) :
    (sqEIR TE).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons za ρ) = sqE m TE za := by
  simp only [sqEIR, sqE, Exp.evalM, Env.get, Exp.expEIR_evalM]

theorem valIR_evalM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (valIR WE TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      valM m WE TE W ux := by
  simp only [valIR, Exp.evalM, Env.get, erfKerIR_evalM, cellIR_evalM, sqEIR_evalM, asymIR_evalM,
    valM, decide_eq_true_eq]
  rfl

/-- The MathriIR of `mathri_erfcxf_cr`. -/
def crIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (cpExcIR H X (.rnd (valIR WE TE W)))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x00000000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x7f800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def crFn (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1 :=
  ⟨name, crIR WE TE W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem crFn_runM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (crFn WE TE W X H name).runM m x = crF m WE TE W X x := by
  unfold crFn Fn1.runM crIR crF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, valIR_evalM]
  rfl

end Mathri.Special.Erfcx
