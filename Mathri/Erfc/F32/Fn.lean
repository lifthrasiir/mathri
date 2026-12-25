/-
The binary32 `erfc` as a MathriIR program and its Lean model in the rounding mode `m`, every
operation rounding in the caller's mode, on `a = |x|`:

    0 < a < 2^-26:            y = 1 ∓ 2^-40             (the cell below or above 1)
    x ≥ 0, a < 7/16:          y = 1 - K(a)              K: the `erff` kernel (`Mathri.Erf.erfKerM`)
    x ≥ 0, 7/16 ≤ a < 10.0625: X = -(za·za)              exact
                              E = t + t·q ≈ e^X         `exp`'s table and polynomial of every mode
                                                        (`Mathri.Exp.expE`)
                              i = ⌊16a⌋ - 7,  h = za - C[i]   exact, |h| ≤ 1/32
                              y = E·P_i(h)              P_i ≈ erfcx, degree 8, Horner's scheme
    x ≥ 10.0625:              y = 2^-200                (0 or the least subnormal, in the mode)
    x < 0, a < 0x1.f64p1:     y = 1 + K(a)
    x < 0 otherwise:          y = 2 - 2^-39             (2 or its predecessor, in the mode)

`mathri_erfcf_cr` (`erfcCRF`): `rnd(y)` for finite `x`, or the exception's binary64
(`Mathri.CellPoly.cpExc`, by a perfect hash on the word of `x`); `+∞ → +0`, `-∞ → 2`, NaN → NaN.
-/
module

public import Mathri.Erf.F32.Fn
public import Mathri.Exp.F64.AnyMode.Sum

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (ErfWords erfKerM erfKerG erfKerIR erfKerIR_evalM erfIdx erfIdxIR erfTab hornerTIR
  hornerTIR_evalM erfA)

/-- The words of an instance: the centers of the cells and the coefficient tables (one per degree,
indexed by the cell). -/
structure ErfcWords where
  C : List (BitVec 64)
  T : List (List (BitVec 64))

/-- `10.0625`, from where `erfc x < 2^-150`, as a word. -/
def wTiny : Nat := 0x41210000

/-- `2^-26 - 1`, as a word: `ax - 1 < wNear0` for `0 < |x| < 2^-26`, where `erfc x` lies in the
cell below or above `1`. -/
def wNear0 : Nat := 0x327fffff

/-- `1`, `1 + 2^-40`, `2 - 2^-39` and `2^-200`. -/
def wOne : Nat := 0x3ff0000000000000
def wOneP : Nat := 0x3ff0000000001000
def wTwoM : Nat := 0x3fffffffffffe000
def wTiny64 : Nat := 0x3370000000000000

/-! ## The model -/

/-- The cells' polynomial at `za` in the cell `i`, for the Horner scheme `HM`. -/
def erfcTabG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfcWords)
    (za : Binary64) (i : BitVec 32) : Binary64 :=
  HM m (sub64M m za (f64w (erfTab W.C i))) (W.T.map fun T => erfTab T i)

/-- The cells' polynomial at `za` in the cell `i`. -/
def erfcTabM (m : Mode) (W : ErfcWords) (za : Binary64) (i : BitVec 32) : Binary64 :=
  erfcTabG hornerM m W za i

/-- The kernel of `7/16 ≤ a < 10.0625`, on `ax`, for the Horner scheme `HM` and `e^X` by `EF`. -/
noncomputable def erfcPosG (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (TE : List (BitVec 64))
    (W : ErfcWords) (ax : BitVec 32) : Binary64 :=
  let za := extM m (erfA ax)
  let P := erfcTabG HM m W za (erfIdx ax)
  mul64M m (EF TE m (-(mul64M m za za))) P

/-- The kernel of `7/16 ≤ a < 10.0625`, on `ax`. -/
noncomputable def erfcPosM (m : Mode) (TE : List (BitVec 64)) (W : ErfcWords) (ax : BitVec 32) :
    Binary64 :=
  erfcPosG hornerM Exp.expE m TE W ax

/-- The binary64 value of a finite `x`, from its word `ux`, for `HM` and `EF`. -/
noncomputable def erfcValG (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (WE : ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  if (ax - 1#32).toNat < wNear0 then
    if ux.toNat < 0x80000000 then f64w Erf.wOneM else f64w wOneP
  else if ux.toNat < 0x80000000 then
    if ax.toNat < Erf.wSmall then sub64M m (f64w wOne) (erfKerG HM m WE ax)
    else if ax.toNat < wTiny then erfcPosG HM EF m TE W ax
    else f64w wTiny64
  else
    if ax.toNat < Erf.wBig then add64M m (f64w wOne) (erfKerG HM m WE ax)
    else f64w wTwoM

/-- The binary64 value of a finite `x`, from its word `ux`. -/
noncomputable def erfcValM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (ux : BitVec 32) : Binary64 :=
  erfcValG hornerM Exp.expE m WE TE W ux

/-- The model of `erfcCRIR` in the mode `m`, for `HM` and `EF`. -/
noncomputable def erfcCRG (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (WE : ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    cpExc m X ux (rndM m (erfcValG HM EF m WE TE W ux))
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x40000000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `erfcCRIR` in the mode `m`. -/
noncomputable def erfcCRF (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  erfcCRG hornerM Exp.expE m WE TE W X x

/-! ## The program -/

/-- The kernel of `7/16 ≤ a < 10.0625`, in the context `[ax, …]`. -/
def erfcPosIR (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ax, …]
  .note (.rem "erfc(a) for 7/16 <= a < 10.0625: exp(-a^2) times a polynomial for erfcx(a).\nza = a in binary64, i = cell of a, h = za - center (exact).") <|
  .let_ "za" (.ext (.ofBits (v# 0))) <|
  -- i: [i, za, ax, …]
  .let_ "i" (.let_ "ax" (v# 1) erfIdxIR) <|
  -- h: [h, i, za, ax, …]
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- P: [P, h, i, za, ax, …]
  .note (.rem "P ~ erfcx(a) = exp(a^2)*erfc(a), degree 8 on the cell; E ~ exp(-za*za).") <|
  .let_ "P" (hornerTIR (v# 0) (v# 1) W.T) <|
  -- E: [E, P, …]
  .let_ "E" (.let_ "X" (.neg64 (.mul64 (v# 3) (v# 3))) (Exp.expEIR TE)) <|
  .mul64 (v# 0) (v# 1)

theorem erfcPosIR_evalM (m : Mode) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty}
    (ax : BitVec 32) (ρ : Env Γ) :
    (erfcPosIR TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) =
      erfcPosM m TE W ax := by
  simp only [erfcPosIR, erfcPosM, erfcPosG, erfcTabG, Exp.evalM, Env.get, erfIdxIR, hornerTIR_evalM,
    Exp.expEIR_evalM, erfIdx, erfTab, erfA, extM]

/-- The binary64 value, in the context `[ux, …]`. -/
def erfcValIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} :
    Exp (.u32 :: Γ) .f64 :=
  -- ax: [ax, ux, …]
  .note (.rem "erfc(x) of a finite x as a binary64, to be rounded once to binary32.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .note (.rem "0 < |x| < 2^-26: a value just below or above 1, on the right side of it") <|
  .ite (.ult (.isub (v# 0) (.word 1#32)) (.word (BitVec.ofNat 32 wNear0)))
    (.opq64 (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 wOneP))) <|
  .note (.rem "x >= 0: 1 - K(a) (K the kernel of erff), E*P or tiny. x < 0: 1 + K(a) or 2.") <|
  .ite (.ult (v# 1) (.word 0x80000000#32))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 Erf.wSmall)))
      (.sub64 (.f64 wOne) (erfKerIR WE))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wTiny)))
        (erfcPosIR TE W)
        (.opq64 (.f64 wTiny64))))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 Erf.wBig)))
      (.add64 (.f64 wOne) (erfKerIR WE))
      (.opq64 (.f64 wTwoM)))

theorem erfcValIR_evalM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (erfcValIR WE TE W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfcValM m WE TE W ux := by
  simp only [erfcValIR, Exp.evalM, Env.get, erfKerIR_evalM, erfcPosIR_evalM, erfcValM, erfcValG,
    Erf.erfKerM,    decide_eq_true_eq]
  rfl

/-- The MathriIR of `mathri_erfcf_cr`. -/
def erfcCRIR (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "erfcf(x), correctly rounded in every rounding mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem "Finite x: round the binary64 value, or the value listed for x if x is\none of the hard cases (a hash table on the word of x).")
      (cpExcIR H X (.rnd (erfcValIR WE TE W))))
    (.note (.rem "+inf gives +0, -inf gives 2, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x00000000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x40000000#32))
        (.ofBits (.word 0x7fc00000#32))))))

/-- The program. -/
def erfcCRFn (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1 :=
  ⟨name, erfcCRIR WE TE W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem erfcCRFn_runM (m : Mode) (WE : ErfWords) (TE : List (BitVec 64)) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) :
    (erfcCRFn WE TE W X H name).runM m x = erfcCRF m WE TE W X x := by
  unfold erfcCRFn Fn1.runM erfcCRIR erfcCRF erfcCRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, erfcValIR_evalM]
  rfl

end Mathri.Erfc
