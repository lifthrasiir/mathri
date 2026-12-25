/-
The binary32 `erf` as a MathriIR program and its Lean model in the rounding mode `m`. One binary64
kernel on `a = |x|`, every operation rounding in the caller's mode:

    ax = bits(x) & 0x7fffffff,  za = (double)a          exact
    a < 7/16:   w = za·za,  y = za·Q(w)                  Q of degree 7, Horner's scheme
    otherwise:  i = ⌊16a⌋ - 7                            from the word: (mantissa + 2^23) >> (146 - e)
                h = za - C[i]                            exact, |h| ≤ 1/32, C[i] = i/16 + 15/32
                y = P_i(h)                               degree 7, Horner's scheme, from 8 tables

`mathri_erff_cr` (`erfCRF`):

    x finite, a < 0x1.f64p1   → rnd(±y), or the exception's binary64 (`Mathri.CellPoly.cpExc`, by a
                                perfect hash on the word of x)
    x finite otherwise        → rnd(±(1 - 2^-40))   (±1 or its neighbour toward 0, in the mode)
    ±∞ → ±1,  NaN → NaN
-/
module

public import Mathri.Exp10m1.Horner
public import Mathri.F32.CellPoly
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)

/-- The words of an instance: the small path's polynomial, the centers of the cells and the
coefficient tables (one per degree, indexed by the cell). -/
structure ErfWords where
  Q : List Nat
  C : List (BitVec 64)
  T : List (List (BitVec 64))

/-- `7/16`, the end of the small path, as a word magnitude. -/
def wSmall : Nat := 0x3ee00000

/-- `0x1.f64p1`, from where `erf x > 1 - 2^-25`, as a word magnitude. -/
def wBig : Nat := 0x407b2000

/-- `1 - 2^-40` and its negative. -/
def wOneM : Nat := 0x3fefffffffffe000
def wMOneM : Nat := 0xbfefffffffffe000

/-! ## The model -/

/-- The cell of `ax`: `⌊16a⌋ - 7` for `7/16 ≤ a < 4`. -/
def erfIdx (ax : BitVec 32) : BitVec 32 :=
  (((ax &&& 0x7fffff#32) + 0x800000#32) >>> ((146#32 - (ax >>> 23)).toNat % 32)) - 7#32

/-- A table entry. -/
def erfTab (T : List (BitVec 64)) (i : BitVec 32) : Nat := (T.getD (i.toNat % T.length) 0).toNat

/-- The coefficient words of the cell `i`. -/
def erfCoefs (W : ErfWords) (i : BitVec 32) : List Nat := W.T.map fun T => erfTab T i

/-- The table path, for the Horner scheme `HM`. -/
def erfTabG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (za : Binary64) (i : BitVec 32) : Binary64 :=
  HM m (sub64M m za (f64w (erfTab W.C i))) (erfCoefs W i)

/-- The table path. -/
def erfTabM (m : Mode) (W : ErfWords) (za : Binary64) (i : BitVec 32) : Binary64 :=
  erfTabG hornerM m W za i

/-- The binary32 of `ax`. -/
def erfA (ax : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits ax.toNat

/-- The kernel on `ax = bits(x) & 0x7fffffff`, for the Horner scheme `HM`. -/
def erfKerG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (ax : BitVec 32) : Binary64 :=
  let za := extM m (erfA ax)
  if ax.toNat < wSmall then mul64M m za (HM m (mul64M m za za) W.Q)
  else erfTabG HM m W za (erfIdx ax)

/-- The kernel on `ax = bits(x) & 0x7fffffff`. -/
def erfKerM (m : Mode) (W : ErfWords) (ax : BitVec 32) : Binary64 :=
  erfKerG hornerM m W ax

/-- The kernel with the sign of `x`, for the Horner scheme `HM`. -/
def erfSgnG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (ux : BitVec 32) : Binary64 :=
  if ux.toNat < 0x80000000 then erfKerG HM m W (ux &&& 0x7fffffff#32)
  else -erfKerG HM m W (ux &&& 0x7fffffff#32)

/-- The kernel with the sign of `x`. -/
def erfSgnM (m : Mode) (W : ErfWords) (ux : BitVec 32) : Binary64 :=
  erfSgnG hornerM m W ux

/-! ## The program -/

/-- Horner's scheme with the coefficients read from tables at `i`. -/
def hornerTIR {Γ : List Ty} (r : Exp Γ .f64) (i : Exp Γ .u32) : List (List (BitVec 64)) → Exp Γ .f64
  | [] => .f64 0
  | [T] => .ofBits64 (.table "" T i)
  | T :: T' :: Ts => .add64 (.ofBits64 (.table "" T i)) (.mul64 r (hornerTIR r i (T' :: Ts)))

theorem hornerTIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (i : Exp Γ .u32) (ρ : Env Γ) : ∀ Ts : List (List (BitVec 64)),
    (hornerTIR r i Ts).evalM m pool ρ =
      hornerM m (r.evalM m pool ρ) (Ts.map fun T => erfTab T (i.evalM m pool ρ))
  | [] => rfl
  | [_] => rfl
  | T :: T' :: Ts => by
    simp only [hornerTIR, List.map_cons, hornerM, Exp.evalM, hornerTIR_evalM m pool r i ρ (T' :: Ts)]
    rfl

/-- The cell, from `ax` in `v# 0`. -/
def erfIdxIR {Γ : List Ty} : Exp (.u32 :: Γ) .u32 :=
  .isub (.shrv (.iadd (.and (v# 0) (.word 0x7fffff#32)) (.word 0x800000#32))
    (.isub (.word 146#32) (.shr (v# 0) 23))) (.word 7#32)

/-- The kernel, in the context `[ax, …]`. -/
def erfKerIR {Γ : List Ty} (W : ErfWords) : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ax, …]
  .note (.rem "za = |x|, exact in double. Below 7/16: erf x = za*Q(za^2)") <|
  .let_ "za" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wSmall)))
    -- w: [w, za, ax, …]
    (.let_ "w" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (hornerIR (v# 0) W.Q)))
    -- i: [i, za, ax, …]
    (.note (.rem "\nElse the cell i = floor(16*|x|) - 7, taken from the bits of ax") <|
     .let_ "i" (.let_ "ax" (v# 1) erfIdxIR) <|
      -- h: [h, i, za, ax, …]
      .note (.rem
          "h = za - center of the cell i (exact), then the cell's polynomial of degree 7") <|
      .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
      hornerTIR (v# 0) (v# 1) W.T)

theorem erfKerIR_evalM (m : Mode) (W : ErfWords) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (erfKerIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = erfKerM m W ax := by
  simp only [erfKerIR, erfIdxIR, Exp.evalM, Env.get, hornerIR_evalM, hornerTIR_evalM, erfKerM,
    erfKerG, erfTabG, erfIdx, erfCoefs, erfTab, erfA, extM, decide_eq_true_eq]
  rfl

/-- The kernel with the sign of `x`, in the context `[ux, …]`. -/
def erfSgnIR {Γ : List Ty} (W : ErfWords) : Exp (.u32 :: Γ) .f64 :=
  .note (.rem "\nThe kernel on |x|, then the sign of x") <|
  .let_ "y" (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) (erfKerIR W)) <|
  .ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))

theorem erfSgnIR_evalM (m : Mode) (W : ErfWords) {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (erfSgnIR W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) = erfSgnM m W ux := by
  simp only [erfSgnIR, Exp.evalM, Env.get, erfKerIR_evalM, erfSgnM, erfSgnG, erfKerM,
    decide_eq_true_eq]
  rfl

/-! ## `mathri_erff_cr` -/

/-- The model of `erfCRIR` in the mode `m`, for the Horner scheme `HM`. -/
def erfCRG (HM : Mode → Binary64 → List Nat → Binary64) (m : Mode) (W : ErfWords)
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wBig).toNat then
      cpExc m X ux (rndM m (erfSgnG HM m W ux))
    else rndM m (if ux.toNat < (0x80000000#32).toNat then f64w wOneM else f64w wMOneM)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The model of `erfCRIR` in the mode `m`. -/
def erfCRF (m : Mode) (W : ErfWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  erfCRG hornerM m W X x

/-- The MathriIR of `mathri_erff_cr`. -/
def erfCRIR (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .note (.rem "Correctly rounded erf(x)") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.note (.rem
        "\nBelow 0x1.f64p1: the kernel rounded, except for the inputs listed as hard to \
            round.\nAbove: erf x is within 2^-25 of +-1, so +-(1 - 2^-40) rounds as erf x \
            does.") <|
     .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig)))
      (cpExcIR H X (.rnd (erfSgnIR W)))
      (.rnd (.opq64 (.ite (.ult (v# 0) (.word 0x80000000#32)) (.f64 wOneM) (.f64 wMOneM)))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def erfCRFn (W : ErfWords) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, erfCRIR W X H⟩

/-- **The program in the mode `m` is the model.** -/
theorem erfCRFn_runM (m : Mode) (W : ErfWords) {X : List (Nat × Nat)} {H : ExHash}
    (hok : cpHashOK H X = true) (name : String) (x : Binary32) :
    (erfCRFn W X H name).runM m x = erfCRF m W X x := by
  unfold erfCRFn Fn1.runM erfCRIR erfCRF erfCRG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, erfSgnIR_evalM]
  rfl

/-! ## `mathri_erff_p0` -/

/-- The model of `erfP0IR` in the mode `m`: the signed kernel rounded by `Mathri.F32.rndBIR`, and
`±1` from `0x1.f64p1` on. -/
def erfP0F (m : Mode) (W : ErfWords) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wBig).toNat then
      F32.rndBF m (erfSgnM m W ux)
    else if ux.toNat < (0x80000000#32).toNat then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The MathriIR of `mathri_erff_p0`. -/
def erfP0IR (W : ErfWords) : Exp [.f32] .f32 :=
  .note (.rem "erf(x): the signed kernel below 0x1.f64p1, then +-1. NaN gives NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wBig)))
      (F32.rndBIR (erfSgnIR W))
      (.ite (.ult (v# 0) (.word 0x80000000#32)) (.ofBits (.word 0x3f800000#32))
        (.ofBits (.word 0xbf800000#32))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x3f800000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xbf800000#32))
        (.ofBits (.word 0x7fc00000#32)))))

/-- The program. -/
def erfP0Fn (W : ErfWords) (name : String) : Fn1 := ⟨name, erfP0IR W⟩

/-- **The program in the mode `m` is the model.** -/
theorem erfP0Fn_runM (m : Mode) (W : ErfWords) (name : String) (x : Binary32) :
    (erfP0Fn W name).runM m x = erfP0F m W x := by
  unfold erfP0Fn Fn1.runM erfP0IR erfP0F
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, F32.rndBIR_evalM, erfSgnIR_evalM]

end Mathri.Erf
