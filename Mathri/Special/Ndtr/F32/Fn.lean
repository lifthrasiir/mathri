/-
The binary64 kernel of `ndtrf` as MathriIR and its Lean model, every operation rounding in the
caller's mode `m`. On `a = |x|`, `t = a·K` with `K ≈ 1/√2`:

    a < 2^-26             1/2 at ±0, else 1/2 ± 2^-41          (the cell above or below 1/2)
    a < 0x1.3cc8aap-1     1/2 ± (t·Q(t·t))/2                   Q: `erff`'s small path, erf t ≈ t·Q
    otherwise             r = E·P/2 ≈ Φ(-a)
        E ≈ e^(-a²/2)     a²/2 is exact; `exp`'s table and polynomial of every mode
        i = ⌊16t⌋ - 7,  h = t - C[i]     exact, |h| ≤ 1/32
        P = P_i(h) ≈ erfcx t             `erfcf`'s cells
      x < 0               r           (a < 0x1.c76074p3), 2^-200 from there on
      x > 0               1 - r       (a < 0x1.64p2),     1 - 2^-40 from there on

No FMA: the program serves both ladders.
-/
module

public import Mathri.Special.Ndtr.F32.ExpSq
public import Mathri.Erf.F32.Data
public import Mathri.Erfc.F32.Data

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (erfA erfTab hornerTIR hornerTIR_evalM)
open Mathri.Exp (expE expEIR expEIR_evalM)
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Erf.F32.Data (smallQ)

/-- `1/√2` rounded to nearest. -/
def wK : Nat := 0x3fe6a09e667f3bcd

/-- The words of `2^-26`, the end of the small path (the least binary32 above `7/16·√2`), and the
ends of the kernel for `x < 0` (the least above `161/16·√2`) and for `x > 0` (`5.5625`). -/
def wLo : Nat := 0x32800000
def wMid : Nat := 0x3f1e6455
def wNeg : Nat := 0x4163b03a
def wPos : Nat := 0x40b20000

/-- `1/2 + 2^-41`, `1/2 - 2^-41`. -/
def wHalfP : Nat := 0x3fe0000000001000
def wHalfM : Nat := 0x3fdfffffffffe000

/-! ## The model -/

/-- `t ≈ a/√2`. -/
noncomputable def tM (m : Mode) (w : BitVec 32) : Binary64 := mul64M m (extM m (erfA w)) (f64w wK)

/-- `erf t` for `t ≤ 7/16`. -/
noncomputable def erfSmall (m : Mode) (z : Binary64) : Binary64 :=
  mul64M m z (hornerM m (mul64M m z z) smallQ)

/-- The cell of `z` from its word: `⌊16z⌋ - 7` for `7/16 ≤ z < 161/16`. -/
def idx (w : BitVec 64) : BitVec 32 :=
  (((w &&& 0xfffffffffffff#64) ||| 0x10000000000000#64) >>>
    ((1071#64 - (w >>> 52)).toNat % 64)).setWidth 32 - 7#32

/-- `erfcx z` for `7/16 ≤ z < 161/16`. -/
noncomputable def cellM (m : Mode) (z : Binary64) : Binary64 :=
  let i := idx (bits64 z)
  hornerM m (sub64M m z (f64w (erfTab Erfc.F32.Data.words.C i)))
    (Erfc.F32.Data.words.T.map fun T => erfTab T i)

/-- `Φ(-a)`. -/
noncomputable def bigM (m : Mode) (w : BitVec 32) : Binary64 :=
  mul64M m (mul64M m (expE T512 m (hsqM m w)) (cellM m (tM m w))) (f64w wHalf)

/-- The kernel on the word `ux` of `x`. -/
noncomputable def ndtrK (m : Mode) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < wMid then
    if ax.toNat < wLo then
      if ax = 0#32 then f64w wHalf
      else if ux.toNat < 0x80000000 then f64w wHalfP else f64w wHalfM
    else
      let e := mul64M m (erfSmall m (tM m ax)) (f64w wHalf)
      if ux.toNat < 0x80000000 then add64M m (f64w wHalf) e else sub64M m (f64w wHalf) e
  else if ax.toNat < (if ux.toNat < 0x80000000 then BitVec.ofNat 32 wPos
      else BitVec.ofNat 32 wNeg).toNat then
    let r := bigM m ax
    if ux.toNat < 0x80000000 then sub64M m (f64w Erfc.wOne) r else r
  else if ux.toNat < 0x80000000 then f64w Erf.wOneM else f64w Erfc.wTiny64

/-! ## The program -/

/-- `t`, on `w` in front of the context. -/
def tIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 := .mul64 (.ext (.ofBits (v# 0))) (.f64 wK)

/-- `erfSmall`, on `z`. -/
def erfSmallIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (hornerIR (v# 0) smallQ))

/-- `idx`, on the word in front of the context. -/
def idxIR {Γ : List Ty} : Exp (.u64 :: Γ) .u32 :=
  .isub (.trunc (.shrv (.or (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
    (.isub (.word 1071#64) (.shr (v# 0) 52)))) (.word 7#32)

/-- `cellM`, on `z`. -/
def cellIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- i: [i, z, …]
  .let_ "i" (.let_ "" (.bits64 (v# 0)) idxIR) <|
  -- h: [h, i, z, …]
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" Erfc.F32.Data.words.C (v# 0)))) <|
  hornerTIR (v# 0) (v# 1) Erfc.F32.Data.words.T

/-- `bigM`, on `w`. -/
def bigIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- P: [P, w, …]
  .let_ "P" (.let_ "" tIR cellIR) <|
  -- E: [E, P, w, …]
  .let_ "E" (.let_ "" (.let_ "" (v# 1) hsqIR) (expEIR T512)) <|
  .mul64 (.mul64 (v# 0) (v# 1)) (.f64 wHalf)

/-- The kernel, in the context `[ux, …]`. -/
def ndtrIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- ax: [ax, ux, …]
  .let_ "e" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wMid)))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 32 wLo)))
      (.opq64 (.ite (.eq (v# 0) (.word 0#32)) (.f64 wHalf)
        (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 wHalfP) (.f64 wHalfM))))
      -- e: [e, ax, ux, …]
      (.let_ "" (.mul64 (.let_ "" tIR erfSmallIR) (.f64 wHalf))
        (.ite (.ult (v# 2) (.word 0x80000000#32))
          (.add64 (.f64 wHalf) (v# 0)) (.sub64 (.f64 wHalf) (v# 0)))))
    (.ite (.ult (v# 0) (.ite (.ult (v# 1) (.word 0x80000000#32))
        (.word (BitVec.ofNat 32 wPos)) (.word (BitVec.ofNat 32 wNeg))))
      -- r: [r, ax, ux, …]
      (.let_ "" bigIR
        (.ite (.ult (v# 2) (.word 0x80000000#32)) (.sub64 (.f64 Erfc.wOne) (v# 0)) (v# 0)))
      (.opq64 (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 Erf.wOneM) (.f64 Erfc.wTiny64))))

theorem cellIR_evalM (m : Mode) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (cellIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons z ρ) = cellM m z := by
  simp only [cellIR, idxIR, Exp.evalM, Env.get, hornerTIR_evalM]
  rfl

theorem bigIR_evalM (m : Mode) {Γ : List Ty} (w : BitVec 32) (ρ : Env Γ) :
    (bigIR (Γ := Γ)).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = bigM m w := by
  simp only [bigIR, tIR, Exp.evalM, Env.get, cellIR_evalM, hsqIR_evalM, expEIR_evalM]
  rfl

theorem ndtrIR_evalM : KerIR ndtrK ndtrIR := by
  intro m ux x
  simp only [ndtrIR, erfSmallIR, tIR, Exp.evalM, Env.get, bigIR_evalM, hornerIR_evalM,
    decide_eq_true_eq]
  rfl

/-- The shape of `ndtrf`: `Φ(+∞) = 1`, `Φ(-∞) = +0`, `Φ(±0) = 1/2`. -/
def shape : Shape where
  even := false
  wp := 0x3f800000#32
  wm := 0#32
  w0 := some 0x3f000000#32
  ovf := false

end Mathri.Special.Ndtr
