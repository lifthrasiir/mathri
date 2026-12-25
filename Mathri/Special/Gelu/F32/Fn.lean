/-
The core of `geluf` (`Mathri.Special.Silu.F32.Gate`): `S(x) = Φ(x)` on `a = |x| < 14.375`, in binary64, every
operation rounding in the caller's mode:

    X = -(a/2·a)              exact
    E = e^X                   `exp`'s table and polynomial of every mode (`Mathri.Exp.expE`)
    t = a·(1/√2)
    i = ⌊16t⌋                 from the bits of `t + 16`
    h = t - C[i]              exact
    K = (E·P_i(h))/2          P_i ≈ erfcx, degree 8, Horner's scheme; K ≈ Φ(-a) = e^(-a²/2)·erfcx(t)/2
    S = K for x < 0, 1 - K for x > 0
-/
module

public import Mathri.Special.Silu.F32.Gate
public import Mathri.Erfc.F32.Fn

@[expose] public section

namespace Mathri.Special.Gelu

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Special.Silu (CoreOK)
open Mathri.Exp10m1 (hornerM)
open Mathri.Erf (erfTab hornerTIR hornerTIR_evalM)
open Mathri.Erfc (ErfcWords)

/-- `1`, `1/2`, `16` and `1/√2` in binary64. -/
def wOne : Nat := 0x3ff0000000000000
def wHalf : Nat := 0x3fe0000000000000
def wSix : Nat := 0x4030000000000000
def wRS2 : Nat := 0x3fe6a09e667f3bcd

/-- `geluf` runs its core for `-14.375 < x < 6`. -/
def wB : Nat := 0x40c00000
def wE : Nat := 0x41660000

/-- The cell of `t`, from the bits of `t + 16`. -/
def cellIdx (m : Mode) (t : Binary64) : BitVec 32 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m t (f64w wSix))) >>> 44).setWidth 32) &&&
    0xff#32

/-- `P_i(t - C[i])`. -/
def geluP (m : Mode) (W : ErfcWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  hornerM m (sub64M m t (f64w (erfTab W.C i))) (W.T.map fun T => erfTab T i)

/-- `K ≈ Φ(-a)` of the binary64 `a`. -/
noncomputable def geluK (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode) (za : Binary64) :
    Binary64 :=
  let E := Exp.expE TE m (-(mul64M m (mul64M m za (f64w wHalf)) za))
  let t := mul64M m za (f64w wRS2)
  mul64M m (mul64M m E (geluP m W t (cellIdx m t))) (f64w wHalf)

/-- The core's model: `p` for `x ≥ 0`, `ax` the word of `|x|`. -/
noncomputable def geluC (TE : List (BitVec 64)) (W : ErfcWords) (m : Mode) (p : Bool)
    (ax : BitVec 32) : Binary64 :=
  let K := geluK TE W m (extM m (ExecFloat.Binary.ofNatBits ax.toNat))
  let R := sub64M m (f64w wOne) K
  if p = true then R else K

/-- `K`, on `a` in front of the context. -/
def geluKIR (TE : List (BitVec 64)) (W : ErfcWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- t: [t, za, …]
  .let_ "t" (.mul64 (v# 0) (.f64 wRS2)) <|
  -- i: [i, t, za, …]
  .let_ "i" (.and (.trunc (.shr (.bits64 (.add64 (v# 0) (.f64 wSix))) 44)) (.word 0xff#32)) <|
  -- h: [h, i, t, za, …]
  .let_ "h" (.sub64 (v# 1) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- P: [P, h, i, t, za, …]
  .let_ "P" (hornerTIR (v# 0) (v# 1) W.T) <|
  -- E: [E, P, …]
  .let_ "E" (.let_ "" (.neg64 (.mul64 (.mul64 (v# 4) (.f64 wHalf)) (v# 4))) (Exp.expEIR TE)) <|
  .mul64 (.mul64 (v# 0) (v# 1)) (.f64 wHalf)

/-- The core's program. -/
def geluCIR (TE : List (BitVec 64)) (W : ErfcWords) : Exp [.bool, .u32, .u32, .f32] .f64 :=
  -- K: [K, p, ax, ux, x]
  .let_ "K" (.let_ "" (.ext (.ofBits (v# 1))) (geluKIR TE W)) <|
  -- R: [R, K, p, …]
  .let_ "R" (.sub64 (.f64 wOne) (v# 0)) <|
  .ite (v# 2) (v# 0) (v# 1)

theorem geluCIR_ok (TE : List (BitVec 64)) (W : ErfcWords) :
    CoreOK (geluCIR TE W) (geluC TE W) := by
  intro m p ax ux x
  simp only [geluCIR, geluKIR, Exp.evalM, Env.get, Exp.expEIR_evalM, hornerTIR_evalM, geluC, geluK,
    geluP, cellIdx]
  rfl

end Mathri.Special.Gelu
