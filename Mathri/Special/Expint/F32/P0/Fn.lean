/-
The binary32 `expint` as a MathriIR program and its Lean model in round-to-nearest. For `x < 0`,
`Ei(x) = -E₁(-x)`: the binary64 kernel of `mathri_expint_e1f_p0` (`Mathri.Special.ExpintE1.valF`) on `|x|`. For
`x > 0`, in binary64, with a binary64 `L ≈ log`:

    0 < x < 1/4, 1/2 ≤ x < 12:   y = (2^30·x)·S(x/32) + (Γ + L(x))      Γ ≈ γ, 45 terms of the series
    1/4 ≤ x < 1/2:               y = ((x - zh) - zl)·R(4x - 3/2)        zh + zl ≈ 0.3725…, the zero of Ei
    12 ≤ x < 93.2471…:           y = E·P(12/x - 9/16)/x                 E = e^x, degree 14
    x ≥ 93.2471…:                y = 2^200                              which rounds to +∞

and one rounding to binary32. `±0` give `-∞`, `-∞` gives `-0`, `+∞` gives `+∞`, and NaN gives NaN.
-/
module

public import Mathri.Special.ExpintE1.F32.P0.Fn
public import Mathri.Special.Expint.F32.P0.Data

@[expose] public section

namespace Mathri.Special.Expint

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Special.LogNdtr (call1 call1_evalM)
open Mathri.Special.Shi (farM farIR farIR_evalM)
open Mathri.Special.Expint.F32.P0.Data (S wG wZH wZL R P)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `1/4`, `1/2`, `12` and the first `x` that overflows, as binary32 words. -/
def wQuarter : Nat := 0x3e800000
def wHalf : Nat := 0x3f000000
def wFar : Nat := 0x41400000
def wOver : Nat := 0x42ba7e90

/-- `2^30`, `1/32`, `4`, `3/2`, `12`, `9/16` and `2^200`. -/
def w30 : Nat := 0x41d0000000000000
def wm5 : Nat := 0x3fa0000000000000
def wFour : Nat := 0x4010000000000000
def w32 : Nat := 0x3ff8000000000000
def w12 : Nat := 0x4028000000000000
def wC : Nat := 0x3fe2000000000000
def wBig : Nat := 0x4c70000000000000

/-- The series. -/
def serM (L : Binary64 → Binary64) (za : Binary64) : Binary64 :=
  add64M .nearest
    (mul64M .nearest (mul64M .nearest za (f64w w30))
      (hornerM .nearest (mul64M .nearest za (f64w wm5)) S))
    (add64M .nearest (f64w wG) (L za))

/-- Around the zero. -/
def zeroM (za : Binary64) : Binary64 :=
  mul64M .nearest (sub64M .nearest (sub64M .nearest za (f64w wZH)) (f64w wZL))
    (hornerM .nearest (sub64M .nearest (mul64M .nearest za (f64w wFour)) (f64w w32)) R)

/-- The binary64 value on `x > 0`, from its word `ux`. -/
noncomputable def posM (L : Binary64 → Binary64) (ux : BitVec 32) : Binary64 :=
  let za := extM .nearest (ExecFloat.Binary.ofNatBits ux.toNat)
  if ux.toNat < wFar then
    if ux.toNat < wQuarter then serM L za
    else if ux.toNat < wHalf then zeroM za
    else serM L za
  else if ux.toNat < wOver then farM .nearest w12 wC P za (Mathri.Exp.expE T512 .nearest za)
  else f64w wBig

/-- The model of `mathri_expintf_p0`. -/
noncomputable def eiF (L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if ax = 0#32 then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else if ax.toNat < (0x7f800000#32).toNat then
    if ux.toNat < 0x80000000 then rndM .nearest (posM L ux)
    else rndM .nearest (-(Mathri.Special.ExpintE1.valF L ax))
  else if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x80000000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- `serM`, on `[za, …]`. -/
def serIR (L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (v# 0) (.f64 wm5)) <|
  .add64 (.mul64 (.mul64 (v# 1) (.f64 w30)) (hornerIR (v# 0) S))
    (.add64 (.f64 wG) (call1 "expintf_log" L (v# 1)))

/-- `zeroM`, on `[za, …]`. -/
def zeroIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.sub64 (.mul64 (v# 0) (.f64 wFour)) (.f64 w32)) <|
  .mul64 (.sub64 (.sub64 (v# 1) (.f64 wZH)) (.f64 wZL)) (hornerIR (v# 0) R)

/-- `posM`, on `[ux, …]`. -/
def posIR (L : Fn1D) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ux, …]
  .let_ "" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wFar)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wQuarter))) (serIR L)
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wHalf))) zeroIR (serIR L)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wOver)))
      (.let_ "" (Mathri.Exp.expEIR T512) (farIR w12 wC P))
      (.opq64 (.f64 wBig)))

/-- The program. -/
def eiFn (L : Fn1D) (name : String) : Fn1 := ⟨name,
  .let_ "ux" (.bits (v# 0)) <|
  -- ax: [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.eq (v# 0) (.word 0#32)) (.ofBits (.word 0xff800000#32))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ite (.ult (v# 1) (.word 0x80000000#32)) (.rnd (.let_ "" (v# 1) (posIR L)))
        (.rnd (.neg64 (Mathri.Special.ExpintE1.valIR L))))
      (.ite (.eq (v# 1) (.word 0x7f800000#32)) (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 1) (.word 0xff800000#32)) (.ofBits (.word 0x80000000#32))
          (.ofBits (.word 0x7fc00000#32)))))⟩

theorem eiFn_run (L : Fn1D) (name : String) (x : Binary32) : (eiFn L name).run x = eiF L.run x := by
  rw [← Fn1.runM_nearest]
  unfold eiFn Fn1.runM eiF posM serM zeroM Mathri.Special.ExpintE1.valF Mathri.Special.ExpintE1.nearM
  simp only [posIR, serIR, zeroIR, Mathri.Special.ExpintE1.valIR, Mathri.Special.ExpintE1.nearIR, Exp.evalM, Env.get,
    call1_evalM, hornerIR_evalM, farIR_evalM, Mathri.Exp.expEIR_evalM, decide_eq_true_eq]
  rfl

end Mathri.Special.Expint
