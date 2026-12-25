/-
The binary32 `shi` as a MathriIR program and its Lean model in the rounding mode `m`. `Shi` is odd: the
kernel (`valM`) works on `a = |x|`, in binary64,

    0 < a < 12:           y = (2^18·a)·S(a·a/512)          23 terms of the series, a·a exact
    12 ≤ a < 93.9479…:    y = E·P(12/a - 9/16)/a           E = e^a (Mathri.Exp.expE), degree 14
    a ≥ 93.9479…:         y = 2^200                        which rounds to +∞

and takes the sign of `x` before the last rounding. `±0` and `±∞` give themselves, NaN NaN.
-/
module

public import Mathri.Special.Shi.F32.Far
public import Mathri.Special.Shi.F32.P0.Data
public import Mathri.Special.Dawson.F32.Fn
public import Mathri.Exp.F64.AnyMode.Sum
public import Mathri.Exp2.F64.AnyMode.Data

@[expose] public section

namespace Mathri.Special.Shi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (erfA)
open Mathri.Special.Dawson (sgnF)
open Mathri.Special.Shi.F32.P0.Data (S P)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- `12` and the first `|x|` that overflows, as binary32 words. -/
def wFar : Nat := 0x41400000
def wOver : Nat := 0x42bbe555

/-- `2^18`, `2^-9`, `12`, `9/16` and `2^200`. -/
def w18 : Nat := 0x4110000000000000
def wm9 : Nat := 0x3f60000000000000
def w12 : Nat := 0x4028000000000000
def wC : Nat := 0x3fe2000000000000
def wBig : Nat := 0x4c70000000000000

/-- The binary64 value on `a`, from its word `ax`. -/
noncomputable def valM (m : Mode) (ax : BitVec 32) : Binary64 :=
  let za := extM m (erfA ax)
  if ax.toNat < wFar then
    mul64M m (mul64M m za (f64w w18)) (hornerM m (mul64M m (mul64M m za za) (f64w wm9)) S)
  else if ax.toNat < wOver then farM m w12 wC P za (Mathri.Exp.expE T512 m za)
  else f64w wBig

/-- `valM`, on `[ax, …]`. -/
def valIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ax, …]
  .let_ "" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 wFar)))
    (.let_ "" (.mul64 (.mul64 (v# 0) (v# 0)) (.f64 wm9))
      (.mul64 (.mul64 (v# 1) (.f64 w18)) (hornerIR (v# 0) S)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wOver)))
      (.let_ "" (Mathri.Exp.expEIR T512) (farIR w12 wC P))
      (.f64 wBig))

theorem valIR_evalM (m : Mode) {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    valIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = valM m ax := by
  simp only [valIR, Exp.evalM, Env.get, farIR_evalM, hornerIR_evalM, Mathri.Exp.expEIR_evalM, valM,
    decide_eq_true_eq]
  rfl

/-- The shell of the program: `K` on the word of `|x|`, for finite `x ≠ 0`. -/
noncomputable def shellF (m : Mode) (K : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then x
    else rndM m (sgnF ux (K (ux &&& 0x7fffffff#32)))
  else
    if ux &&& 0x7fffffff#32 = 0x7f800000#32 then x
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The program around the kernel `k` (in the context `[ax, ux, x]`). -/
def shellFn (k : Exp [.u32, .u32, .f32] .f64) (name : String) : Fn1 := ⟨name,
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
      (.rnd (.let_ "" (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) k)
        (.ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))))))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) (v# 1)
      (.ofBits (.word 0x7fc00000#32))))⟩

/-- **The program in the mode `m` is the model**, when `k` evaluates to `K`. -/
theorem shellFn_runM (m : Mode) {K : BitVec 32 → Binary64} {k : Exp [.u32, .u32, .f32] .f64}
    (hk : ∀ (ax ux : BitVec 32) (x : Binary32),
      k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) = K ax)
    (name : String) (x : Binary32) : (shellFn k name).runM m x = shellF m K x := by
  unfold shellFn Fn1.runM shellF sgnF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hk]
  rfl

end Mathri.Special.Shi
