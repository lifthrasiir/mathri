/-
The binary32 `dawson` as a MathriIR program and its Lean model in the rounding mode `m`, every
operation rounding in the caller's mode. `F` is odd: the kernel (`valM`) works on `a = |x|`,

    0 < a < 2^-13:            y = a·(1 - 2^-40)          (the cell below a)
    a < 7/16:                 y = a·Q(a·a)               13 terms of the series, a·a exact
    7/16 ≤ a < 10.0625:       y = P_i(a - C[i])          cells of degree 8, i = ⌊16a⌋ - 7
    a ≥ 10.0625:              y = (1/2)/a·A(32/(a·a))    13 terms of the asymptotic expansion, the
                                                         first 1 + 2^-52

and takes the sign of `x` before the last rounding. `±0` and `±∞` give `±0`, NaN NaN.
-/
module

public import Mathri.Special.Erfcx.F32.Fn

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (erfIdx erfA)
open Mathri.Erfc (ErfcWords erfcTabM wTiny)
open Mathri.Special.Erfcx (cellIR cellIR_evalM w32)

/-- `2^-13`, as a word. -/
def wNear : Nat := 0x39000000

/-- `1 - 2^-40` and `1/2`. -/
def wBelow : Nat := 0x3fefffffffffe000
def wHalf : Nat := 0x3fe0000000000000

/-- The coefficients `(2k-1)!!/64^k`, exact, with `1 + 2^-52` for `1`. -/
def asymP : List Nat :=
  [0x3ff0000000000001, 0x3f90000000000000, 0x3f48000000000000, 0x3f0e000000000000,
   0x3eda400000000000, 0x3ead880000000000, 0x3e844d8000000000, 0x3e607ef800000000,
   0x3e3eee1100000000, 0x3e206e7908000000, 0x3e03832fb9800000, 0x3de99c2ea3780000,
   0x3dd26841857e4000]

/-! ## The model -/

/-- `a ≥ 10.0625`. -/
def farM (m : Mode) (za : Binary64) : Binary64 :=
  mul64M m (div64M m (f64w wHalf) za) (hornerM m (div64M m (f64w w32) (mul64M m za za)) asymP)

/-- The binary64 value on `a`, from its word `ax`. -/
def valM (m : Mode) (Q : List Nat) (W : ErfcWords) (ax : BitVec 32) : Binary64 :=
  let za := extM m (erfA ax)
  if ax.toNat < Erf.wSmall then
    if ax.toNat < wNear then mul64M m za (f64w wBelow)
    else mul64M m za (hornerM m (mul64M m za za) Q)
  else if ax.toNat < wTiny then erfcTabM m W za (erfIdx ax)
  else farM m za

/-- The sign of `x` on `y`. -/
def sgnF (ux : BitVec 32) (y : Binary64) : Binary64 := if ux.toNat < 0x80000000 then y else -y

/-- The shell of the program: `K` on the word of `|x|`, for finite `x ≠ 0`. -/
def shellF (m : Mode) (K : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then x
    else rndM m (sgnF ux (K (ux &&& 0x7fffffff#32)))
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0x80000000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- `farM`, on `[za, …]`. -/
def farIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "" (.div64 (.f64 w32) (.mul64 (v# 0) (v# 0))) <|
  .mul64 (.div64 (.f64 wHalf) (v# 1)) (hornerIR (v# 0) asymP)

/-- `valM`, on `[ax, …]`. -/
def valIR (Q : List Nat) (W : ErfcWords) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ax, …]
  .let_ "" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 1) (.word (BitVec.ofNat 32 Erf.wSmall)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wNear))) (.mul64 (v# 0) (.f64 wBelow))
      (.let_ "" (.mul64 (v# 0) (v# 0)) (.mul64 (v# 1) (hornerIR (v# 0) Q))))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wTiny))) (cellIR W) farIR)

theorem valIR_evalM (m : Mode) (Q : List Nat) (W : ErfcWords) {Γ : List Ty} (ax : BitVec 32)
    (ρ : Env Γ) :
    (valIR Q W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax ρ) = valM m Q W ax := by
  simp only [valIR, farIR, Exp.evalM, Env.get, cellIR_evalM, hornerIR_evalM, valM, farM,
    decide_eq_true_eq]
  rfl

/-- The program around the kernel `k` (in the context `[ax, ux, x]`). -/
def shellFn (k : Exp [.u32, .u32, .f32] .f64) (name : String) : Fn1 := ⟨name,
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (v# 1)
      (.rnd (.let_ "" (.let_ "" (.and (v# 0) (.word 0x7fffffff#32)) k)
        (.ite (.ult (v# 1) (.word 0x80000000#32)) (v# 0) (.neg64 (v# 0))))))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x00000000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0x80000000#32))
        (.ofBits (.word 0x7fc00000#32)))))⟩

/-- **The program in the mode `m` is the model**, when `k` evaluates to `K`. -/
theorem shellFn_runM (m : Mode) {K : BitVec 32 → Binary64} {k : Exp [.u32, .u32, .f32] .f64}
    (hk : ∀ (ax ux : BitVec 32) (x : Binary32),
      k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ax (.cons ux (.cons x .nil))) = K ax)
    (name : String) (x : Binary32) : (shellFn k name).runM m x = shellF m K x := by
  unfold shellFn Fn1.runM shellF sgnF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hk]
  rfl

end Mathri.Special.Dawson
