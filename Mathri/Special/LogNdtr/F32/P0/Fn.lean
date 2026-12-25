/-
The binary32 `log_ndtr` as a MathriIR program and its Lean model, in round-to-nearest, on `a = |x|`:

    x ≥ 14.25:            y = -2^-200                                      (-0)
    -30 < x < 14.25:      w = erfc(C·a)/2                                  C ≈ 1/√2
                          y = log(1 - w)   (x ≥ 0),   log w   (x < 0)
    x ≤ -30:              u = 1/(a·a),  q = (C'/a)·(1 - u·(1 - 3u))        C' ≈ 1/√(2π)
                          y = log q - (a·a)/2                              a·a exact
    x = -0x1.6a09e6p+64:  y = -(the largest binary32)
    x < -0x1.6a09e6p+64:  y = -2^200                                       (-∞)

`erfc`, `log(1 + ·)` and `log` are the bodies of proved binary64 programs, called as functions; the
model takes any three functions `E`, `L1`, `L`. The result is `rnd(y)`.
-/
module

public import Mathri.IR.Mode64
public import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `1/√2` and `1/√(2π)` rounded to binary64. -/
def wC : Nat := 0x3fe6a09e667f3bcd
def wC' : Nat := 0x3fd9884533d43651

/-- `1/2`, `1` and `3`. -/
def wHalf : Nat := 0x3fe0000000000000
def wOne : Nat := 0x3ff0000000000000
def wThree : Nat := 0x4008000000000000

/-- `-2^-200`, `-(2^128 - 2^104)` and `-2^200`. -/
def wNTiny : Nat := 0xb370000000000000
def wNMax : Nat := 0xc7efffffe0000000
def wNBig : Nat := 0xcc70000000000000

/-- `14.25`, `30` and `0x1.6a09e6p+64` as words. -/
def wTop : Nat := 0x41640000
def wFar : Nat := 0x41f00000
def wEnd : Nat := 0x5fb504f3

/-! ## The model -/

/-- `erfc(a/√2)/2`. -/
def tailM (E : Binary64 → Binary64) (za : Binary64) : Binary64 :=
  mul64M .nearest (E (mul64M .nearest za (f64w wC))) (f64w wHalf)

/-- `x ≤ -30`. -/
def farM (L : Binary64 → Binary64) (za : Binary64) : Binary64 :=
  let s := mul64M .nearest za za
  let v := div64M .nearest (f64w wOne) s
  let g := sub64M .nearest (f64w wOne)
    (mul64M .nearest v (sub64M .nearest (f64w wOne) (mul64M .nearest v (f64w wThree))))
  let q := mul64M .nearest (div64M .nearest (f64w wC') za) g
  sub64M .nearest (L q) (mul64M .nearest s (f64w wHalf))

/-- The binary64 value of a finite `x`, from its word `ux`. -/
def valF (E L1 L : Binary64 → Binary64) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  let za := extM .nearest (ExecFloat.Binary.ofNatBits ax.toNat)
  if ux.toNat < 0x80000000 then
    if ax.toNat < wTop then L1 (-(tailM E za)) else f64w wNTiny
  else
    if ax.toNat < wFar then L (tailM E za)
    else if ax.toNat < wEnd then farM L za
    else if ax = BitVec.ofNat 32 wEnd then f64w wNMax else f64w wNBig

/-- The model of `mathri_log_ndtrf_p0`. -/
def lnF (E L1 L : Binary64 → Binary64) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then rndM .nearest (valF E L1 L ux)
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x00000000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-! ## The program -/

/-- A call of the body of a binary64 function of one argument. -/
def call1 (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) name .dontCare f.body (.tcons a .tnil)

theorem call1_evalM (name : String) (f : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (call1 name f a).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      f.run (a.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  rw [← Fn1D.runM_nearest]
  simp only [call1, Exp.evalM, Env.pushT, Fn1D.runM]
  rfl

/-- `tailM`, on `[za, …]`. -/
def tailIR (E : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (call1 "log_ndtrf_erfc_frame" E (.mul64 (v# 0) (.f64 wC))) (.f64 wHalf)

/-- `farM`, on `[za, …]`. -/
def farIR (L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, za, …]
  .let_ "s" (.mul64 (v# 0) (v# 0)) <|
  -- v: [v, s, za, …]
  .let_ "v" (.div64 (.f64 wOne) (v# 0)) <|
  -- g: [g, v, s, za, …]
  .let_ "g" (.sub64 (.f64 wOne) (.mul64 (v# 0) (.sub64 (.f64 wOne) (.mul64 (v# 0) (.f64 wThree))))) <|
  .sub64 (call1 "log_ndtrf_log_frame" L (.mul64 (.div64 (.f64 wC') (v# 3)) (v# 0)))
    (.mul64 (v# 2) (.f64 wHalf))

/-- The binary64 value, in the context `[ux, …]`. -/
def valIR (E L1 L : Fn1D) {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- ax: [ax, ux, …]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  -- za: [za, ax, ux, …]
  .let_ "za" (.ext (.ofBits (v# 0))) <|
  .ite (.ult (v# 2) (.word 0x80000000#32))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wTop)))
      (call1 "log_ndtrf_log1p_frame" L1 (.neg64 (tailIR E))) (.opq64 (.f64 wNTiny)))
    (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wFar))) (call1 "log_ndtrf_log_frame" L (tailIR E))
      (.ite (.ult (v# 1) (.word (BitVec.ofNat 32 wEnd))) (farIR L)
        (.opq64 (.ite (.eq (v# 1) (.word (BitVec.ofNat 32 wEnd))) (.f64 wNMax) (.f64 wNBig)))))

/-- The program. -/
def lnFn (E L1 L : Fn1D) (name : String) : Fn1 := ⟨name,
  .let_ "" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (.rnd (valIR E L1 L))
    (.ite (.eq (v# 0) (.word 0x7f800000#32))
      (.ofBits (.word 0x00000000#32))
      (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xff800000#32))
        (.ofBits (.word 0x7fc00000#32)))))⟩

/-- **The program is the model.** -/
theorem lnFn_run (E L1 L : Fn1D) (name : String) (x : Binary32) :
    (lnFn E L1 L name).run x = lnF E.run L1.run L.run x := by
  rw [← Fn1.runM_nearest]
  unfold lnFn Fn1.runM lnF valF valIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, call1_evalM, tailIR, farIR, tailM, farM, f64w]
  rfl

end Mathri.Special.LogNdtr
