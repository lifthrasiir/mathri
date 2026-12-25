/-
The binary64 `log_ndtr` as a MathriIR program and its Lean model, in round-to-nearest, on `a = |x|`,
with `H = erfcx(C·a)/2`, `C ≈ 1/√2`:

    a < 2^-60:                y = -log 2
    0 < x < 7/8:              w = exp(-(a·(a/2)))·H,                       y = log1p(-w)
    7/8 ≤ x < 39:             (a/2)² = Xh + Xl  (`Mathri.Erfc.c64Sq`),
                              w = exp(-2·Xh)·((1 + t·(1 + t·(1/2 + t·C3)))·H),  t = -2·Xl,
                              y = log1p(-w)
    39 ≤ x:                   y = -0
    x < 0:                    y = log H - a·(a/2)                          (no cancellation)
    x = -0x1.6a09e667f3bccp+512:  y = -(2^1024 - 2^972)
    x < -0x1.6a09e667f3bccp+512:  y = -∞
    +∞ → +0, -∞ → -∞, NaN → NaN

`erfcx`, `exp`, `log1p` and `log` are the bodies of proved binary64 programs, called as functions;
the model takes any four functions `X`, `E`, `L1`, `L`. No FMA.
-/
module

public import Mathri.Special.Erfcx.F64.Fn
public import Mathri.Special.LogNdtr.F32.P0.Fn

@[expose] public section

namespace Mathri.Special.LogNdtr

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc (c64Sq)
open Mathri.Special.Erfcx (expQ)

/-- `-log 2`, `-0`, `-(2^1024 - 2^972)`. -/
def wNLn2 : Nat := 0xbfe62e42fefa39ef
def wNZero : Nat := 0x8000000000000000
def wNLast : Nat := 0xffeffffffffffffe

/-- `2^-60`, `7/8`, `39` and `0x1.6a09e667f3bccp+512` as words. -/
def w60 : Nat := 0x3c30000000000000
def w78 : Nat := 0x3fec000000000000
def w39 : Nat := 0x4043800000000000
def wEnd64 : Nat := 0x5ff6a09e667f3bcc

/-! ## The model -/

/-- `erfcx(a/√2)/2`. -/
noncomputable def halfM (X : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  mul64M .nearest (X (mul64M .nearest a (f64w wC))) (f64w wHalf)

/-- `Φ(-a)` for `a < 7/8`. -/
noncomputable def phiSM (X E : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  mul64M .nearest (E (-(mul64M .nearest a (mul64M .nearest a (f64w wHalf))))) (halfM X a)

/-- `Φ(-a)` for `7/8 ≤ a < 39`. -/
noncomputable def phiBM (X E : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  let Q := c64Sq .nearest (mul64M .nearest a (f64w wHalf))
  let t := -(add64M .nearest Q.2 Q.2)
  mul64M .nearest (E (-(add64M .nearest Q.1 Q.1))) (mul64M .nearest
    (add64M .nearest (f64w Erfcx.wOne) (mul64M .nearest t (hornerM .nearest t expQ))) (halfM X a))

/-- `x < 0`. -/
noncomputable def negM (X L : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  sub64M .nearest (L (halfM X a)) (mul64M .nearest a (mul64M .nearest a (f64w wHalf)))

/-- The model of `mathri_log_ndtr_p5`. -/
noncomputable def ln64F (X E L1 L : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < w60 then f64w wNLn2
    else if ux.toNat < 0x8000000000000000 then
      if ax.toNat < w78 then L1 (-(phiSM X E x))
      else if ax.toNat < w39 then L1 (-(phiBM X E x)) else f64w wNZero
    else if ax.toNat < wEnd64 then negM X L (-x)
    else if ax.toNat = wEnd64 then f64w wNLast else f64w 0xfff0000000000000
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0xfff0000000000000)
  else f64w 0x7ff8000000000000

/-! ## The program -/

/-- `halfM`, on `a`. -/
def halfIR (X : Fn1D) {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .mul64 (call1 "log_ndtr_erfcx" X (.mul64 a (.f64 wC))) (.f64 wHalf)

/-- `phiSM`, on `[a, …]`. -/
def phiSIR (X E : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (call1 "log_ndtr_exp" E (.neg64 (.mul64 (v# 0) (.mul64 (v# 0) (.f64 wHalf)))))
    (halfIR X (v# 0))

/-- `phiBM`, on `[a, …]`. -/
def phiBIR (X E : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- h: [h, a, …]
  .let_ "h" (.mul64 (v# 0) (.f64 wHalf)) <|
  -- xh: [xh, h, a, …]
  .let_ "xh" (NoFma.hiIR (v# 0) 27) <|
  -- xl: [xl, xh, h, a, …]
  .let_ "xl" (.sub64 (v# 1) (v# 0)) <|
  -- Xh: [Xh, xl, xh, h, a, …]
  .let_ "Xh" (.mul64 (v# 1) (v# 1)) <|
  -- Xl: [Xl, Xh, xl, xh, h, a, …]
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  -- t: [t, Xl, Xh, xl, xh, h, a, …]
  .let_ "t" (.neg64 (.add64 (v# 0) (v# 0))) <|
  .mul64 (call1 "log_ndtr_exp" E (.neg64 (.add64 (v# 2) (v# 2))))
    (.mul64 (.add64 (.f64 Erfcx.wOne) (.mul64 (v# 0) (hornerIR (v# 0) expQ))) (halfIR X (v# 6)))

/-- `negM`, on `[a, …]`. -/
def negIR (X L : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .sub64 (call1 "log_ndtr_log" L (halfIR X (v# 0))) (.mul64 (v# 0) (.mul64 (v# 0) (.f64 wHalf)))

theorem phiSIR_evalM (X E : Fn1D) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (phiSIR X E (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      phiSM X.run E.run a := by
  unfold phiSIR phiSM halfIR halfM
  simp only [Exp.evalM, Env.get, call1_evalM]

theorem phiBIR_evalM (X E : Fn1D) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (phiBIR X E (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      phiBM X.run E.run a := by
  unfold phiBIR phiBM halfIR halfM c64Sq
  simp only [Exp.evalM, Env.get, hornerIR_evalM, call1_evalM]
  rfl

theorem negIR_evalM (X L : Fn1D) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    (negIR X L (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) =
      negM X.run L.run a := by
  unfold negIR negM halfIR halfM
  simp only [Exp.evalM, Env.get, call1_evalM]

/-- The program. -/
def ln64IR (X E L1 L : Fn1D) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w60))) (.f64 wNLn2)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w78)))
          (call1 "log_ndtr_log1p" L1 (.neg64 (.let_ "" (v# 2) (phiSIR X E))))
          (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w39)))
            (call1 "log_ndtr_log1p" L1 (.neg64 (.let_ "" (v# 2) (phiBIR X E))))
            (.ofBits64 (.word (BitVec.ofNat 64 wNZero)))))
        (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wEnd64))) (.let_ "" (.neg64 (v# 2)) (negIR X L))
          (.ite (.eq (v# 0) (.word (BitVec.ofNat 64 wEnd64))) (.f64 wNLast)
            (.ofBits64 (.word 0xfff0000000000000#64))))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.ofBits64 (.word 0xfff0000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

def ln64Fn (X E L1 L : Fn1D) (name : String) : Fn1D := ⟨name, ln64IR X E L1 L⟩

/-- **The program is the model.** -/
theorem ln64Fn_run (X E L1 L : Fn1D) (name : String) (x : Binary64) :
    (ln64Fn X E L1 L name).run x = ln64F X.run E.run L1.run L.run x := by
  rw [← Fn1D.runM_nearest]
  unfold ln64Fn Fn1D.runM ln64IR ln64F
  simp only [Exp.evalM, Env.get, phiSIR_evalM, phiBIR_evalM, negIR_evalM, call1_evalM,
    decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 w60).toNat = w60 from rfl,
    show (BitVec.ofNat 64 w78).toNat = w78 from rfl, show (BitVec.ofNat 64 w39).toNat = w39 from rfl,
    show (BitVec.ofNat 64 wNZero).toNat = wNZero from rfl,
    show (BitVec.ofNat 64 wEnd64).toNat = wEnd64 from rfl]

end Mathri.Special.LogNdtr
