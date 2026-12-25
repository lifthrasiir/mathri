/-
The binary64 `erfcx` as a MathriIR program and its Lean model, in round-to-nearest, on `|x|`:

    |x| < 2^-54:                    y = 1
    2^-54 ≤ |x| < 7/16:             y = exp(x·x)·erfc(x)
    7/16 ≤ |x|, -26.628… ≤ x < 26:  x² = Xh + Xl  (`Mathri.Erfc.c64Sq`)
                                    y = exp(Xh)·((1 + Xl·(1 + Xl·(1/2 + Xl·C3)))·erfc(x))
    26 ≤ x < 2^30:                  y = (C/x)·Q(32/(x·x))   (`Mathri.Special.Erfcx.asymM`)
    2^30 ≤ x:                       y = C/x                 C ≈ 1/√π
    x < -26.628…:                   y = +∞
    +∞ → +0, -∞ → +∞, NaN → NaN

`exp` and `erfc` are the bodies of proved binary64 programs, called as functions; the model takes any
two functions `E` and `C`. No FMA.
-/
module

public import Mathri.Special.Erfcx.F32.Asym
public import Mathri.Erfc.F64.Fn
public import Mathri.Special.LogNdtr.F32.P0.Fn

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erfc (c64Sq)
open Mathri.Special.LogNdtr (call1 call1_evalM)

/-- `1` and the coefficients of `(e^t - 1)/t`: `1`, `1/2`, `1/6`. -/
def wOne : Nat := 0x3ff0000000000000
def expQ : List Nat := [0x3ff0000000000000, 0x3fe0000000000000, 0x3fc5555555555555]

/-- `2^-54`, `7/16`, `26`, `2^30` and the first `|x|` of an overflow, as words. -/
def w54 : Nat := 0x3c90000000000000
def w716 : Nat := 0x3fdc000000000000
def w26 : Nat := 0x403a000000000000
def w230 : Nat := 0x41d0000000000000
def wOver64 : Nat := 0x403aa0f4d2e063cf

/-! ## The model -/

/-- `7/16 ≤ |x|`. -/
noncomputable def mainM (E C : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let X := c64Sq .nearest x
  mul64M .nearest (E X.1) (mul64M .nearest
    (add64M .nearest (f64w wOne) (mul64M .nearest X.2 (hornerM .nearest X.2 expQ))) (C x))

/-- `|x| < 7/16`. -/
noncomputable def smallM (E C : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  mul64M .nearest (E (mul64M .nearest x x)) (C x)

/-- The model of `mathri_erfcx_p3`. -/
noncomputable def ecF (E C : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ax.toNat < w54 then f64w wOne
    else if ax.toNat < w716 then smallM E C x
    else if ux.toNat < 0x8000000000000000 then
      if ax.toNat < w26 then mainM E C x
      else if ax.toNat < w230 then asymM .nearest x
      else div64M .nearest (f64w wISP) x
    else if ax.toNat < wOver64 then mainM E C x else f64w 0x7ff0000000000000
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w 0x7ff0000000000000)
  else f64w 0x7ff8000000000000

/-! ## The program -/

/-- `mainM`, on `[x, …]`. -/
def mainIR (E C : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- xh: [xh, x, …]
  .let_ "xh" (NoFma.hiIR (v# 0) 27) <|
  -- xl: [xl, xh, x, …]
  .let_ "xl" (.sub64 (v# 1) (v# 0)) <|
  -- Xh: [Xh, xl, xh, x, …]
  .let_ "Xh" (.mul64 (v# 1) (v# 1)) <|
  -- Xl: [Xl, Xh, xl, xh, x, …]
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  .mul64 (call1 "erfcx_exp" E (v# 1))
    (.mul64 (.add64 (.f64 wOne) (.mul64 (v# 0) (hornerIR (v# 0) expQ))) (call1 "erfcx_erfc" C (v# 4)))

theorem mainIR_evalM (E C : Fn1D) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (mainIR E C (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      mainM E.run C.run x := by
  unfold mainIR mainM c64Sq
  simp only [Exp.evalM, Env.get, hornerIR_evalM, call1_evalM]
  rfl

/-- `smallM`, on `[x, …]`. -/
def smallIR (E C : Fn1D) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .mul64 (call1 "erfcx_exp" E (.mul64 (v# 0) (v# 0))) (call1 "erfcx_erfc" C (v# 0))

theorem smallIR_evalM (E C : Fn1D) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (smallIR E C (Γ := Γ)).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x ρ) =
      smallM E.run C.run x := by
  unfold smallIR smallM
  simp only [Exp.evalM, Env.get, call1_evalM]

/-- The program. -/
def ecIR (E C : Fn1D) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w54))) (.f64 wOne)
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w716))) (.let_ "" (v# 2) (smallIR E C))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
          (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w26))) (.let_ "" (v# 2) (mainIR E C))
            (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w230))) (.let_ "" (v# 2) asymIR)
              (.div64 (.f64 wISP) (v# 2))))
          (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wOver64))) (.let_ "" (v# 2) (mainIR E C))
            (.ofBits64 (.word 0x7ff0000000000000#64))))))
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.ofBits64 (.word 0x7ff0000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

def ecFn (E C : Fn1D) (name : String) : Fn1D := ⟨name, ecIR E C⟩

/-- **The program is the model.** -/
theorem ecFn_run (E C : Fn1D) (name : String) (x : Binary64) :
    (ecFn E C name).run x = ecF E.run C.run x := by
  rw [← Fn1D.runM_nearest]
  unfold ecFn Fn1D.runM ecIR ecF
  simp only [Exp.evalM, Env.get, mainIR_evalM, smallIR_evalM, asymIR_evalM,
    decide_eq_true_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    show (BitVec.ofNat 64 w54).toNat = w54 from rfl,
    show (BitVec.ofNat 64 w716).toNat = w716 from rfl, show (BitVec.ofNat 64 w26).toNat = w26 from rfl,
    show (BitVec.ofNat 64 w230).toNat = w230 from rfl,
    show (BitVec.ofNat 64 wOver64).toNat = wOver64 from rfl]

end Mathri.Special.Erfcx
