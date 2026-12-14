/-
The binary64 `acosh_p0` as a MathriIR program, and its Lean model. On the word `ux` of `x`:

    ux < 0x3ff0000000000000 (+0 ≤ x < 1)            → NaN
    ux = 0x3ff0000000000000 (x = 1)                  → +0
    ux < 0x4180000000000000 (1 < x < 2^25)          → log(th + tl)     th + tl ≈ x + √(x² - 1)
    ux < 0x7ff0000000000000 (2^25 ≤ x < ∞)          → log x + RN(log 2)
    ux = 0x7ff0000000000000 (+∞)                     → x
    otherwise (NaN, negative x, -0, -∞)              → NaN

`acosh x = log(2x) - O(x^-2)`. Both logarithms run the kernel of `Mathri.Asinh.F64.Kernel` once:
`lnAddF x c ≈ log x + c` on `(x, c) = (th, tl/th)` (`lnDD`) or `(x, LH)`. The program needs FMA.
-/
module

public import Mathri.Asinh.F64.Fn
public import Mathri.Asinh.F64.AcoshRed

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-! ## The Lean model -/

/-- The arguments `(c, x)` of `lnAddF` for `acosh x`. -/
def acoshArg (x : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then ((acoshT false x).2 / (acoshT false x).1, (acoshT false x).1)
  else (d64 wLnH, x)

/-- `acosh x`, for a finite `x > 1`. -/
def acoshKF (W : L64Words) (x : Binary64) : Binary64 :=
  lnAddF W (acoshArg x).2 (acoshArg x).1

/-- `acosh`. -/
def acosh64F (W : L64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < 0x7ff0000000000000 then
    if (F64.bits64 x).toNat < 0x3ff0000000000001 then
      if (F64.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else acoshKF W x
  else if (F64.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-! ## The program -/

/-- The arguments `(c, x)`, on `[x, …]`. -/
def acoshArgIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack (acoshTIR false) (.tcons (.div64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil)))
    (.tcons (.f64 wLnH) (.tcons (v# 0) .tnil))

/-- `acosh x`, on `[x, …]`. -/
def acoshKIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack acoshArgIR (lnAddIR W)

/-- `acosh`. -/
def acosh64IR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x]
  .let_ (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) (.f64 0))
      (.let_ (v# 1) (acoshKIR W)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-! ## The program computes the model -/

private theorem acoshArgIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    acoshArgIR.evalP pool (.cons x ρ) = ((acoshArg x).1, (acoshArg x).2, ()) := by
  unfold acoshArgIR acoshArg
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshKIR_eval (W : L64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : (acoshKIR W).evalP pool (.cons x ρ) = acoshKF W x := by
  simp only [acoshKIR, Exp.evalP, acoshArgIR_eval, Env.pushT, List.reverseAux, lnAddIR_eval,
    acoshKF]

private theorem acosh64IR_eval (W : L64Words) (x : Binary64) :
    (acosh64IR W).eval (.cons x .nil) = acosh64F W x := by
  unfold Exp.eval acosh64IR acosh64F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acoshKIR_eval]
  rfl

/-- The function an instance names. -/
def acosh64Fn (W : L64Words) (name : String) : Fn1D := ⟨name, acosh64IR W⟩

theorem acosh64Fn_run (W : L64Words) (name : String) (x : Binary64) :
    (acosh64Fn W name).run x = acosh64F W x := acosh64IR_eval W x

end Mathri.Asinh
