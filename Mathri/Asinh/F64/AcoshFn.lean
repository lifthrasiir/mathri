/-
The binary64 `acosh_p0` as a MathriIR program, and its Lean model. On the word `ux` of `x`:

    ux < 0x3ff0000000000000 (+0 ≤ x < 1)            → NaN
    ux = 0x3ff0000000000000 (x = 1)                  → +0
    ux < 0x4180000000000000 (1 < x < 2^25)          → K(th, tl/th)     th + tl ≈ x + √(x² - 1)
    ux < 0x7ff0000000000000 (2^25 ≤ x < ∞)          → lnAddF(x, RN(log 2))
    ux = 0x7ff0000000000000 (+∞)                     → x
    otherwise (NaN, negative x, -0, -∞)              → NaN

`acosh x = log(2x) - O(x^-2)`. Below `2^25` the logarithm `K x c ≈ log x + c` is a kernel program
`KIR` (`lnDD`; `mathri_acosh_p0` runs `log2_p0`'s, `Mathri.Log1p.lnAddP`); from `2^25` up it is
always the kernel of `log2_cr` (`Mathri.Asinh.lnAddF`), whose accuracy the large branch needs.
The program needs FMA.
-/
module

public import Mathri.Asinh.F64.Fn
public import Mathri.Asinh.F64.AcoshRed

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-! ## The Lean model -/

/-- `acosh x`, for a finite `x > 1`, on the kernel `K` below `2^25`. -/
def acoshKF (K : Binary64 → Binary64 → Binary64) (W : L64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then lnDD K (acoshT false x).1 (acoshT false x).2
  else lnAddF W x (d64 wLnH)

/-- `acosh`. -/
def acosh64F (K : Binary64 → Binary64 → Binary64) (W : L64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < 0x7ff0000000000000 then
    if (F64.bits64 x).toNat < 0x3ff0000000000001 then
      if (F64.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else acoshKF K W x
  else if (F64.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-! ## The program -/

/-- `acosh x` on the kernel program `KIR` below `2^25`, on `[x, …]`. -/
def acoshKIR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) (W : L64Words) {Γ : List Ty} :
    Exp (.f64 :: Γ) .f64 :=
  .note (.rem "x < 2^25: acosh x = log(th + tl), th + tl ~ x + sqrt(x^2 - 1); larger x: log x +") <|
  .note (.rem "log 2") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack (names := ["tl", "th"]) (acoshTIR false) (lnDDIR KIR))
    -- [c, x, …], then [x, c, x, …]
    (.let_ "c" (.f64 wLnH) (.let_ "x" (v# 1) (lnAddIR W)))

/-- `acosh`. -/
def acosh64IR (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) (W : L64Words) :
    Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "\nacosh, binary64. The word ux of x: below 1 (x >= +0) is NaN, 1 is +0, then") <|
  .note (.rem "finite x > 1; +inf returns x; NaN and negative x give NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) (.f64 0))
      (.let_ "x" (v# 1) (acoshKIR KIR W)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-! ## The program computes the model -/

private theorem acoshKIR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (W : L64Words)
    (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    (acoshKIR KIR W).evalP pool (.cons x ρ) = acoshKF K W x := by
  unfold acoshKIR acoshKF
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux, lnDDIR_eval hK]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, lnAddIR_eval]

private theorem acosh64IR_eval {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (W : L64Words) (x : Binary64) :
    (acosh64IR KIR W).eval (.cons x .nil) = acosh64F K W x := by
  unfold Exp.eval acosh64IR acosh64F
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acoshKIR_eval hK]
  rfl

/-- The function an instance names. -/
def acosh64Fn (KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64) (W : L64Words) (name : String) :
    Fn1D := ⟨name, acosh64IR KIR W⟩

theorem acosh64Fn_run {KIR : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) .f64}
    {K : Binary64 → Binary64 → Binary64} (hK : LnAddIRK KIR K) (W : L64Words) (name : String)
    (x : Binary64) : (acosh64Fn KIR W name).run x = acosh64F K W x := acosh64IR_eval hK W x

end Mathri.Asinh
