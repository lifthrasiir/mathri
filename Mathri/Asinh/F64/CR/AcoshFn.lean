/-
The correctly rounded binary64 `acosh` (`acosh_cr`) as a MathriIR program around its accurate path,
and its Lean model. On the word `ux` of `x`:

    ux < 0x3ff0000000000000 (+0 ≤ x < 1)           → NaN
    ux = 0x3ff0000000000000 (x = 1)                 → +0
    ux < 0x7fd0000000000000 (1 < x < 2^1022)       → Ziv's test on log X + c  (`asZiv`):
        x < 2^25:  (X, c) = (th, RN(tl/th))                        th + tl ≈ x + √(x² - 1)
        else:      (X, c) = (2x, -RN(RN(1/(4x))/x))                acosh x = log(2x) - 1/(4x²) - …
      the two ends the same binary64 → it; else the accurate path on x's word
    ux < 0x7ff0000000000000 (2^1022 ≤ x < ∞)       → the accurate path on x's word
    ux = 0x7ff0000000000000 (+∞)                    → x
    otherwise (NaN, negative x, -0, -∞)             → NaN

The middle range runs `acosh_p0`'s double-double (`Mathri.Asinh.acoshT`); every branch runs the
kernel of the binary64 `log2_cr` once. The program needs FMA.
-/
import Mathri.Asinh.F64.CR.Fn
import Mathri.Asinh.F64.AcoshFn

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-! ## The Lean model -/

/-- The arguments `(c, X)` of Ziv's test on `log X + c ≈ acosh x`. -/
def acCRArg (a : Binary64) : Binary64 × Binary64 :=
  if (Mathri.Atan.bits64 a).toNat < wBig.toNat then ((acoshT a).2 / (acoshT a).1, (acoshT a).1)
  else (-(d64 wQuarter / a / a), a + a)

/-- The fast path's answer when Ziv's test passes, else the accurate path on `x`'s word. -/
def acCRSel (z : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (Mathri.Atan.bits64 z.1 ^^^ Mathri.Atan.bits64 z.2).toNat then acc (Mathri.Atan.bits64 x)
  else z.1

/-- `acosh_cr`, around the accurate path `acc` on the word of `x`. -/
def acCRF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.Atan.bits64 x).toNat < 0x7ff0000000000000 then
    if (Mathri.Atan.bits64 x).toNat < 0x3ff0000000000001 then
      if (Mathri.Atan.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else if (Mathri.Atan.bits64 x).toNat < wHuge.toNat then
      acCRSel (asZiv W (acCRArg x).2 (acCRArg x).1) acc x
    else acc (Mathri.Atan.bits64 x)
  else if (Mathri.Atan.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-! ## The program -/

/-- The arguments `(c, X)`, on `[x, …]`. -/
def acCRArgIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack acoshTIR (.tcons (.div64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil)))
    (.tcons (.neg64 (.div64 (.div64 (.f64 wQuarter) (v# 0)) (v# 0)))
      (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-- Ziv's test and the choice, on `[X, c, x, ux, x]`. -/
def acCRZivSelIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .u64, .f64] .f64 :=
  -- [A, X, c, x, ux, x]
  .let_ (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (l64KerIR W)
  -- [rh, l, h, X, A, X, c, …]
  (.let_ (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, X, A, X, c, …]
  (.let_ (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- [m, t, rh, l, h, X, A, X, c, …]
  (.let_ (.add64 (v# 0) (v# 7))
  -- [e, m, t, rh, l, h, X, A, X, c, …]
  (.let_ (.mul64 (v# 2) (.f64 wE63))
  -- [lb, e, m, t, rh, l, h, X, A, X, c, …]
  (.let_ (.add64 (v# 3) (.fma64 (v# 4) (.f64 wLnH) (.sub64 (v# 1) (v# 0))))
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, x, ux, x]
  (.let_ (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ (v# 13) (acc _))
    (v# 1))))))))))

/-- `acosh_cr`. -/
def acCRIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .let_ (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))
        (.f64 0))
      (.ite (.ult (v# 0) (.word wHuge))
        -- [x, ux, x], then [X, c, x, ux, x]
        (.let_ (v# 1) (.unpack acCRArgIR (acCRZivSelIR W acc)))
        (acc _)))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-! ## The program computes the model -/

theorem acCRArgIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    acCRArgIR.evalP pool (.cons a ρ) = ((acCRArg a).1, (acCRArg a).2, ()) := by
  unfold acCRArgIR acCRArg
  by_cases h : (Mathri.Atan.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

theorem acCRIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (acCRIR W acc).eval (.cons x .nil) = acCRF W accF x := by
  unfold AccIR64 at hacc
  unfold Exp.eval acCRIR acCRF acCRSel asZiv
  simp only [acCRZivSelIR, Exp.evalP, Env.get, decide_eq_true_eq, acCRArgIR_eval, Env.pushT,
    List.reverseAux, l64KerIR_eval, lnHead, hacc]
  rfl

/-- The function an instance names. -/
def acCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, acCRIR W acc⟩

theorem acCRFn_run (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (acCRFn W acc name).run x = acCRF W accF x := acCRIR_eval W hacc x

end Mathri.Asinh
