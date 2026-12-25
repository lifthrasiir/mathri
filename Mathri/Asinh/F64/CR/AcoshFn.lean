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
module

public import Mathri.Asinh.F64.CR.Fn
public import Mathri.Asinh.F64.CR.NoFma.Ziv
public import Mathri.Asinh.F64.AcoshFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-! ## The Lean model -/

/-- The arguments `(c, X)` of Ziv's test on `log X + c ≈ acosh x`. -/
def acCRArg (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then ((acoshT nf a).2 / (acoshT nf a).1, (acoshT nf a).1)
  else (-(d64 wQuarter / a / a), a + a)

/-- The fast path's answer when Ziv's test passes, else the accurate path on `x`'s word. -/
def acCRSel (z : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (F64.bits64 z.1 ^^^ F64.bits64 z.2).toNat then acc (F64.bits64 x)
  else z.1

/-- `acosh_cr`, around the accurate path `acc` on the word of `x`. -/
def acCRF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < 0x7ff0000000000000 then
    if (F64.bits64 x).toNat < 0x3ff0000000000001 then
      if (F64.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else if (F64.bits64 x).toNat < wHuge.toNat then
      acCRSel (asZivN nf W (acCRArg nf x).2 (acCRArg nf x).1) acc x
    else acc (F64.bits64 x)
  else if (F64.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-! ## The program -/

/-- The arguments `(c, X)`, on `[x, …]`. -/
def acCRArgIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Arguments (c, X) with acosh(x) ~= log(X) + c.\nBelow 2^25: X = th, c = tl/th where \
      th + tl ~= x + sqrt(x^2 - 1).\nFrom 2^25 up: X = 2x, c = -1/(4x^2), as acosh(x) = log(2x) - \
      1/(4x^2) - ...") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack (names := ["tl", "th"]) (acoshTIR nf) (.tcons (.div64 (v# 1) (v# 0)) (.tcons
      (v# 0) .tnil)))
    (.tcons (.neg64 (.div64 (.div64 (.f64 wQuarter) (v# 0)) (v# 0)))
      (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-- Ziv's test and the choice, on `[X, c, x, ux, x]`. -/
def acCRZivSelIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .u64, .f64] .f64 :=
  if nf then
  -- [ub, lb, X, c, x, ux, x]
  .note (.rem "Ziv's test without FMA: if the ends lb and ub of the interval around log(X) + \
      c\nare the same binary64, that is the rounded value, else run the accurate path") <|
  .unpack (names := ["lb", "ub"]) (asnZivIR W)
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 5) (acc _))
    (v# 1))
  else
  -- [A, X, c, x, ux, x]
  .note (.rem "Ziv's test: h + l ~= log2(X) from log2's kernel (a = 1024 is its exponent offset)") <|
  .let_ "A" (.f64 w1024)
  -- [X, A, X, c, …]
  (.let_ "X" (v# 1)
  -- [l, h, X, A, X, c, …]
  (.unpack (names := ["h", "l"]) (l64KerIR W)
  -- [rh, l, h, X, A, X, c, …]
  (.note (.rem "Times log 2 = LH + LL, then c: rh + m ~= log(X) + c, and e = rh*2^-63 bounds the \
      error") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wLnH))
  -- [t, rh, l, h, X, A, X, c, …]
  (.let_ "t" (.fma64 (v# 2) (.f64 wLnL) (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))))
  -- [m, t, rh, l, h, X, A, X, c, …]
  (.let_ "m" (.add64 (v# 0) (v# 7))
  -- [e, m, t, rh, l, h, X, A, X, c, …]
  (.let_ "e" (.mul64 (v# 2) (.f64 wE63))
  -- [lb, e, m, t, rh, l, h, X, A, X, c, …]
  (.note (.rem "The two ends of the interval; if they differ, run the accurate path on x") <|
  .let_ "lb" (.add64 (v# 3) (.fma64 (v# 4) (.f64 wLnH) (.sub64 (v# 1) (v# 0))))
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, x, ux, x]
  (.let_ "ub" (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 13) (acc _))
    (v# 1))))))))))

/-- `acosh_cr`. -/
def acCRIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "Correctly rounded acosh(x): a fast estimate with a rounding test, and an accurate \
      path") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "x < 1 is out of the domain (NaN); acosh(1) = +0") <|
    .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64)) (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))
        (.f64 0))
      (.note (.rem "1 < x < 2^1022: the fast path; above it 2x would overflow the kernel's range, \
          so\nthose go to the accurate path") <|
      .ite (.ult (v# 0) (.word wHuge))
        -- [x, ux, x], then [X, c, x, ux, x]
        (.let_ "x" (v# 1) (.unpack (names := ["c", "X"]) (acCRArgIR nf) (acCRZivSelIR nf W acc)))
        (acc _)))
    (.note (.rem "+infinity is returned; NaN and negative x give NaN") <|
    .ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-! ## The program computes the model -/

theorem acCRArgIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (acCRArgIR nf).evalP pool (.cons a ρ) = ((acCRArg nf a).1, (acCRArg nf a).2, ()) := by
  unfold acCRArgIR acCRArg
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acCRIR_eval (nf : Bool) (W : L64Words)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (acCRIR nf W acc).eval (.cons x .nil) = acCRF nf W accF x := by
  unfold AccIR64 at hacc
  cases nf
  · unfold Exp.eval acCRIR acCRF acCRSel asZivN asZiv
    simp only [acCRZivSelIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get,
      decide_eq_true_eq, acCRArgIR_eval, Env.pushT, List.reverseAux, l64KerIR_eval, lnHead, hacc]
    rfl
  · unfold Exp.eval acCRIR acCRF acCRSel asZivN
    simp only [acCRZivSelIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, acCRArgIR_eval,
      Env.pushT, List.reverseAux, asnZivIR_eval, hacc]
    rfl

/-- The function an instance names. -/
def acCRFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, acCRIR nf W acc⟩

theorem acCRFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (acCRFn nf W acc name).run x = acCRF nf W accF x := acCRIR_eval nf W hacc x

end Mathri.Asinh
