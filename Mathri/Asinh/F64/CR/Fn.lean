/-
The correctly rounded binary64 `asinh` (`asinh_cr`) as a MathriIR program around its accurate path,
and its Lean model. On `a = |x|` (its word `ax`), the sign of `x` put back at the end:

    ax ≥ 0x7ff0000000000000 (∞, NaN)    → x
    a < 2^-26 (±0 and subnormals too)   → x                        RN(asinh x) = x (`asCR_tiny`)
    a < 2^1022                          → Ziv's test on log X + c  (`asZiv`):
        a < 2^25:  (X, c) = (th, RN(tl/th))                        th + tl ≈ a + √(1 + a²)
        else:      (X, c) = (2a, RN(RN(1/(4a))/a))                 asinh a = log(2a) + 1/(4a²) + …
      the two ends the same binary64 → it, with the sign of x; else the accurate path on x's word
    otherwise                           → the accurate path on x's word

The middle range runs `asinh_p0`'s double-double (`Mathri.Asinh.asinhT`); every branch runs the
kernel of the binary64 `log2_cr` once. Without FMA (`nf`) the reduction runs on Dekker's products
and Ziv's test is `asnZiv` (`Mathri.Asinh.F64.CR.NoFma.Ziv`).
-/
module

public import Mathri.Asinh.F64.CR.FastZiv
public import Mathri.Asinh.F64.CR.NoFma.Ziv
public import Mathri.Asinh.F64.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-- The word of `2^1022`: from it up, the accurate path (`2a` would not be below `2^1023`). -/
def wHuge : BitVec 64 := 0x7fd0000000000000#64

/-- The word of `1/4`. -/
def wQuarter : Nat := 0x3fd0000000000000

/-! ## The Lean model -/

/-- The arguments `(c, X)` of Ziv's test on `log X + c ≈ asinh a`. -/
def asArgCR (nf : Bool) (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then ((asinhT nf a).2 / (asinhT nf a).1, (asinhT nf a).1)
  else (d64 wQuarter / a / a, a + a)

/-- The fast path's answer when Ziv's test passes, else the accurate path on `x`'s word. -/
def asSel (z : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (F64.bits64 z.1 ^^^ F64.bits64 z.2).toNat then acc (F64.bits64 x)
  else Mathri.F64.a64Sgn z.1 x

/-- `asinh_cr`, around the accurate path `acc` on the word of `x`. -/
def asinhCRF (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x7ff0000000000000 then
    if (Mathri.F64.absW x).toNat < wTiny.toNat then x
    else if (Mathri.F64.absW x).toNat < wHuge.toNat then
      asSel (asZivN nf W (asArgCR nf (F64.d64 (Mathri.F64.absW x).toNat)).2
        (asArgCR nf (F64.d64 (Mathri.F64.absW x).toNat)).1) acc x
    else acc (F64.bits64 x)
  else x

/-! ## The program -/

/-- The arguments `(c, X)`, on `[a, …]`. -/
def asArgCRIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Arguments (c, X) with asinh(a) ~= log(X) + c.\nBelow 2^25: X = th, c = tl/th where \
      th + tl ~= a + sqrt(1 + a^2).\nFrom 2^25 up: X = 2a, c = 1/(4a^2), as asinh(a) = log(2a) + \
      1/(4a^2) - ...") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, a, …]
    (.unpack (names := ["tl", "th"]) (asinhTIR nf) (.tcons (.div64 (v# 1) (v# 0)) (.tcons
      (v# 0) .tnil)))
    (.tcons (.div64 (.div64 (.f64 wQuarter) (v# 0)) (v# 0)) (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-- Ziv's test and the choice, on `[X, c, a, ax, ux, x]`. -/
def asZivSelIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  if nf then
  -- [ub, lb, X, c, a, ax, ux, x]
  .note (.rem "Ziv's test without FMA: if the ends lb and ub of the interval around log(X) + \
      c\nare the same binary64, that is the rounded value, else run the accurate path") <|
  .unpack (names := ["lb", "ub"]) (asnZivIR W)
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 6) (acc _))
    (.ofBits64 (.xor (.bits64 (v# 1)) (.and (v# 6) (.word 0x8000000000000000#64)))))
  else
  -- [A, X, c, a, ax, ux, x]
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
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, a, ax, ux, x]
  (.let_ "ub" (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 14) (acc _))
    (.ofBits64 (.xor (.bits64 (v# 1)) (.and (v# 14) (.word 0x8000000000000000#64)))))))))))))

/-- `asinh_cr`. -/
def asinhCRIR (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "Correctly rounded asinh(x) from a = |x|: a fast estimate with a rounding test, and \
      an\naccurate path; the sign of x is put back at the end") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "|x| < 2^-26, +-0 and subnormals too: asinh(x) rounds to x") <|
    .ite (.ult (v# 0) (.word wTiny)) (.flag .underflow (v# 2) (v# 2))
      (.note (.rem "Below 2^1022 the fast path; above it 2a would not fit, so those go to the \
          accurate path") <|
      .ite (.ult (v# 0) (.word wHuge))
        -- [a, ax, ux, x], then [X, c, a, ax, ux, x]
        (.let_ "a" (.ofBits64 (v# 0)) (.unpack (names := ["c", "X"]) (asArgCRIR nf)
          (asZivSelIR nf W acc)))
        (.let_ "ux" (v# 1) (acc _))))
    (.note (.rem "Infinities and NaN are returned as they are") <| v# 2)))

/-! ## The program computes the model -/

theorem asArgCRIR_eval (nf : Bool) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) :
    (asArgCRIR nf).evalP pool (.cons a ρ) = ((asArgCR nf a).1, (asArgCR nf a).2, ()) := by
  unfold asArgCRIR asArgCR
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asinhTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhCRIR_eval (nf : Bool) (W : L64Words)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (x : Binary64) :
    (asinhCRIR nf W acc).eval (.cons x .nil) = asinhCRF nf W accF x := by
  unfold AccIR64 at hacc
  cases nf
  · unfold Exp.eval asinhCRIR asinhCRF asSel asZivN asZiv
    simp only [asZivSelIR, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq,
      asArgCRIR_eval, Env.pushT, List.reverseAux, l64KerIR_eval, lnHead, hacc]
    rfl
  · unfold Exp.eval asinhCRIR asinhCRF asSel asZivN
    simp only [asZivSelIR, ↓reduceIte, Exp.evalP, Env.get, decide_eq_true_eq, asArgCRIR_eval,
      Env.pushT, List.reverseAux, asnZivIR_eval, hacc]
    rfl

/-- The function an instance names. -/
def asinhCRFn (nf : Bool) (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1D :=
  ⟨name, asinhCRIR nf W acc⟩

theorem asinhCRFn_run (nf : Bool) (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (asinhCRFn nf W acc name).run x = asinhCRF nf W accF x := asinhCRIR_eval nf W hacc x

end Mathri.Asinh
