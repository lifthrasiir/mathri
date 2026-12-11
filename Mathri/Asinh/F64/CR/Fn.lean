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
kernel of the binary64 `log2_cr` once. The program needs FMA.
-/
import Mathri.Asinh.F64.CR.FastZiv
import Mathri.Asinh.F64.Fn

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-- The word of `2^1022`: from it up, the accurate path (`2a` would not be below `2^1023`). -/
def wHuge : BitVec 64 := 0x7fd0000000000000#64

/-- The word of `1/4`. -/
def wQuarter : Nat := 0x3fd0000000000000

/-! ## The Lean model -/

/-- The arguments `(c, X)` of Ziv's test on `log X + c ≈ asinh a`. -/
def asArgCR (a : Binary64) : Binary64 × Binary64 :=
  if (Mathri.Atan.bits64 a).toNat < wBig.toNat then ((asinhT a).2 / (asinhT a).1, (asinhT a).1)
  else (d64 wQuarter / a / a, a + a)

/-- The fast path's answer when Ziv's test passes, else the accurate path on `x`'s word. -/
def asSel (z : Binary64 × Binary64) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if 0 < (Mathri.Atan.bits64 z.1 ^^^ Mathri.Atan.bits64 z.2).toNat then acc (Mathri.Atan.bits64 x)
  else Mathri.Atan.a64Sgn z.1 x

/-- `asinh_cr`, around the accurate path `acc` on the word of `x`. -/
def asinhCRF (W : L64Words) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (Mathri.Atan.absW x).toNat < 0x7ff0000000000000 then
    if (Mathri.Atan.absW x).toNat < wTiny.toNat then x
    else if (Mathri.Atan.absW x).toNat < wHuge.toNat then
      asSel (asZiv W (asArgCR (Mathri.Atan.d64 (Mathri.Atan.absW x).toNat)).2
        (asArgCR (Mathri.Atan.d64 (Mathri.Atan.absW x).toNat)).1) acc x
    else acc (Mathri.Atan.bits64 x)
  else x

/-! ## The program -/

/-- The arguments `(c, X)`, on `[a, …]`. -/
def asArgCRIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, a, …]
    (.unpack asinhTIR (.tcons (.div64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil)))
    (.tcons (.div64 (.div64 (.f64 wQuarter) (v# 0)) (v# 0)) (.tcons (.add64 (v# 0) (v# 0)) .tnil))

/-- Ziv's test and the choice, on `[X, c, a, ax, ux, x]`. -/
def asZivSelIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64, .f64, .f64, .u64, .u64, .f64] .f64 :=
  -- [A, X, c, a, ax, ux, x]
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
  -- [ub, lb, e, m, t, rh, l, h, X, A, X, c, a, ax, ux, x]
  (.let_ (.add64 (v# 4) (.fma64 (v# 5) (.f64 wLnH) (.add64 (v# 2) (v# 1))))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ (v# 14) (acc _))
    (.ofBits64 (.xor (.bits64 (v# 1)) (.and (v# 14) (.word 0x8000000000000000#64)))))))))))))

/-- `asinh_cr`. -/
def asinhCRIR (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word wTiny)) (.flag .underflow (v# 2) (v# 2))
      (.ite (.ult (v# 0) (.word wHuge))
        -- [a, ax, ux, x], then [X, c, a, ax, ux, x]
        (.let_ (.ofBits64 (v# 0)) (.unpack asArgCRIR (asZivSelIR W acc)))
        (.let_ (v# 1) (acc _))))
    (v# 2)))

/-! ## The program computes the model -/

theorem asArgCRIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asArgCRIR.evalP pool (.cons a ρ) = ((asArgCR a).1, (asArgCR a).2, ()) := by
  unfold asArgCRIR asArgCR
  by_cases h : (Mathri.Atan.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asinhTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

theorem asinhCRIR_eval (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (x : Binary64) :
    (asinhCRIR W acc).eval (.cons x .nil) = asinhCRF W accF x := by
  unfold AccIR64 at hacc
  unfold Exp.eval asinhCRIR asinhCRF asSel asZiv
  simp only [asZivSelIR, Exp.evalP, Env.get, decide_eq_true_eq, asArgCRIR_eval, Env.pushT,
    List.reverseAux, l64KerIR_eval, lnHead, hacc]
  rfl

/-- The function an instance names. -/
def asinhCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, asinhCRIR W acc⟩

theorem asinhCRFn_run (W : L64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR64 acc accF) (name : String) (x : Binary64) :
    (asinhCRFn W acc name).run x = asinhCRF W accF x := asinhCRIR_eval W hacc x

end Mathri.Asinh
