/-
The FMA-free binary64 `asinh_p0`, `acosh_p0` and `atanh_p0` as MathriIR programs, and their Lean
models. The shells are those of `asinh_p0`, `acosh_p0` and `atanh_p0` (`Mathri.Asinh.F64.Fn`,
`AcoshFn`, `AtanhFn`); the logarithm is `lnPN` (`Mathri.Asinh.F64.P0.NoFma.Kernel`) on the arguments
`(c, X)` of `asinh_cr`'s FMA-free fast path (`asArgCR`, `acCRArg`, `atCRArg` with `nf`):

    asinh, a = |x|:   2^-26 ≤ a < 2^1022:   log X + c     (X, c) as asinh_cr's
                      2^1022 ≤ a < ∞:       log a + LH
    acosh:            1 < x < 2^1022:       log X + c     (X, c) as acosh_cr's
                      2^1022 ≤ x < ∞:       log x + LH
    atanh, a = |x|:   2^-26 ≤ a < 1:        (log X + c)·0.5

No FMA.
-/
module

public import Mathri.Asinh.F64.P0.NoFma.Kernel
public import Mathri.Asinh.F64.CR.Fn
public import Mathri.Asinh.F64.CR.AcoshFn
public import Mathri.Asinh.F64.CR.AtanhFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats

/-! ## `asinh` -/

/-- The arguments `(c, X)` of `lnPN` for `asinh a`. -/
def asPNArg (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wHuge.toNat then asArgCR true a else (d64 wLnH, a)

/-- `asinh` without FMA. -/
def asinhPNF (W : L64Words) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x7ff0000000000000 then
    if (Mathri.F64.absW x).toNat < wTiny.toNat then x
    else Mathri.F64.a64Sgn (lnPN W (asPNArg (F64.d64 (Mathri.F64.absW x).toNat)).2
      (asPNArg (F64.d64 (Mathri.F64.absW x).toNat)).1) x
  else x

/-- The arguments `(c, X)`, on `[a, …]`. -/
def asPNArgIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Arguments (c, X) with asinh(a) ~= log(X) + c: as for asinh_cr below 2^1022, and\nX \
      = a, c = log 2 from there up (log 2a)") <|
  .ite (.ult (.bits64 (v# 0)) (.word wHuge)) (asArgCRIR true)
    (.tcons (.f64 wLnH) (.tcons (v# 0) .tnil))

/-- `asinh` without FMA. -/
def asinhPNIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinh(x) without FMA: log(X) + c for a = |x|, then the sign of x") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "|x| < 2^-26: asinh(x) rounds to x") <|
    .ite (.ult (v# 0) (.word wTiny)) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0))
        (.unpack (names := ["c", "X"]) asPNArgIR (lnPNIR W))))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (.note (.rem "Infinities and NaN are returned as they are") <| v# 2)))

private theorem asPNArgIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asPNArgIR.evalP pool (.cons a ρ) = ((asPNArg a).1, (asPNArg a).2, ()) := by
  unfold asPNArgIR asPNArg
  by_cases h : (F64.bits64 a).toNat < wHuge.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asArgCRIR_eval]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhPNIR_eval (W : L64Words) (x : Binary64) :
    (asinhPNIR W).eval (.cons x .nil) = asinhPNF W x := by
  unfold Exp.eval asinhPNIR asinhPNF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, asPNArgIR_eval, Env.pushT, List.reverseAux,
    lnPNIR_eval]
  rfl

/-- The function an instance names. -/
def asinhPNFn (W : L64Words) (name : String) : Fn1D := ⟨name, asinhPNIR W⟩

theorem asinhPNFn_run (W : L64Words) (name : String) (x : Binary64) :
    (asinhPNFn W name).run x = asinhPNF W x := asinhPNIR_eval W x

/-! ## `acosh` -/

/-- The arguments `(c, X)` of `lnPN` for `acosh x`. -/
def acPNArg (x : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wHuge.toNat then acCRArg true x else (d64 wLnH, x)

/-- `acosh` without FMA. -/
def acoshPNF (W : L64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 x).toNat < 0x7ff0000000000000 then
    if (F64.bits64 x).toNat < 0x3ff0000000000001 then
      if (F64.bits64 x).toNat < 0x3ff0000000000000 then d64 0x7ff8000000000000
      else d64 0
    else lnPN W (acPNArg x).2 (acPNArg x).1
  else if (F64.bits64 x).toNat < 0x7ff0000000000001 then x
  else d64 0x7ff8000000000000

/-- The arguments `(c, X)`, on `[x, …]`. -/
def acPNArgIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Arguments (c, X) with acosh(x) ~= log(X) + c: as for acosh_cr below 2^1022, and\nX \
      = x, c = log 2 from there up (log 2x)") <|
  .ite (.ult (.bits64 (v# 0)) (.word wHuge)) (acCRArgIR true)
    (.tcons (.f64 wLnH) (.tcons (v# 0) .tnil))

/-- `acosh` without FMA. -/
def acoshPNIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "acosh(x) without FMA as log(X) + c; NaN below 1, +0 at 1") <|
  .let_ "ux" (.bits64 (v# 0))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))) (.f64 0))
      (.let_ "x" (v# 1) (.unpack (names := ["c", "X"]) acPNArgIR (lnPNIR W))))
    (.note (.rem "+infinity is returned; NaN and negative x give NaN") <|
    .ite (.ult (v# 0) (.word 0x7ff0000000000001#64)) (v# 1)
      (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64)))))

private theorem acPNArgIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    acPNArgIR.evalP pool (.cons x ρ) = ((acPNArg x).1, (acPNArg x).2, ()) := by
  unfold acPNArgIR acPNArg
  by_cases h : (F64.bits64 x).toNat < wHuge.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acCRArgIR_eval]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshPNIR_eval (W : L64Words) (x : Binary64) :
    (acoshPNIR W).eval (.cons x .nil) = acoshPNF W x := by
  unfold Exp.eval acoshPNIR acoshPNF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, acPNArgIR_eval, Env.pushT, List.reverseAux,
    lnPNIR_eval]
  rfl

/-- The function an instance names. -/
def acoshPNFn (W : L64Words) (name : String) : Fn1D := ⟨name, acoshPNIR W⟩

theorem acoshPNFn_run (W : L64Words) (name : String) (x : Binary64) :
    (acoshPNFn W name).run x = acoshPNF W x := acoshPNIR_eval W x

/-! ## `atanh` -/

/-- `atanh a` without FMA, for a finite `2^-26 ≤ a < 1`. -/
def atanhPNK (W : L64Words) (a : Binary64) : Binary64 :=
  lnPN W (atCRArg true a).2 (atCRArg true a).1 * d64 wHalfAt

/-- `atanh` without FMA. -/
def atanhPNF (W : L64Words) (x : Binary64) : Binary64 :=
  if (Mathri.F64.absW x).toNat < 0x3ff0000000000000 then
    if (Mathri.F64.absW x).toNat < 0x3e50000000000000 then x
    else Mathri.F64.a64Sgn (atanhPNK W (F64.d64 (Mathri.F64.absW x).toNat)) x
  else if (Mathri.F64.absW x).toNat < 0x3ff0000000000001 then Mathri.F64.a64Sgn (d64 wInfAt) x
  else d64 Mathri.F64.wNaN64

/-- `atanh` without FMA. -/
def atanhPNIR (W : L64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanh(x) without FMA: (log(X) + c)/2 for a = |x|, then the sign of x") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.note (.rem "|x| < 2^-26: atanh(x) rounds to x") <|
    .ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (.ofBits64 (.xor (.bits64 (.let_ "a" (.ofBits64 (v# 0))
          (.mul64 (.unpack (names := ["c", "X"]) (atCRArgIR true) (lnPNIR W)) (.f64 wHalfAt))))
        (.and (v# 1) (.word 0x8000000000000000#64)))))
    (.note (.rem "|x| = 1: +-infinity; |x| > 1, infinities and NaN: NaN") <|
    .ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.flag .divByZero (.f64 0)
        (.ofBits64 (.xor (.word 0x7ff0000000000000#64) (.and (v# 1) (.word 0x8000000000000000#64)))))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

private theorem atanhPNIR_eval (W : L64Words) (x : Binary64) :
    (atanhPNIR W).eval (.cons x .nil) = atanhPNF W x := by
  unfold Exp.eval atanhPNIR atanhPNF atanhPNK
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, atCRArgIR_eval, Env.pushT, List.reverseAux,
    lnPNIR_eval]
  rfl

/-- The function an instance names. -/
def atanhPNFn (W : L64Words) (name : String) : Fn1D := ⟨name, atanhPNIR W⟩

theorem atanhPNFn_run (W : L64Words) (name : String) (x : Binary64) :
    (atanhPNFn W name).run x = atanhPNF W x := atanhPNIR_eval W x

end Mathri.Asinh
