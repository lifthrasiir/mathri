/-
The FMA-free binary64 `asinh_p1`, `acosh_p1` and `atanh_p1` as MathriIR programs, and their Lean
models: `Mathri.Asinh.F64.P1.Fn` with the FMA-free reductions of `asinh_p0`, `acosh_p0` and
`atanh_p0` (`nf = true`: Dekker's products) and the FMA-free kernel `lnP1N`
(`Mathri.Asinh.F64.P1.NoFma.Kernel`):

    asinh:  a < 2^-26 → x;  a < 2^25 → lnP1N(th, tl, 1024);  else lnP1N(a/2, 0, 1022)
    acosh:  x < 2^25 → lnP1N(th, tl, 1024);  else lnP1N(x/2, 0, 1022)
    atanh:  a < 2^-26 → x;  lnP1N(q, ql, 1024)/2

No FMA.
-/
module

public import Mathri.Asinh.F64.Shell
public import Mathri.Asinh.F64.P1.NoFma.Kernel
public import Mathri.Asinh.F64.Red
public import Mathri.Asinh.F64.AcoshRed
public import Mathri.Asinh.F64.AtanhRed
public import Mathri.Asinh.F64.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean models -/

/-- The arguments `(off, tl, th)` of the kernel for `asinh a`. -/
def asinhArg1N (a : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then (d64 wOff1024, (asinhT true a).2, (asinhT true a).1)
  else (d64 wOff1022, d64 0, a * d64 wHalfP1)

/-- The arguments `(off, tl, th)` of the kernel for `acosh x`. -/
def acoshArg1N (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then (d64 wOff1024, (acoshT true x).2, (acoshT true x).1)
  else (d64 wOff1022, d64 0, x * d64 wHalfP1)

/-- The kernel of `asinh_p1`, for a finite `a ≥ 2^-26`. -/
def asinhK1N (P : LQ64Words) (a : Binary64) : Binary64 :=
  lnP1N P (asinhArg1N a).2.2 (asinhArg1N a).2.1 (asinhArg1N a).1

/-- The kernel of `acosh_p1`, for a finite `x > 1`. -/
def acoshK1N (P : LQ64Words) (x : Binary64) : Binary64 :=
  lnP1N P (acoshArg1N x).2.2 (acoshArg1N x).2.1 (acoshArg1N x).1

/-- The kernel of `atanh_p1`, for `2^-26 ≤ a < 1`. -/
def atanhK1N (P : LQ64Words) (a : Binary64) : Binary64 :=
  lnP1N P (atanhT true a).1 (atanhT true a).2 (d64 wOff1024) * d64 wHalfP1

/-- `asinh_p1`. -/
def asinhP1NF (P : LQ64Words) : Binary64 → Binary64 := asinhS 0x3e50000000000000 (asinhK1N P)

/-- `acosh_p1`. -/
def acoshP1NF (P : LQ64Words) : Binary64 → Binary64 := acoshS (acoshK1N P)

/-- `atanh_p1`. -/
def atanhP1NF (P : LQ64Words) : Binary64 → Binary64 := atanhS 0x3e50000000000000 (atanhK1N P)

/-! ## The programs -/

/-- The arguments `(off, tl, th)` for `asinh a`, on `[a, …]`. -/
def asinhArg1NIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "asinh(a) = log(a + sqrt(a^2 + 1)) = log(th + tl) below 2^25; above, log(2a) =
      log(a/2) + 2*log 2 (off = 1022).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, a, …]
    (.unpack (names := ["tl", "th"]) (asinhTIR true)
      (.tcons (.f64 wOff1024) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1022) (.tcons (.f64 0) (.tcons (.mul64 (v# 0) (.f64 wHalfP1)) .tnil)))

/-- The arguments `(off, tl, th)` for `acosh x`, on `[x, …]`. -/
def acoshArg1NIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "acosh(x) = log(x + sqrt(x^2 - 1)) = log(th + tl) below 2^25; above, log(2x) =
      log(x/2) + 2*log 2 (off = 1022).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack (names := ["tl", "th"]) (acoshTIR true)
      (.tcons (.f64 wOff1024) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1022) (.tcons (.f64 0) (.tcons (.mul64 (v# 0) (.f64 wHalfP1)) .tnil)))

/-- The kernel of `asinh_p1`, on `[a, …]`. -/
def asinhK1NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["off", "tl", "th"]) asinhArg1NIR (lnP1NIR P)

/-- The kernel of `acosh_p1`, on `[x, …]`. -/
def acoshK1NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["off", "tl", "th"]) acoshArg1NIR (lnP1NIR P)

/-- The kernel of `atanh_p1`, on `[a, …]`. -/
def atanhK1NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "atanh(a) = log((1 + a)/(1 - a)) / 2, the quotient as a double-double.") <|
  .mul64 (.unpack (names := ["tl", "th"]) (atanhTIR true)
    (.let_ "off" (.f64 wOff1024) (.let_ "tl" (v# 2) (.let_ "th" (v# 2) (lnP1NIR P)))))
    (.f64 wHalfP1)

/-- `asinh_p1`. -/
def asinhP1NIR (P : LQ64Words) : Exp [.f64] .f64 := asinhSIR 0x3e50000000000000 (asinhK1NIR P)

/-- `acosh_p1`. -/
def acoshP1NIR (P : LQ64Words) : Exp [.f64] .f64 := acoshSIR (acoshK1NIR P)

/-- `atanh_p1`. -/
def atanhP1NIR (P : LQ64Words) : Exp [.f64] .f64 := atanhSIR 0x3e50000000000000 (atanhK1NIR P)

/-! ## The programs compute the models -/

private theorem asinhArg1NIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asinhArg1NIR.evalP pool (.cons a ρ) =
      ((asinhArg1N a).1, (asinhArg1N a).2.1, (asinhArg1N a).2.2, ()) := by
  unfold asinhArg1NIR asinhArg1N
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asinhTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshArg1NIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    acoshArg1NIR.evalP pool (.cons x ρ) =
      ((acoshArg1N x).1, (acoshArg1N x).2.1, (acoshArg1N x).2.2, ()) := by
  unfold acoshArg1NIR acoshArg1N
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhK1NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (asinhK1NIR P).evalP pool (.cons a ρ) = asinhK1N P a := by
  simp only [asinhK1NIR, Exp.evalP, asinhArg1NIR_eval, Env.pushT, List.reverseAux, lnP1NIR_eval,
    asinhK1N]

private theorem acoshK1NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : (acoshK1NIR P).evalP pool (.cons x ρ) = acoshK1N P x := by
  simp only [acoshK1NIR, Exp.evalP, acoshArg1NIR_eval, Env.pushT, List.reverseAux, lnP1NIR_eval,
    acoshK1N]

private theorem atanhK1NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (atanhK1NIR P).evalP pool (.cons a ρ) = atanhK1N P a := by
  simp only [atanhK1NIR, atanhK1N, Exp.evalP, atanhTIR_eval, Env.pushT, List.reverseAux, Env.get,
    lnP1NIR_eval]

theorem asinhP1NIR_eval (P : LQ64Words) (x : Binary64) :
    (asinhP1NIR P).eval (.cons x .nil) = asinhP1NF P x :=
  asinhSIR_eval (by norm_num) (fun pool a ρ => asinhK1NIR_eval P pool a ρ) x

theorem acoshP1NIR_eval (P : LQ64Words) (x : Binary64) :
    (acoshP1NIR P).eval (.cons x .nil) = acoshP1NF P x :=
  acoshSIR_eval (fun pool a ρ => acoshK1NIR_eval P pool a ρ) x

theorem atanhP1NIR_eval (P : LQ64Words) (x : Binary64) :
    (atanhP1NIR P).eval (.cons x .nil) = atanhP1NF P x :=
  atanhSIR_eval (by norm_num) (fun pool a ρ => atanhK1NIR_eval P pool a ρ) x

end Mathri.Asinh
