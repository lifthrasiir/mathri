/-
The binary64 `asinh_p1`, `acosh_p1` and `atanh_p1` as MathriIR programs, and their Lean models:
the reductions of `asinh_p0`, `acosh_p0` and `atanh_p0` (`th + tl`), then the kernel `lnP1`
(`Mathri.Asinh.F64.P1.Kernel`) in place of `log(th) + tl/th`, with no division:

    asinh:  a < 2^-26 → x;  a < 2^25 → lnP1(th, tl, 1024);  else lnP1(a/2, 0, 1022)  (log 2a)
    acosh:  x < 2^25 → lnP1(th, tl, 1024);  else lnP1(x/2, 0, 1022)                    (log 2x)
    atanh:  a < 2^-26 → x;  lnP1(q, ql, 1024)/2

`a/2` keeps the kernel's scale `2^-k` finite up to the largest binary64. The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Shell
public import Mathri.Asinh.F64.P1.Kernel
public import Mathri.Asinh.F64.Red
public import Mathri.Asinh.F64.AcoshRed
public import Mathri.Asinh.F64.AtanhRed
public import Mathri.Asinh.F64.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean models -/

/-- The arguments `(off, tl, th)` of the kernel for `asinh a`. -/
def asinhArg1 (a : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then (d64 wOff1024, (asinhT false a).2, (asinhT false a).1)
  else (d64 wOff1022, d64 0, a * d64 wHalfP1)

/-- The arguments `(off, tl, th)` of the kernel for `acosh x`. -/
def acoshArg1 (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then (d64 wOff1024, (acoshT false x).2, (acoshT false x).1)
  else (d64 wOff1022, d64 0, x * d64 wHalfP1)

/-- The kernel of `asinh_p1`, for a finite `a ≥ 2^-26`. -/
def asinhK1 (P : LQ64Words) (a : Binary64) : Binary64 :=
  lnP1 P (asinhArg1 a).2.2 (asinhArg1 a).2.1 (asinhArg1 a).1

/-- The kernel of `acosh_p1`, for a finite `x > 1`. -/
def acoshK1 (P : LQ64Words) (x : Binary64) : Binary64 :=
  lnP1 P (acoshArg1 x).2.2 (acoshArg1 x).2.1 (acoshArg1 x).1

/-- The kernel of `atanh_p1`, for `2^-26 ≤ a < 1`. -/
def atanhK1 (P : LQ64Words) (a : Binary64) : Binary64 :=
  lnP1 P (atanhT false a).1 (atanhT false a).2 (d64 wOff1024) * d64 wHalfP1

/-- `asinh_p1`. -/
def asinhP1F (P : LQ64Words) : Binary64 → Binary64 := asinhS 0x3e50000000000000 (asinhK1 P)

/-- `acosh_p1`. -/
def acoshP1F (P : LQ64Words) : Binary64 → Binary64 := acoshS (acoshK1 P)

/-- `atanh_p1`. -/
def atanhP1F (P : LQ64Words) : Binary64 → Binary64 := atanhS 0x3e50000000000000 (atanhK1 P)

/-! ## The programs -/

/-- The arguments `(off, tl, th)` for `asinh a`, on `[a, …]`. -/
def asinhArg1IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "Arguments (off, tl, th) with asinh(a) ~= log(th + tl) + (1024 - off)*log 2.\nBelow \
      2^25: th + tl ~= a + sqrt(1 + a^2). Else th = a/2 and off = 1022 (log 2a)") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, a, …]
    (.unpack (names := ["tl", "th"]) (asinhTIR false) (.tcons (.f64 wOff1024) (.tcons (v# 1)
      (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1022) (.tcons (.f64 0) (.tcons (.mul64 (v# 0) (.f64 wHalfP1)) .tnil)))

/-- The arguments `(off, tl, th)` for `acosh x`, on `[x, …]`. -/
def acoshArg1IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "Arguments (off, tl, th) with acosh(x) ~= log(th + tl) + (1024 - off)*log 2.\nBelow \
      2^25: th + tl ~= x + sqrt(x^2 - 1). Else th = x/2 and off = 1022 (log 2x)") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [th, tl, x, …]
    (.unpack (names := ["tl", "th"]) (acoshTIR false) (.tcons (.f64 wOff1024) (.tcons (v# 1)
      (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1022) (.tcons (.f64 0) (.tcons (.mul64 (v# 0) (.f64 wHalfP1)) .tnil)))

/-- The kernel of `asinh_p1`, on `[a, …]`. -/
def asinhK1IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["off", "tl", "th"]) asinhArg1IR (lnP1IR P)

/-- The kernel of `acosh_p1`, on `[x, …]`. -/
def acoshK1IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["off", "tl", "th"]) acoshArg1IR (lnP1IR P)

/-- The kernel of `atanh_p1`, on `[a, …]`. -/
def atanhK1IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "atanh(a) ~= log(q + ql)/2 with q + ql ~= (1 + a)/(1 - a)") <|
  .mul64 (.unpack (names := ["ql", "q"]) (atanhTIR false)
      (.let_ "off" (.f64 wOff1024) (.let_ "ql" (v# 2) (.let_ "q" (v# 2) (lnP1IR P)))))
    (.f64 wHalfP1)

/-- `asinh_p1`. -/
def asinhP1IR (P : LQ64Words) : Exp [.f64] .f64 := asinhSIR 0x3e50000000000000 (asinhK1IR P)

/-- `acosh_p1`. -/
def acoshP1IR (P : LQ64Words) : Exp [.f64] .f64 := acoshSIR (acoshK1IR P)

/-- `atanh_p1`. -/
def atanhP1IR (P : LQ64Words) : Exp [.f64] .f64 := atanhSIR 0x3e50000000000000 (atanhK1IR P)

/-! ## The programs compute the models -/

private theorem asinhArg1IR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ) :
    asinhArg1IR.evalP pool (.cons a ρ) =
      ((asinhArg1 a).1, (asinhArg1 a).2.1, (asinhArg1 a).2.2, ()) := by
  unfold asinhArg1IR asinhArg1
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, asinhTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshArg1IR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ) :
    acoshArg1IR.evalP pool (.cons x ρ) =
      ((acoshArg1 x).1, (acoshArg1 x).2.1, (acoshArg1 x).2.2, ()) := by
  unfold acoshArg1IR acoshArg1
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte, acoshTIR_eval, Env.pushT,
      List.reverseAux]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhK1IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (asinhK1IR P).evalP pool (.cons a ρ) = asinhK1 P a := by
  simp only [asinhK1IR, Exp.evalP, asinhArg1IR_eval, Env.pushT, List.reverseAux, lnP1IR_eval,
    asinhK1]

private theorem acoshK1IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : (acoshK1IR P).evalP pool (.cons x ρ) = acoshK1 P x := by
  simp only [acoshK1IR, Exp.evalP, acoshArg1IR_eval, Env.pushT, List.reverseAux, lnP1IR_eval,
    acoshK1]

private theorem atanhK1IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : (atanhK1IR P).evalP pool (.cons a ρ) = atanhK1 P a := by
  simp only [atanhK1IR, atanhK1, Exp.evalP, atanhTIR_eval, Env.pushT, List.reverseAux, Env.get,
    lnP1IR_eval]

theorem asinhP1IR_eval (P : LQ64Words) (x : Binary64) :
    (asinhP1IR P).eval (.cons x .nil) = asinhP1F P x :=
  asinhSIR_eval (by norm_num) (fun pool a ρ => asinhK1IR_eval P pool a ρ) x

theorem acoshP1IR_eval (P : LQ64Words) (x : Binary64) :
    (acoshP1IR P).eval (.cons x .nil) = acoshP1F P x :=
  acoshSIR_eval (fun pool a ρ => acoshK1IR_eval P pool a ρ) x

theorem atanhP1IR_eval (P : LQ64Words) (x : Binary64) :
    (atanhP1IR P).eval (.cons x .nil) = atanhP1F P x :=
  atanhSIR_eval (by norm_num) (fun pool a ρ => atanhK1IR_eval P pool a ρ) x

end Mathri.Asinh
