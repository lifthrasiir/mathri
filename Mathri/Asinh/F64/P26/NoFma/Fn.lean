/-
The FMA-free binary64 `asinh_p26`, `acosh_p26` and `atanh_p26` as MathriIR programs, and their Lean
models: `Mathri.Asinh.F64.P26.Fn` with each FMA a product and a sum, on the kernel `ln26N`
(`Mathri.Asinh.F64.P26.NoFma.Kernel`):

    asinh:  a < 2^-13 → x;  a < 2^25 → ln26N(a + √(RN(a·a) + 1), 1024);  else ln26N(a, 1023)
    acosh:  x < 2^25: u = x - 1, r = √(RN(u·u) + 2u), r < 2^-13 → r, else ln26N(x + r, 1024);
            else ln26N(x, 1023)
    atanh:  a < 2^-13 → x;  ln26N((1 + a)/(1 - a), 1024)/2
-/
module

public import Mathri.Asinh.F64.P26.Fn
public import Mathri.Asinh.F64.P26.NoFma.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-! ## The Lean models -/

/-- The arguments `(off, th)` of the kernel for `asinh a`. -/
def asinhArg26N (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then
    (d64 wOff1024, a + ExecFloat.Binary.sqrt (a * a + d64 wOne26))
  else (d64 wOff1023, a)

/-- `r = √(RN(u·u) + 2u)`, `u = x - 1`. -/
def acoshR26N (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((x - d64 wOne26) * (x - d64 wOne26) +
    ((x - d64 wOne26) + (x - d64 wOne26)))

/-- The arguments `(off, th, r)` of the kernel for `acosh x`. -/
def acoshArg26N (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then (d64 wOff1024, x + acoshR26N x, acoshR26N x)
  else (d64 wOff1023, x, x)

/-- The kernel of `asinh_p26` without FMA, for a finite `a ≥ 2^-13`. -/
def asinhK26N (P : LQ64Words) (a : Binary64) : Binary64 :=
  ln26N P (asinhArg26N a).2 (asinhArg26N a).1

/-- The kernel of `acosh_p26` without FMA, for a finite `x > 1`. -/
def acoshK26N (P : LQ64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 (acoshArg26N x).2.2).toNat < wTiny26 then (acoshArg26N x).2.2
  else ln26N P (acoshArg26N x).2.1 (acoshArg26N x).1

/-- The kernel of `atanh_p26` without FMA, for `2^-13 ≤ a < 1`. -/
def atanhK26N (P : LQ64Words) (a : Binary64) : Binary64 :=
  ln26N P ((d64 wOne26 + a) / (d64 wOne26 - a)) (d64 wOff1024) * d64 wHalfP1

/-- `asinh_p26` without FMA. -/
def asinhP26NF (P : LQ64Words) : Binary64 → Binary64 := asinhS wTiny26 (asinhK26N P)

/-- `acosh_p26` without FMA. -/
def acoshP26NF (P : LQ64Words) : Binary64 → Binary64 := acoshS (acoshK26N P)

/-- `atanh_p26` without FMA. -/
def atanhP26NF (P : LQ64Words) : Binary64 → Binary64 := atanhS wTiny26 (atanhK26N P)

/-! ## The programs -/

/-- The arguments `(off, th)` for `asinh a`, on `[a, …]`. -/
def asinhArg26NIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "asinh(a) = log(a + sqrt(a^2 + 1)) below 2^25; above, log(2a) = log(a) + log 2
      (off = 1023).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    (.tcons (.f64 wOff1024)
      (.tcons (.add64 (v# 0) (.sqrt64 (.add64 (.mul64 (v# 0) (v# 0)) (.f64 wOne26)))) .tnil))
    (.tcons (.f64 wOff1023) (.tcons (v# 0) .tnil))

/-- `r`, on `[x, …]`. -/
def acoshR26NIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- u: [x, …]
  .note (.rem "u = x - 1 and r = sqrt(u^2 + 2u) = sqrt(x^2 - 1).") <|
  .let_ "u" (.sub64 (v# 0) (.f64 wOne26))
  -- [u, x, …]
  (.sqrt64 (.add64 (.mul64 (v# 0) (v# 0)) (.add64 (v# 0) (v# 0))))

/-- The arguments `(off, th, r)` for `acosh x`, on `[x, …]`. -/
def acoshArg26NIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "acosh(x) = log(x + sqrt(x^2 - 1)) below 2^25; above, log(2x) = log(x) + log 2
      (off = 1023).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [r, x, …]
    (.let_ "r" acoshR26NIR
      (.tcons (.f64 wOff1024) (.tcons (.add64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1023) (.tcons (v# 0) (.tcons (v# 0) .tnil)))

/-- The kernel of `asinh_p26` without FMA, on `[a, …]`. -/
def asinhK26NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [th, off, a, …] after the swap
  .unpack (names := ["off", "th"]) asinhArg26NIR (.let_ "off" (v# 1) (.let_ "th" (v# 1) (ln26NIR P)))

/-- The kernel of `acosh_p26` without FMA, on `[x, …]`. -/
def acoshK26NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [r, th, off, x, …]
  .unpack (names := ["off", "th", "r"]) acoshArg26NIR
    (.note (.rem "x close to 1 (r < 2^-13): r itself is acosh(x) within the accuracy.") <|
     .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wTiny26))) (v# 0)
      (.let_ "off" (v# 2) (.let_ "th" (v# 2) (ln26NIR P))))

/-- The kernel of `atanh_p26` without FMA, on `[a, …]`. -/
def atanhK26NIR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "atanh(a) = log((1 + a)/(1 - a)) / 2.") <|
  .mul64
    (.let_ "th" (.div64 (.add64 (.f64 wOne26) (v# 0)) (.sub64 (.f64 wOne26) (v# 0)))
      (.let_ "off" (.f64 wOff1024) (.let_ "th" (v# 1) (ln26NIR P))))
    (.f64 wHalfP1)

/-- `asinh_p26` without FMA. -/
def asinhP26NIR (P : LQ64Words) : Exp [.f64] .f64 := asinhSIR wTiny26 (asinhK26NIR P)

/-- `acosh_p26` without FMA. -/
def acoshP26NIR (P : LQ64Words) : Exp [.f64] .f64 := acoshSIR (acoshK26NIR P)

/-- `atanh_p26` without FMA. -/
def atanhP26NIR (P : LQ64Words) : Exp [.f64] .f64 := atanhSIR wTiny26 (atanhK26NIR P)

/-! ## The programs compute the models -/

private theorem asinhArg26NIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : asinhArg26NIR.evalP pool (.cons a ρ) =
      ((asinhArg26N a).1, (asinhArg26N a).2, ()) := by
  unfold asinhArg26NIR asinhArg26N
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshArg26NIR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : acoshArg26NIR.evalP pool (.cons x ρ) =
      ((acoshArg26N x).1, (acoshArg26N x).2.1, (acoshArg26N x).2.2, ()) := by
  unfold acoshArg26NIR acoshArg26N acoshR26NIR acoshR26N
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhK26NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) : (asinhK26NIR P).evalP pool (.cons a ρ) = asinhK26N P a := by
  simp only [asinhK26NIR, Exp.evalP, asinhArg26NIR_eval, Env.pushT, List.reverseAux, Env.get,
    ln26NIR_eval, asinhK26N]

private theorem acoshK26NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (acoshK26NIR P).evalP pool (.cons x ρ) = acoshK26N P x := by
  simp only [acoshK26NIR, Exp.evalP, acoshArg26NIR_eval, Env.pushT, List.reverseAux, Env.get,
    ln26NIR_eval, acoshK26N, decide_eq_true_eq, BitVec.toNat_ofNat]
  rfl

private theorem atanhK26NIR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) : (atanhK26NIR P).evalP pool (.cons a ρ) = atanhK26N P a := by
  simp only [atanhK26NIR, atanhK26N, Exp.evalP, Env.get, ln26NIR_eval]

theorem asinhP26NIR_eval (P : LQ64Words) (x : Binary64) :
    (asinhP26NIR P).eval (.cons x .nil) = asinhP26NF P x :=
  asinhSIR_eval (by norm_num [wTiny26]) (fun pool a ρ => asinhK26NIR_eval P pool a ρ) x

theorem acoshP26NIR_eval (P : LQ64Words) (x : Binary64) :
    (acoshP26NIR P).eval (.cons x .nil) = acoshP26NF P x :=
  acoshSIR_eval (fun pool a ρ => acoshK26NIR_eval P pool a ρ) x

theorem atanhP26NIR_eval (P : LQ64Words) (x : Binary64) :
    (atanhP26NIR P).eval (.cons x .nil) = atanhP26NF P x :=
  atanhSIR_eval (by norm_num [wTiny26]) (fun pool a ρ => atanhK26NIR_eval P pool a ρ) x

end Mathri.Asinh
