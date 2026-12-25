/-
The binary64 `asinh_p26`, `acosh_p26` and `atanh_p26` as MathriIR programs, and their Lean models:
single-word reductions, then the kernel `ln26` (`Mathri.Asinh.F64.P26.Kernel`):

    asinh:  a < 2^-13 → x;  a < 2^25 → ln26(a + √(a·a + 1), 1024);  else ln26(a, 1023)  (log 2a)
    acosh:  x < 2^25: u = x - 1, r = √(u·u + 2u), r < 2^-13 → r, else ln26(x + r, 1024);
            else ln26(x, 1023)                                                         (log 2x)
    atanh:  a < 2^-13 → x;  ln26((1 + a)/(1 - a), 1024)/2

The programs need FMA.
-/
module

public import Mathri.Asinh.F64.Shell
public import Mathri.Asinh.F64.P26.Kernel
public import Mathri.Asinh.F64.Fn

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats

/-- The word of `1023`: `off` for `log(th) + log 2`. -/
def wOff1023 : Nat := 0x408ff80000000000

/-- The word of `1`. -/
def wOne26 : Nat := 0x3ff0000000000000

/-- The word of `2^-13`: below it, `x` itself (`asinh`, `atanh`), or `r` (`acosh`). -/
def wTiny26 : Nat := 0x3f20000000000000

/-! ## The Lean models -/

/-- The arguments `(off, th)` of the kernel for `asinh a`. -/
def asinhArg26 (a : Binary64) : Binary64 × Binary64 :=
  if (F64.bits64 a).toNat < wBig.toNat then
    (d64 wOff1024, a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26)))
  else (d64 wOff1023, a)

/-- `r = √(u·u + 2u)`, `u = x - 1`. -/
def acoshR26 (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt (ExecFloat.Binary.fma (x - d64 wOne26) (x - d64 wOne26)
    ((x - d64 wOne26) + (x - d64 wOne26)))

/-- The arguments `(off, th, r)` of the kernel for `acosh x`. -/
def acoshArg26 (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  if (F64.bits64 x).toNat < wBig.toNat then (d64 wOff1024, x + acoshR26 x, acoshR26 x)
  else (d64 wOff1023, x, x)

/-- The kernel of `asinh_p26`, for a finite `a ≥ 2^-13`. -/
def asinhK26 (P : LQ64Words) (a : Binary64) : Binary64 :=
  ln26 P (asinhArg26 a).2 (asinhArg26 a).1

/-- The kernel of `acosh_p26`, for a finite `x > 1`. -/
def acoshK26 (P : LQ64Words) (x : Binary64) : Binary64 :=
  if (F64.bits64 (acoshArg26 x).2.2).toNat < wTiny26 then (acoshArg26 x).2.2
  else ln26 P (acoshArg26 x).2.1 (acoshArg26 x).1

/-- The kernel of `atanh_p26`, for `2^-13 ≤ a < 1`. -/
def atanhK26 (P : LQ64Words) (a : Binary64) : Binary64 :=
  ln26 P ((d64 wOne26 + a) / (d64 wOne26 - a)) (d64 wOff1024) * d64 wHalfP1

/-- `asinh_p26`. -/
def asinhP26F (P : LQ64Words) : Binary64 → Binary64 := asinhS wTiny26 (asinhK26 P)

/-- `acosh_p26`. -/
def acoshP26F (P : LQ64Words) : Binary64 → Binary64 := acoshS (acoshK26 P)

/-- `atanh_p26`. -/
def atanhP26F (P : LQ64Words) : Binary64 → Binary64 := atanhS wTiny26 (atanhK26 P)

/-! ## The programs -/

/-- The arguments `(off, th)` for `asinh a`, on `[a, …]`. -/
def asinhArg26IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "asinh(a) = log(a + sqrt(a^2 + 1)) below 2^25; above, log(2a) = log(a) + log 2
      (off = 1023).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    (.tcons (.f64 wOff1024)
      (.tcons (.add64 (v# 0) (.sqrt64 (.fma64 (v# 0) (v# 0) (.f64 wOne26)))) .tnil))
    (.tcons (.f64 wOff1023) (.tcons (v# 0) .tnil))

/-- `r`, on `[x, …]`. -/
def acoshR26IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- u: [x, …]
  .note (.rem "u = x - 1 and r = sqrt(u^2 + 2u) = sqrt(x^2 - 1).") <|
  .let_ "u" (.sub64 (v# 0) (.f64 wOne26))
  -- [u, x, …]
  (.sqrt64 (.fma64 (v# 0) (v# 0) (.add64 (v# 0) (v# 0))))

/-- The arguments `(off, th, r)` for `acosh x`, on `[x, …]`. -/
def acoshArg26IR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "acosh(x) = log(x + sqrt(x^2 - 1)) below 2^25; above, log(2x) = log(x) + log 2
      (off = 1023).") <|
  .ite (.ult (.bits64 (v# 0)) (.word wBig))
    -- [r, x, …]
    (.let_ "r" acoshR26IR
      (.tcons (.f64 wOff1024) (.tcons (.add64 (v# 1) (v# 0)) (.tcons (v# 0) .tnil))))
    (.tcons (.f64 wOff1023) (.tcons (v# 0) (.tcons (v# 0) .tnil)))

/-- The kernel of `asinh_p26`, on `[a, …]`. -/
def asinhK26IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [th, off, a, …] after the swap
  .unpack (names := ["off", "th"]) asinhArg26IR (.let_ "" (v# 1) (.let_ "" (v# 1) (ln26IR P)))

/-- The kernel of `acosh_p26`, on `[x, …]`. -/
def acoshK26IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [r, th, off, x, …]
  .unpack (names := ["off", "th", "r"]) acoshArg26IR
    (.note (.rem "x close to 1 (r < 2^-13): r itself is acosh(x) within the accuracy.") <|
     .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wTiny26))) (v# 0)
      (.let_ "" (v# 2) (.let_ "" (v# 2) (ln26IR P))))

/-- The kernel of `atanh_p26`, on `[a, …]`. -/
def atanhK26IR (P : LQ64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "atanh(a) = log((1 + a)/(1 - a)) / 2.") <|
  .mul64
    (.let_ "th" (.div64 (.add64 (.f64 wOne26) (v# 0)) (.sub64 (.f64 wOne26) (v# 0)))
      (.let_ "off" (.f64 wOff1024) (.let_ "" (v# 1) (ln26IR P))))
    (.f64 wHalfP1)

/-- `asinh_p26`. -/
def asinhP26IR (P : LQ64Words) : Exp [.f64] .f64 := asinhSIR wTiny26 (asinhK26IR P)

/-- `acosh_p26`. -/
def acoshP26IR (P : LQ64Words) : Exp [.f64] .f64 := acoshSIR (acoshK26IR P)

/-- `atanh_p26`. -/
def atanhP26IR (P : LQ64Words) : Exp [.f64] .f64 := atanhSIR wTiny26 (atanhK26IR P)

/-! ## The programs compute the models -/

private theorem asinhArg26IR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64)
    (ρ : Env Γ) : asinhArg26IR.evalP pool (.cons a ρ) =
      ((asinhArg26 a).1, (asinhArg26 a).2, ()) := by
  unfold asinhArg26IR asinhArg26
  by_cases h : (F64.bits64 a).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem acoshArg26IR_eval (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : acoshArg26IR.evalP pool (.cons x ρ) =
      ((acoshArg26 x).1, (acoshArg26 x).2.1, (acoshArg26 x).2.2, ()) := by
  unfold acoshArg26IR acoshArg26 acoshR26IR acoshR26
  by_cases h : (F64.bits64 x).toNat < wBig.toNat
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, h, ↓reduceIte]

private theorem asinhK26IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) : (asinhK26IR P).evalP pool (.cons a ρ) = asinhK26 P a := by
  simp only [asinhK26IR, Exp.evalP, asinhArg26IR_eval, Env.pushT, List.reverseAux, Env.get,
    ln26IR_eval, asinhK26]

private theorem acoshK26IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) : (acoshK26IR P).evalP pool (.cons x ρ) = acoshK26 P x := by
  simp only [acoshK26IR, Exp.evalP, acoshArg26IR_eval, Env.pushT, List.reverseAux, Env.get,
    ln26IR_eval, acoshK26, decide_eq_true_eq, BitVec.toNat_ofNat]
  rfl

private theorem atanhK26IR_eval (P : LQ64Words) (pool : Nat → Binary32) {Γ : List Ty}
    (a : Binary64) (ρ : Env Γ) : (atanhK26IR P).evalP pool (.cons a ρ) = atanhK26 P a := by
  simp only [atanhK26IR, atanhK26, Exp.evalP, Env.get, ln26IR_eval]

theorem asinhP26IR_eval (P : LQ64Words) (x : Binary64) :
    (asinhP26IR P).eval (.cons x .nil) = asinhP26F P x :=
  asinhSIR_eval (by norm_num [wTiny26]) (fun pool a ρ => asinhK26IR_eval P pool a ρ) x

theorem acoshP26IR_eval (P : LQ64Words) (x : Binary64) :
    (acoshP26IR P).eval (.cons x .nil) = acoshP26F P x :=
  acoshSIR_eval (fun pool a ρ => acoshK26IR_eval P pool a ρ) x

theorem atanhP26IR_eval (P : LQ64Words) (x : Binary64) :
    (atanhP26IR P).eval (.cons x .nil) = atanhP26F P x :=
  atanhSIR_eval (by norm_num [wTiny26]) (fun pool a ρ => atanhK26IR_eval P pool a ρ) x

end Mathri.Asinh
