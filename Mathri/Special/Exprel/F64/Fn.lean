/-
The binary64 `sqrt1pm1` (within `2^2` ulp), `exprel` and `log1mexp` (within `2^3`), in
round-to-nearest with no axiom, around any `e^x` (`E`), `e^x - 1` (`M`), `log(1 + x)` (`L`) and
`log x` (`G`) within one ulp:

    sqrt1pm1:  |x| < 2^-60          x/2
               -1 ≤ x ≤ 2^110       x/(√(1 + x) + 1)
               x > 2^110            √x
    exprel:    |x| < 2^-60          1
               x < -64              -1/x
               -64 ≤ x ≤ 709        M(x)/x
               x > 709              E(x/2)·(E(x/2)/x),  +∞ past 0x1.662dae9df3736p+9
    log1mexp:  x < -40              -E(x)
               -40 ≤ x < -45/64     L(-E(x))
               -45/64 ≤ x           G(-M(x))
               -2^-60 < x < 0       G(-x)
-/
module

public import Mathri.Special.Exprel.F64.Err
public import Mathri.Special.Exprel.F64.ErrSqrt
public import Mathri.Special.Logistic.Spec
public import Mathri.Special.Logistic.F32.Fn

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.IR Mathri.F64 Mathri.Special.Logistic FloatLib.Floats
open Mathri.Special.Logistic (call1 call1_eval body_eval)

def wM60 : Nat := 0xbc30000000000000
def wP60 : Nat := 0x3c30000000000000
def w110 : Nat := 0x46d0000000000000
def w709 : Nat := 0x4086280000000000
def wM64' : Nat := 0xc050000000000000
def wM40' : Nat := 0xc044000000000000
def wM45 : Nat := 0xbfe6800000000000
/-- The least binary64 whose `exprel` is above `2^1024`. -/
def wOvf64 : Nat := 0x408662dae9df3737

/-! ## The models -/

/-- The shell: `body x` on a finite `x`, `cp`, `cn` at `±∞`, NaN on NaN. -/
def shD (body : Binary64 → Binary64) (cp cn : BitVec 64) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  if decide ((ux &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat) then body x
  else if decide (ux = 0x7ff0000000000000#64) then f64w cp.toNat
  else if decide (ux = 0xfff0000000000000#64) then f64w cn.toNat
  else f64w (0x7ff8000000000000#64).toNat

/-- `|x| < 2^-60`. -/
def tinyD (x : Binary64) : Bool :=
  if decide (f64w wM60 < x) then decide (x < f64w wP60) else false

def sqD (x : Binary64) : Binary64 :=
  if decide (x < f64w 0xbff0000000000000) then f64w (0x7ff8000000000000#64).toNat
  else if tinyD x then
    (if (if decide (x < f64w 0) then true else decide (f64w 0 < x)) then x * f64w 0x3fe0000000000000
      else x)
  else if decide (f64w w110 < x) then ExecFloat.Binary.sqrt x
  else sqK x

def exD (E M : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if tinyD x then f64w 0x3ff0000000000000
  else if decide (x < f64w wM64') then f64w 0xbff0000000000000 / x
  else if decide (f64w w709 < x) then
    (if decide (x < f64w wOvf64) then exTop E x else f64w (0x7ff0000000000000#64).toNat)
  else M x / x

def lmD (E M L G : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if decide (x < f64w 0) then
    (if decide (x < f64w wM40') then -(E x)
    else if decide (x < f64w wM45) then L (-(E x))
    else if decide (f64w wM60 < x) then G (-x)
    else G (-(M x)))
  else if decide (f64w 0 < x) then f64w (0x7ff8000000000000#64).toNat
  else f64w (0xfff0000000000000#64).toNat

/-! ## The programs -/

def k64 {Γ : List Ty} (w : BitVec 64) : Exp Γ .f64 := .ofBits64 (.word w)

/-- `shD`, in the context `[x]`. -/
def shDIR (body cp cn : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
      (.word 0x7ff0000000000000#64)) true) body
  (.ite (.eq (.bits64 (v# 0)) (.word 0x7ff0000000000000#64)) cp
  (.ite (.eq (.bits64 (v# 0)) (.word 0xfff0000000000000#64)) cn (k64 0x7ff8000000000000#64)))

def tinyIR : Exp [.f64] .bool :=
  .ite (.lt64 (.f64 wM60) (v# 0)) (.lt64 (v# 0) (.f64 wP60)) (.bconst false)

def nanIR : Exp [.f64] .f64 := .flag .invalid (v# 0) (k64 0x7ff8000000000000#64)

def sqrt1pm1Fn64 (name : String) : Fn1D :=
  ⟨name, shDIR
    (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000)) nanIR
    (.ite tinyIR
      (.ite (.ite (.lt64 (v# 0) (.f64 0)) (.bconst true) (.lt64 (.f64 0) (v# 0)))
        (.mul64 (v# 0) (.f64 0x3fe0000000000000)) (v# 0))
    (.ite (.lt64 (.f64 w110) (v# 0)) (.sqrt64 (v# 0))
      (.div64 (v# 0) (.add64 (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (v# 0)))
        (.f64 0x3ff0000000000000))))))
    (k64 0x7ff0000000000000#64) nanIR⟩

def exprelFn64 (E M : Fn1D) (name : String) : Fn1D :=
  ⟨name, shDIR
    (.ite tinyIR (.f64 0x3ff0000000000000)
    (.ite (.lt64 (v# 0) (.f64 wM64')) (.div64 (.f64 0xbff0000000000000) (v# 0))
    (.ite (.lt64 (.f64 w709) (v# 0))
      (.ite (.lt64 (v# 0) (.f64 wOvf64))
        -- e: [e, x]
        (.let_ "e" (call1 "exprel_exp" .hot E.body (.mul64 (v# 0) (.f64 0x3fe0000000000000)))
          (.mul64 (v# 0) (.div64 (v# 0) (v# 1))))
        (.flag .overflow (v# 0) (k64 0x7ff0000000000000#64)))
      (.div64 (call1 "exprel_expm1" .hot M.body (v# 0)) (v# 0)))))
    (k64 0x7ff0000000000000#64) (.f64 0)⟩

/-- The call of a part: inlined, or for a binary32 function that runs the body on up to 16 lanes a C
function of its own (`Mathri.Emit.Vec.isFramed`), which keeps the stack frame within a page. -/
def partIR (wide : Bool) (name : String) (b : Exp [.f64] .f64) {Γ : List Ty} (a : Exp Γ .f64) :
    Exp Γ .f64 :=
  if wide then call1 (name ++ "_frame") .dontCare b a else call1 name .hot b a

def log1mexpFn64 (E M L G : Fn1D) (name : String) (wide : Bool := false) : Fn1D :=
  ⟨name, shDIR
    (.ite (.lt64 (v# 0) (.f64 0))
      (.ite (.lt64 (v# 0) (.f64 wM40')) (.neg64 (partIR wide "exprel_exp" E.body (v# 0)))
      (.ite (.lt64 (v# 0) (.f64 wM45))
        (partIR wide "exprel_log1p" L.body (.neg64 (partIR wide "exprel_exp" E.body (v# 0))))
      (.ite (.lt64 (.f64 wM60) (v# 0)) (partIR wide "exprel_logd" G.body (.neg64 (v# 0)))
        (partIR wide "exprel_logd" G.body (.neg64 (partIR wide "exprel_expm1" M.body (v# 0)))))))
    (.ite (.lt64 (.f64 0) (v# 0)) nanIR (.flag .divByZero (v# 0) (k64 0xfff0000000000000#64))))
    nanIR (k64 0x8000000000000000#64)⟩

/-! ## They agree -/

theorem shDIR_run {body cp cn : Exp [.f64] .f64} {bF : Binary64 → Binary64} {wp wn : BitVec 64}
    (name : String)
    (hb : ∀ x, body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = bF x)
    (hp : ∀ x, cp.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      f64w wp.toNat)
    (hn : ∀ x, cn.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      f64w wn.toNat) :
    (Fn1D.mk name (shDIR body cp cn)).run = shD bF wp wn := by
  funext x
  rw [← Fn1D.runM_nearest]
  simp only [Fn1D.runM, shDIR, Exp.evalM, Env.get, hb, hp, hn]
  rfl

theorem tinyIR_eval (x : Binary64) :
    tinyIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = tinyD x := by
  simp only [tinyIR, Exp.evalM, Env.get]; rfl

theorem nanIR_eval (x : Binary64) :
    nanIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      f64w (0x7ff8000000000000#64).toNat := rfl

theorem sqrt1pm1Fn64_run (name : String) :
    (sqrt1pm1Fn64 name).run = shD sqD 0x7ff0000000000000#64 0x7ff8000000000000#64 :=
  shDIR_run name (fun x => by
    simp only [Exp.evalM, tinyIR_eval, nanIR_eval, Env.get]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem exprelFn64_run (E M : Fn1D) (name : String) :
    (exprelFn64 E M name).run = shD (exD E.run M.run) 0x7ff0000000000000#64 0#64 :=
  shDIR_run name (fun x => by
    simp only [Exp.evalM, tinyIR_eval, call1_eval, body_eval, Env.get]; rfl)
    (fun _ => rfl) (fun _ => rfl)

theorem log1mexpFn64_run (E M L G : Fn1D) (name : String) (wide : Bool := false) :
    (log1mexpFn64 E M L G name wide).run =
      shD (lmD E.run M.run L.run G.run) 0x7ff8000000000000#64 0x8000000000000000#64 :=
  shDIR_run name (fun x => by
    cases wide <;>
    · simp only [partIR, Exp.evalM, nanIR_eval, call1_eval, body_eval, Env.get, ite_true, ite_false,
        Bool.false_eq_true]
      rfl)
    (fun _ => rfl) (fun _ => rfl)

end Mathri.Special.Exprel
