/-
The binary32 `exprel`, `log1mexp`, `log1pmx` and `sqrt1pm1` within one ulp in round-to-nearest, with
no axiom, as MathriIR programs and their Lean models: a binary64 value within `2^-26` relatively
(`Mathri.Special.Exprel.F32.P0.Err`, `ErrLog`), rounded once. A shell (`shG`) sends the finite inputs, as
`y = (double)x`, to the function's body and the others to constants.
-/
module

public import Mathri.Special.Exprel.F32.P0.ErrLog
public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Logistic.F32.Fn

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.IR Mathri.F64 Mathri.Special.Logistic FloatLib.Floats
open Mathri.Special.Logistic (cF32 cCR call1 call1_eval body_eval)

/-- `0x1.75086ap+6`, the least binary32 past the domain of `exprelf`; `-104`; `2^-200`. -/
def wOvf : Nat := 0x40575086a0000000

/-! ## The models -/

/-- The shell: `body x y` on a finite `x`, `cp`, `cn` at `±∞`, NaN on NaN. -/
def shG (body : Binary32 → Binary64 → Binary32) (cp cn : BitVec 32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if decide ((ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat) then body x (extF x)
  else if decide (ux = 0x7f800000#32) then cF32 cp
  else if decide (ux = 0xff800000#32) then cF32 cn
  else cF32 0x7fc00000#32

/-- `exprel`: `+∞` past the domain. -/
def exB (E : Binary64 → Binary64) (_ : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < f64w wOvf) then rndF (exQ E y) else cF32 0x7f800000#32

/-- `log1mexp`: `-2^-200` rounded up to `-104`. -/
def lmB (E L G : Binary64 → Binary64) (_ : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < f64w 0) then
    if decide (f64w wM104 < y) then rndF (lmQ E L G y) else cF32 0x80000000#32
  else if decide (f64w 0 < y) then cF32 0x7fc00000#32
  else cF32 0xff800000#32

/-- `log1pmx`. -/
def lpB (L : Binary64 → Binary64) (_ : Binary32) (y : Binary64) : Binary32 :=
  if decide (f64w 0xbff0000000000000 < y) then
    if (if decide (y < f64w 0) then true else decide (f64w 0 < y)) then rndF (lpQ L y) else cF32 0#32
  else if decide (y < f64w 0xbff0000000000000) then cF32 0x7fc00000#32
  else cF32 0xff800000#32

/-- `sqrt1pm1`: `±0` are themselves. -/
def sqB (x : Binary32) (y : Binary64) : Binary32 :=
  if decide (y < f64w 0xbff0000000000000) then cF32 0x7fc00000#32
  else if (if decide (y < f64w 0) then true else decide (f64w 0 < y)) then rndF (sqQ y) else x

/-! ## The programs -/

/-- `shG`, in the context `[x]`; `body` in `[y, x]`. -/
def shIR (body : Exp [.f64, .f32] .f32) (cp cn : Exp [.f64, .f32] .f32) : Exp [.f32] .f32 :=
  -- y: [y, x]
  .let_ "y" (.ext (v# 0))
  (.ite (.expect (.ult (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true) body
  (.ite (.eq (.bits (v# 1)) (.word 0x7f800000#32)) cp
  (.ite (.eq (.bits (v# 1)) (.word 0xff800000#32)) cn (.ofBits (.word 0x7fc00000#32)))))

def k32 (w : BitVec 32) : Exp [.f64, .f32] .f32 := .ofBits (.word w)

/-- `exQ`, in the context `[y]`. -/
def exQIR (E : Fn1D) : Exp [.f64] .f64 :=
  .ite (.lt64 (v# 0) (.f64 wM64)) (.div64 (.f64 0xbff0000000000000) (v# 0))
  (.ite (.ite (.lt64 (.f64 wM16) (v# 0)) (.lt64 (v# 0) (.f64 w16)) (.bconst false))
    (.add64 (.f64 0x3ff0000000000000) (.mul64 (v# 0)
      (.add64 (.f64 0x3fe0000000000000) (.mul64 (v# 0) (.f64 wSixth)))))
    (.div64 (.sub64 (call1 "exprel_exp" .hot E.body (v# 0)) (.f64 0x3ff0000000000000)) (v# 0)))

/-- `lmQ`, in the context `[y]`. -/
def lmQIR (E L G : Fn1D) : Exp [.f64] .f64 :=
  .ite (.lt64 (v# 0) (.f64 wM16))
    (call1 "exprel_log1p" .hot L.body (.neg64 (call1 "exprel_exp" .hot E.body (v# 0))))
    (.add64 (call1 "exprel_log" .cold G.body (.neg64 (v# 0))) (.mul64 (.f64 0x3fe0000000000000) (v# 0)))

/-- `lpQ`, in the context `[y]`. -/
def lpQIR (L : Fn1D) : Exp [.f64] .f64 :=
  .ite (.ite (.lt64 (.f64 wM16) (v# 0)) (.lt64 (v# 0) (.f64 w16)) (.bconst false))
    (.mul64 (.mul64 (v# 0) (v# 0)) (.sub64 (.mul64 (v# 0) (.f64 wThird)) (.f64 0x3fe0000000000000)))
    (.sub64 (call1 "exprel_log1p" .hot L.body (v# 0)) (v# 0))

/-- `sqQ`, in the context `[y]`. -/
def sqQIR : Exp [.f64] .f64 :=
  .div64 (v# 0) (.add64 (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (v# 0))) (.f64 0x3ff0000000000000))

def exprelFn (E : Fn1D) (name : String) : Fn1 :=
  ⟨name, shIR (.ite (.lt64 (v# 0) (.f64 wOvf)) (.rnd (call1 "exprelf_ker" .hot (exQIR E) (v# 0)))
      (.flag .overflow (v# 1) (k32 0x7f800000#32)))
    (k32 0x7f800000#32) (k32 0#32)⟩

def log1mexpFn (E L G : Fn1D) (name : String) : Fn1 :=
  ⟨name, shIR (.ite (.lt64 (v# 0) (.f64 0))
      (.ite (.lt64 (.f64 wM104) (v# 0)) (.rnd (call1 "log1mexpf_ker" .hot (lmQIR E L G) (v# 0)))
        (.flag .underflow (v# 1) (k32 0x80000000#32)))
      (.ite (.lt64 (.f64 0) (v# 0)) (.flag .invalid (v# 1) (k32 0x7fc00000#32))
        (.flag .divByZero (v# 1) (k32 0xff800000#32))))
    (.flag .invalid (v# 1) (k32 0x7fc00000#32)) (k32 0x80000000#32)⟩

def log1pmxFn (L : Fn1D) (name : String) : Fn1 :=
  ⟨name, shIR (.ite (.lt64 (.f64 0xbff0000000000000) (v# 0))
      (.ite (.ite (.lt64 (v# 0) (.f64 0)) (.bconst true) (.lt64 (.f64 0) (v# 0)))
        (.rnd (call1 "log1pmxf_ker" .hot (lpQIR L) (v# 0))) (k32 0#32))
      (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000)) (.flag .invalid (v# 1) (k32 0x7fc00000#32))
        (.flag .divByZero (v# 1) (k32 0xff800000#32))))
    (k32 0xff800000#32) (.flag .invalid (v# 1) (k32 0x7fc00000#32))⟩

def sqrt1pm1Fn (name : String) : Fn1 :=
  ⟨name, shIR (.ite (.lt64 (v# 0) (.f64 0xbff0000000000000))
      (.flag .invalid (v# 1) (k32 0x7fc00000#32))
      (.ite (.ite (.lt64 (v# 0) (.f64 0)) (.bconst true) (.lt64 (.f64 0) (v# 0)))
        (.rnd (call1 "sqrt1pm1f_ker" .hot sqQIR (v# 0))) (v# 1)))
    (k32 0x7f800000#32) (.flag .invalid (v# 1) (k32 0x7fc00000#32))⟩

/-! ## They agree -/

theorem shIR_run {body : Exp [.f64, .f32] .f32} {bF : Binary32 → Binary64 → Binary32}
    {cp cn : Exp [.f64, .f32] .f32} {wp wn : BitVec 32} (name : String)
    (hb : ∀ x y, body.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) = bF x y)
    (hp : ∀ ρ, cp.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF32 wp)
    (hn : ∀ ρ, cn.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF32 wn) :
    (Fn1.mk name (shIR body cp cn)).run = shG bF wp wn := by
  funext x
  rw [← Fn1.runM_nearest]
  simp only [Fn1.runM, shIR, Exp.evalM, Env.get, hb, hp, hn]
  rfl

theorem exQIR_eval (E : Fn1D) (y : Binary64) :
    (exQIR E).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      exQ E.run y := by
  simp only [exQIR, Exp.evalM, call1_eval, body_eval, Env.get]; rfl

theorem lmQIR_eval (E L G : Fn1D) (y : Binary64) :
    (lmQIR E L G).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      lmQ E.run L.run G.run y := by
  simp only [lmQIR, Exp.evalM, call1_eval, body_eval, Env.get]; rfl

theorem lpQIR_eval (L : Fn1D) (y : Binary64) :
    (lpQIR L).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) =
      lpQ L.run y := by
  simp only [lpQIR, Exp.evalM, call1_eval, body_eval, Env.get]; rfl

theorem sqQIR_eval (y : Binary64) :
    sqQIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons y .nil) = sqQ y := by
  simp only [sqQIR, Exp.evalM, Env.get]; rfl

theorem exprelFn_run (E : Fn1D) (name : String) :
    (exprelFn E name).run = shG (exB E.run) 0x7f800000#32 0#32 :=
  shIR_run name (fun x y => by
    simp only [Exp.evalM, call1_eval, exQIR_eval, Env.get, k32]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem log1mexpFn_run (E L G : Fn1D) (name : String) :
    (log1mexpFn E L G name).run = shG (lmB E.run L.run G.run) 0x7fc00000#32 0x80000000#32 :=
  shIR_run name (fun x y => by
    simp only [Exp.evalM, call1_eval, lmQIR_eval, Env.get, k32]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem log1pmxFn_run (L : Fn1D) (name : String) :
    (log1pmxFn L name).run = shG (lpB L.run) 0xff800000#32 0x7fc00000#32 :=
  shIR_run name (fun x y => by
    simp only [Exp.evalM, call1_eval, lpQIR_eval, Env.get, k32]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem sqrt1pm1Fn_run (name : String) :
    (sqrt1pm1Fn name).run = shG sqB 0x7f800000#32 0x7fc00000#32 :=
  shIR_run name (fun x y => by
    simp only [Exp.evalM, call1_eval, sqQIR_eval, Env.get, k32]; rfl) (fun _ => rfl) (fun _ => rfl)

end Mathri.Special.Exprel
