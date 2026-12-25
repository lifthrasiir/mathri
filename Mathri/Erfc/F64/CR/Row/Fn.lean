/-
The first stage of `erfc_cr` with FMA (docs/erfc.md), to nearest, as a Lean model and a MathriIR
program: the kernel of `Mathri.Erfc.F64.Row.Fn` and the rounding test of `erf_cr`. A rejected `x`
(about 0.9%) and every other one take the program of every mode, a cold call.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erf.F64.CR.Row.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-! ## The model -/

/-- `erfc`, `g` the program of every mode. -/
def erfcRowF (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    if rowAcc (erfcRowK T x (f64w (absW x).toNat))
        (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12) then
      ztY (erfcRowK T x (f64w (absW x).toNat)).1 (erfcRowK T x (f64w (absW x).toNat)).2
    else g x
  else g x

/-! ## The program -/

/-- `erfc` to nearest. -/
def erfcRowIR (T : List (BitVec 64)) (g : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  erfcHeadIR rcLo rcP T
    -- [l, s, …], then [c, y, l, s, zs, z, r', r, S, a, m, ax, ux, x]
    (.let_ (.add64 (v# 1) (v# 0)) <|
     .let_ (rwIR T (v# 5) 12) <|
     .ite rowAccIR (v# 1) (g.cold cold (v# 13)))
    (g.cold cold (v# 3))

/-- **The program is the model.** -/
theorem erfcRowIR_eval (T : List (BitVec 64)) (g : Fn1D) (cold : String) (x : Binary64) :
    (erfcRowIR T g cold).eval (.cons x .nil) = erfcRowF T g.run x := by
  unfold erfcRowF
  refine erfcHeadIR_eval rcLo rcP T ?_ rfl
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

end Mathri.Erfc
