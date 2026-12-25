/-
The first stage of `erfc_cr`, with FMA or without (docs/erfc.md), to nearest, as a Lean model and a MathriIR
program: the kernel of `Mathri.Erfc.F64.Row.Fn` and the rounding test of `erf_cr`. A rejected `x`
takes the program of every mode by a cold call, every other one by `dirCall`, which the SPMD versions run on all lanes.
-/
module

public import Mathri.Erfc.F64.Row.Head
public import Mathri.Erf.F64.CR.Row.Fn

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Erf FloatLib.Floats

/-! ## The model -/

/-- `erfc`, `g` the program of every mode. -/
def erfcRowF (f : Bool) (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 rcLo).toNat < (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat then
    if rowAcc f (erfcRowK f T x (f64w (absW x).toNat))
        (rwAt T (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) 12) then
      ztY (erfcRowK f T x (f64w (absW x).toNat)).1 (erfcRowK f T x (f64w (absW x).toNat)).2
    else g x
  else g x

/-! ## The program -/

/-- `erfc` to nearest. -/
def erfcRowIR (f : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold dir : String) : Exp [.f64] .f64 :=
  erfcHeadIR f rcLo rcP T
    -- [l, s, …], then [c, y, l, s, zs, z, r', r, S, a, m, ax, ux, x]
    (.note (.rem
        "\nRounding test: y = s + l is right if y plus the rest times the row's constant c is \
            still y\n(all but about 1%). Else the program of every rounding mode.") <|
     .let_ "y" (.add64 (v# 1) (v# 0)) <|
     .let_ "c" (rwIR T (v# 5) 12) <|
     .ite (rowAccIR f) (v# 1) (g.cold cold (v# 13)))
    (dirCall g dir (v# 3))

/-- **The program is the model.** -/
theorem erfcRowIR_eval (f : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold dir : String) (x : Binary64) :
    (erfcRowIR f T g cold dir).eval (.cons x .nil) = erfcRowF f T g.run x := by
  unfold erfcRowF
  refine erfcHeadIR_eval f rcLo rcP T ?_ rfl
  rw [note_eval, let_eval, let_eval]
  exact ite_eval (rowAccIR_eval f _ _ _ _ _) rfl rfl

end Mathri.Erfc
