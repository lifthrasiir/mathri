/-
The first stage of `erfc_cr` with FMA (docs/erfc.md), to nearest, as a Lean model and a MathriIR
program: the kernel of `Mathri.Erfc.F64.Row.Fn` and the rounding test of `erf_cr`. A rejected `x`
(about 0.9%) and every other one take the program of every mode, a cold call.
-/
module

public import Mathri.Erfc.F64.Row.Fn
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
  .let_ (.bits64 (v# 0)) <|
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .let_ (.isub (.word 0#64) (.shr (v# 1) 63)) <|
  -- [m, ax, ux, x]
  .ite (.expect (.ult (.isub (v# 1) (.word (BitVec.ofNat 64 rcLo)))
      (.iadd (.word (BitVec.ofNat 64 rcP)) (.and (v# 0) (.word (BitVec.ofNat 64 rcD))))) true)
    (.let_ (.ofBits64 (v# 1)) <|
     .let_ (.add64 (v# 0) (.f64 rwM)) <|
     .let_ (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ (.iadd (v# 0) (.and (.trunc (v# 3)) (.word 3#32))) <|
     -- [r', r, s, a, m, ax, ux, x]
     .let_ (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM))) <|
     .let_ (.mul64 (.ofBits64 (.xor (.and (v# 7) (.word 0x8000000000000000#64))
       (.word 0xbff0000000000000#64))) (v# 0)) <|
     .unpack (rowKerIR T) <|
     -- [l, s, zs, z, r', r, …], then [c, y, l, s, zs, z, r', r, s, a, m, ax, ux, x]
     .let_ (.add64 (v# 1) (v# 0)) <|
     .let_ (rwIR T (v# 5) 12) <|
     .ite rowAccIR (v# 1) (g.cold cold (v# 13)))
    (g.cold cold (v# 3))

/-- **The program is the model.** -/
theorem erfcRowIR_eval (T : List (BitVec 64)) (g : Fn1D) (cold : String) (x : Binary64) :
    (erfcRowIR T g cold).eval (.cons x .nil) = erfcRowF T g.run x := by
  unfold Exp.eval erfcRowIR erfcRowF
  rw [let_eval, let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 rcLo).toNat <
    (BitVec.ofNat 64 rcP + (rcM x &&& BitVec.ofNat 64 rcD)).toNat) rfl ?_ rfl
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, unpack_eval]
  refine (congrArg (fun k => Exp.evalP rwPool _ (Env.pushT k _))
    (rowKerIR_eval T (rwZ (f64w (absW x).toNat)) (rcSg x * rwZ (f64w (absW x).toNat))
      (rwJ (f64w (absW x).toNat) <<< 4) (rcR x (rwJ (f64w (absW x).toNat) <<< 4)) _)).trans ?_
  change _ = if rowAcc (rowKer _ _ _) _ then ztY (rowKer _ _ _).1 (rowKer _ _ _).2 else _
  generalize rowKer (rowW T (rwJ (f64w (absW x).toNat) <<< 4) (rcR x (rwJ (f64w (absW x).toNat) <<< 4)))
    (rwZ (f64w (absW x).toNat)) (rcSg x * rwZ (f64w (absW x).toNat)) = k
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

end Mathri.Erfc
