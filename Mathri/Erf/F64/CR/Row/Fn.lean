/-
The first stage of `erf_cr` with FMA (docs/erf.md), to nearest, as a Lean model and a MathriIR
program. For `2^-30 ≤ a = |x| < 95.5/16`:

    j/16 the cell nearest to a,  z = a - j/16           `Mathri.Erf.row_red`
    s, l = the kernel on the row j                      `Mathri.Erf.rowKer`
    y = s + l,  accepted when fma(l - (y - s), C[j], y) = y

A rejected `x` (about 0.3%) and every other one take the program of every mode, a cold call.
-/
module

public import Mathri.Erf.F64.Row.Fn
public import Mathri.Atan.F64.CR.ZTest

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The model -/

/-- Whether the rounding test accepts `s + l`. -/
def rowAcc (k : Binary64 × Binary64) (c : ℕ) : Prop :=
  bits64 (ztT k.1 k.2 (f64w c)) = bits64 (ztY k.1 k.2)

instance (k : Binary64 × Binary64) (c : ℕ) : Decidable (rowAcc k c) := by
  unfold rowAcc; infer_instance

/-- `erf`, `g` the program of every mode. -/
def erfRowF (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    if rowAcc (erfRowK T (f64w (absW x).toNat)) (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12) then
      a64Sgn (ztY (erfRowK T (f64w (absW x).toNat)).1 (erfRowK T (f64w (absW x).toNat)).2) x
    else g x
  else g x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The rounding test, on `[c, y, l, s, …]`. -/
def rowAccIR : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .bool :=
  .expect (.eq (.bits64 (.fma64 (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
    (.bits64 (v# 1))) true

end

/-- `erf` to nearest. -/
def erfRowIR (T : List (BitVec 64)) (g : Fn1D) (cold : String) : Exp [.f64] .f64 :=
  .let_ (.bits64 (v# 0)) <|
  .let_ (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  -- [ax, ux, x]
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 erLo))) (.word (BitVec.ofNat 64 erN))) true)
    (.let_ (.ofBits64 (v# 0)) <|
     .let_ (.add64 (v# 0) (.f64 rwM)) <|
     .let_ (.shl (.trunc (.bits64 (v# 0))) 4) <|
     .let_ (v# 0) <|
     -- [r', r, s, a, ax, ux, x]
     .let_ (.sub64 (v# 3) (.sub64 (v# 2) (.f64 rwM))) <|
     .let_ (v# 0) <|
     .unpack (rowKerIR T) <|
     -- [l, s, zs, z, r', r, …], then [c, y, l, s, zs, z, r', r, s, a, ax, ux, x]
     .let_ (.add64 (v# 1) (v# 0)) <|
     .let_ (rwIR T (v# 5) 12) <|
     .ite rowAccIR (a64SgnIR (v# 1) (v# 11)) (g.cold cold (v# 12)))
    (g.cold cold (v# 2))

/-- **The program is the model.** -/
theorem erfRowIR_eval (T : List (BitVec 64)) (g : Fn1D) (cold : String) (x : Binary64) :
    (erfRowIR T g cold).eval (.cons x .nil) = erfRowF T g.run x := by
  unfold Exp.eval erfRowIR erfRowF
  rw [let_eval, let_eval]
  refine ite_eval (P := (absW x - BitVec.ofNat 64 erLo).toNat < erN) rfl ?_ rfl
  rw [let_eval, let_eval, let_eval, let_eval, let_eval, let_eval, unpack_eval]
  refine (congrArg (fun k => Exp.evalP rwPool _ (Env.pushT k _))
    (rowKerIR_eval T (rwZ (f64w (absW x).toNat)) (rwZ (f64w (absW x).toNat))
      (rwJ (f64w (absW x).toNat) <<< 4) (rwJ (f64w (absW x).toNat) <<< 4) _)).trans ?_
  change _ = if rowAcc (rowKer _ _ _) _ then a64Sgn (ztY (rowKer _ _ _).1 (rowKer _ _ _).2) x else _
  generalize rowKer (rowW T (rwJ (f64w (absW x).toNat) <<< 4) (rwJ (f64w (absW x).toNat) <<< 4))
    (rwZ (f64w (absW x).toNat)) (rwZ (f64w (absW x).toNat)) = k
  rw [let_eval, let_eval]
  exact ite_eval rfl rfl rfl

end Mathri.Erf
