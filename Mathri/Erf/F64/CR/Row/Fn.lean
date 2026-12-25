/-
The first stage of `erf_cr`, with FMA or without (docs/erf.md), to nearest, as a Lean model and a MathriIR
program. For `2^-30 ≤ a = |x| < 95.5/16`:

    j/16 the cell nearest to a,  z = a - j/16           `Mathri.Erf.row_red`
    s, l = the kernel on the row j                      `Mathri.Erf.rowKer`
    y = s + l,  accepted when fma(l - (y - s), C[j], y) = y

A rejected `x` (about 0.2%) takes the program of every mode by a cold call, every other one by `dirCall`, which the
SPMD versions run on all lanes.
-/
module

public import Mathri.Erf.F64.CR.Row.Dir
public import Mathri.Erf.F64.Row.Head
public import Mathri.Atan.F64.CR.ZTest
public import Mathri.Erf.EstrinF
public import Mathri.Erf.F64.Row.Test

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-! ## The model -/

/-- Whether the rounding test accepts `s + l`. -/
def rowAcc (f : Bool) (k : Binary64 × Binary64) (c : ℕ) : Prop :=
  bits64 (rowT f k.1 k.2 (f64w c)) = bits64 (ztY k.1 k.2)

instance (f : Bool) (k : Binary64 × Binary64) (c : ℕ) : Decidable (rowAcc f k c) := by
  unfold rowAcc; infer_instance

/-- `erf`, `g` the program of every mode. -/
def erfRowF (f : Bool) (T : List (BitVec 64)) (g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x - BitVec.ofNat 64 erLo).toNat < erN then
    if rowAcc f (erfRowK f T (f64w (absW x).toNat)) (rwAt T (rwJ (f64w (absW x).toNat) <<< 4) 12) then
      a64Sgn (ztY (erfRowK f T (f64w (absW x).toNat)).1 (erfRowK f T (f64w (absW x).toNat)).2) x
    else g x
  else g x

/-! ## The program -/

section
variable {Γ : List Ty}

/-- The rounding test, on `[c, y, l, s, …]`. -/
def rowAccIR (f : Bool) : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .bool :=
  .expect (.eq (.bits64 (fmaIR f (.sub64 (v# 2) (.sub64 (v# 1) (v# 3))) (v# 0) (v# 1)))
    (.bits64 (v# 1))) true

end

theorem rowAccIR_eval {Γ : List Ty} (f : Bool) (c y l s : Binary64) (ρ : Env Γ) :
    (rowAccIR f).evalP rwPool (.cons c (.cons y (.cons l (.cons s ρ)))) =
      decide (bits64 (fmaF f (l - (y - s)) c y) = bits64 y) := by
  cases f <;> rfl

/-- `erf` to nearest. -/
def erfRowIR (f : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold dir : String) : Exp [.f64] .f64 :=
  erfHeadIR f T
    -- [l, s, …], then [c, y, l, s, z, z, r, r, S, a, ax, ux, x]
    (.note (.rem
        "\nRounding test: y = s + l is right if y plus the rest times the row's constant c is \
            still y\n(all but about 0.2%). Else the program of every rounding mode.") <|
     .let_ "y" (.add64 (v# 1) (v# 0)) <|
     .let_ "c" (rwIR T (v# 5) 12) <|
     .ite (rowAccIR f) (rowSgnIR (.succ .zero) (v# 11)) (g.cold cold (v# 12)))
    (dirCall g dir (v# 2))

/-- **The program is the model.** -/
theorem erfRowIR_eval (f : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold dir : String) (x : Binary64) :
    (erfRowIR f T g cold dir).eval (.cons x .nil) = erfRowF f T g.run x := by
  unfold erfRowF
  refine erfHeadIR_eval f T ?_ rfl
  rw [note_eval, let_eval, let_eval]
  exact ite_eval (rowAccIR_eval f _ _ _ _ _) (rowSgnIR_eval _ rfl) rfl

end Mathri.Erf
