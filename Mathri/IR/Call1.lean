/-
A program of one binary64 argument called inside another (`call1`), the sign step (`sgn64`) and
`|x|` (`abs64`) as MathriIR terms, and the binary32 function that runs a binary64 program on its
argument and rounds the result once (`via64`).
-/
module

public import Mathri.IR
public import Mathri.F64.Cvt
public import Mathri.F64.Word

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats Mathri.F64

/-- `f` on `e`, as a call of the function `mathri_<k>`. -/
def call1 {Γ : List Ty} (k : String) (f : Fn1D) (e : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) k .dontCare f.body (.tcons e .tnil)

theorem call1_eval {Γ : List Ty} (k : String) (f : Fn1D) (e : Exp Γ .f64) (ρ : Env Γ) :
    (call1 k f e).eval ρ = f.run (e.eval ρ) := rfl

/-- `f` on `(a, b)`, as a call of the function `mathri_<k>`. -/
def call2 {Γ : List Ty} (k : String) (f : Fn2D) (a b : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) k .dontCare f.body (.tcons a (.tcons b .tnil))

theorem call2_eval {Γ : List Ty} (k : String) (f : Fn2D) (a b : Exp Γ .f64) (ρ : Env Γ) :
    (call2 k f a b).eval ρ = f.run (a.eval ρ) (b.eval ρ) := rfl

/-- `r` with the sign bit of `x` flipped in (`Mathri.F64.a64Sgn`). -/
def sgn64 {Γ : List Ty} (r x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and (.bits64 x) (.word 0x8000000000000000#64)))

theorem sgn64_eval {Γ : List Ty} (r x : Exp Γ .f64) (ρ : Env Γ) :
    (sgn64 r x).eval ρ = a64Sgn (r.eval ρ) (x.eval ρ) := rfl

/-- `|x|`. -/
def abs64 {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.and (.bits64 x) (.word 0x7fffffffffffffff#64))

theorem abs64_eval {Γ : List Ty} (x : Exp Γ .f64) (ρ : Env Γ) :
    (abs64 x).eval ρ = d64 (absW (x.eval ρ)).toNat := rfl

/-- A NaN, raising the invalid flag on an `x` that is not one. -/
def nan64 {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .flag .invalid x (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The binary32 function that rounds the binary64 program `f` (called as `mathri_<k>`) on its
argument. -/
def via64 (k : String) (f : Fn1D) (name : String) : Fn1 := ⟨name, .rnd (call1 k f (.ext (v# 0)))⟩

theorem via64_run (k : String) (f : Fn1D) (name : String) (x : Binary32) :
    (via64 k f name).run x = rndF (f.run (extF x)) := by
  unfold Fn1.run via64 call1 Exp.eval
  rfl

end Mathri.IR
