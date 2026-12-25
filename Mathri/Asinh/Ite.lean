/-
What a choice and a `let` of the MathriIR compute, from the values of their conditions and definitions.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR FloatLib.Floats

/-- An `ite`, from the value of its condition. -/
theorem ite_evalP {Γ : List Ty} {t : Ty} {c : Exp Γ .bool} {A B : Exp Γ t} {pool : Nat → Binary32} {ρ : Env Γ}
    {D : Bool} (hd : c.evalP pool ρ = D) :
    (Exp.ite c A B).evalP pool ρ = if D = true then A.evalP pool ρ else B.evalP pool ρ := by
  subst hd; simp only [Exp.evalP]

@[inherit_doc ite_evalP]
theorem expect_evalP {Γ : List Ty} {t : Ty} {c : Exp Γ .bool} {b : Bool} {A B : Exp Γ t}
    {pool : Nat → Binary32} {ρ : Env Γ} {D : Bool} (hd : c.evalP pool ρ = D) :
    (Exp.ite (.expect c b) A B).evalP pool ρ = if D = true then A.evalP pool ρ else B.evalP pool ρ := by
  subst hd; simp only [Exp.evalP]; rfl

/-- A `let`, from the value it names. -/
theorem let_evalP {Γ : List Ty} {s t : Ty} {e : Exp Γ s} {b : Exp (s :: Γ) t} {pool : Nat → Binary32} {ρ : Env Γ}
    {v : s.denote} (h : e.evalP pool ρ = v) : (Exp.let_ "" e b).evalP pool ρ = b.evalP pool (.cons v ρ) := by
  subst h; simp only [Exp.evalP]

end Mathri.Asinh
