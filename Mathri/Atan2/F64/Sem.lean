/-
What a run of a program gives, by the shape of the program (`Sem`): its value (`Sem.eval`), or its value
and whether it fails (`Sem.both`). Both go through a `let`, an `unpack` or a condition that cannot fail in
the same way, so one proof about a frame around a kernel serves the functions that can fail and those that
cannot.
-/
module

public import Mathri.Atan.F64.CR.XFn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (a64XPool)

/-- A reading of the runs of programs. -/
structure Sem (β : Ty → Type) where
  run : ∀ {Γ : List Ty} {t : Ty}, Exp Γ t → Env Γ → β t
  let_ : ∀ {nm : String} {Γ : List Ty} {s t : Ty} (e : Exp Γ s) (b : Exp (s :: Γ) t) (ρ : Env Γ),
      e.hasFail = false →
    run (.let_ nm e b) ρ = run b (.cons (e.evalP a64XPool ρ) ρ)
  unpack : ∀ {nms : List String} {Γ ts : List Ty} {t : Ty} (e : Exp Γ (.tup ts))
      (b : Exp (ts.reverseAux Γ) t) (ρ : Env Γ),
    e.hasFail = false → run (.unpack e b nms) ρ = run b (Env.pushT (e.evalP a64XPool ρ) ρ)
  iteT : ∀ {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ), c.hasFail = false →
    c.evalP a64XPool ρ = true → run (.ite c a b) ρ = run a ρ
  iteF : ∀ {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ), c.hasFail = false →
    c.evalP a64XPool ρ = false → run (.ite c a b) ρ = run b ρ

/-- The value. -/
def Sem.eval : Sem Ty.denote where
  run e ρ := e.evalP a64XPool ρ
  let_ _ _ _ _ := rfl
  unpack _ _ _ _ := rfl
  iteT c a b ρ _ h := by
    show (if c.evalP a64XPool ρ = true then _ else _) = _
    rw [ite_eq_left h]
  iteF c a b ρ _ h := by
    show (if c.evalP a64XPool ρ = true then _ else _) = _
    rw [ite_eq_right (by rw [h]; decide)]

/-- The value, and whether the run fails. -/
def Sem.both : Sem fun t => t.denote × Bool where
  run e ρ := (e.evalP a64XPool ρ, e.failsP a64XPool ρ)
  let_ e b ρ h := Prod.ext rfl (by
    show (e.failsP a64XPool ρ || _) = _
    rw [Exp.failsP_of_hasFail _ e h ρ, Bool.false_or])
  unpack e b ρ h := Prod.ext rfl (by
    show (e.failsP a64XPool ρ || _) = _
    rw [Exp.failsP_of_hasFail _ e h ρ, Bool.false_or])
  iteT c a b ρ h h' := Prod.ext (Sem.eval.iteT c a b ρ h h') (by
    show (c.failsP a64XPool ρ || (if c.evalP a64XPool ρ = true then _ else _)) = _
    rw [Exp.failsP_of_hasFail _ c h ρ, Bool.false_or, ite_eq_left h'])
  iteF c a b ρ h h' := Prod.ext (Sem.eval.iteF c a b ρ h h') (by
    show (c.failsP a64XPool ρ || (if c.evalP a64XPool ρ = true then _ else _)) = _
    rw [Exp.failsP_of_hasFail _ c h ρ, Bool.false_or, ite_eq_right (by rw [h']; decide)])

end Mathri.Atan2
