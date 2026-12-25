/-
What `Mathri.Emit.Lower` needs of renamings (`Exp.rename`) beyond `Mathri.IR.Rename`: a renamed
program means the same in every rounding mode, and fails on the same inputs.
-/
module

public import Mathri.IR.Mode
public import Mathri.IR.Rename

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

private theorem Ren.Agree.ext {Γ Δ : List Ty} {s : Ty} {r : Ren Γ Δ} {ρ : Env Γ} {σ : Env Δ}
    (h : Ren.Agree r ρ σ) (x : s.denote) :
    Ren.Agree (Ren.ext (s := s) r) (.cons x ρ) (.cons x σ) := by
  intro t v
  cases v with
  | zero => rfl
  | succ v => exact h v

private theorem Ren.Agree.extL {Γ Δ : List Ty} {r : Ren Γ Δ} {ρ : Env Γ} {σ : Env Δ} (h : Ren.Agree r ρ σ) :
    ∀ (ts : List Ty) (xs : Ty.denoteL ts),
      Ren.Agree (Ren.extL r ts) (Env.pushT xs ρ) (Env.pushT xs σ)
  | [], _ => h
  | _ :: ts, (x, xs) => Ren.Agree.extL (Ren.Agree.ext h x) ts xs

/-- A renamed program means the same, in every mode. -/
theorem Exp.rename_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ {Δ : List Ty} (r : Ren Γ Δ) (ρ : Env Γ) (σ : Env Δ), Ren.Agree r ρ σ →
      (e.rename r).evalM m pool σ = e.evalM m pool ρ := by
  induction e with
  | var i => intro _ r ρ σ h; exact h i
  | let_ _ e body ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [ihe r ρ σ h]
    exact ihb _ _ _ (Ren.Agree.ext h _)
  | unpack e body _ ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [ihe r ρ σ h]
    exact ihb _ _ _ (Ren.Agree.extL h _ _)
  | call name hint body args _ _ iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [iha r ρ σ h]
  | ite c a b ihc iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [ihc r ρ σ h, iha r ρ σ h, ihb r ρ σ h]
  | fma a b c iha ihb ihc =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [iha r ρ σ h, ihb r ρ σ h, ihc r ρ σ h]
  | fma64 a b c iha ihb ihc =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [iha r ρ σ h, ihb r ρ σ h, ihc r ρ σ h]
  | f32 | word | f64 | tnil | fail | bconst | isRn => intro _ r ρ σ h; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb
  | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb | lt a b iha ihb
  | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb | mul64 a b iha ihb
  | div64 a b iha ihb | tcons a b iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [iha r ρ σ h, ihb r ρ σ h]
  | neg a iha | abs a iha | bits a iha | ofBits a iha | shl a _ iha | shr a _ iha | zext a iha
  | trunc a iha | table _ _ a iha | cvt a iha | ext a iha | rnd a iha | bits64 a iha
  | ofBits64 a iha | cvt64 a iha | neg64 a iha | sqrt a iha | sqrt64 a iha | opq64 a iha
  | expect a _ iha | prim _ a iha | note _ a iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [iha r ρ σ h]
  | flag k a e _ ihe =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalM]
    rw [ihe r ρ σ h]

theorem Exp.lift_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {s t : Ty} (e : Exp Γ t)
    (x : s.denote) (ρ : Env Γ) : (e.lift (s := s)).evalM m pool (.cons x ρ) = e.evalM m pool ρ :=
  e.rename_evalM m pool Var.succ ρ _ fun _ => rfl

theorem Exp.rename_hasFail {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ {Δ : List Ty} (r : Ren Γ Δ), (e.rename r).hasFail = e.hasFail := by
  induction e with
  | _ => intro _ r; simp_all [Exp.rename, Exp.hasFail]

theorem Exp.lift_hasFail {Γ : List Ty} {s t : Ty} (e : Exp Γ t) :
    (e.lift (s := s)).hasFail = e.hasFail := e.rename_hasFail _

/-- A renamed program fails where the program does. -/
theorem Exp.rename_failsP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ {Δ : List Ty} (r : Ren Γ Δ) (ρ : Env Γ) (σ : Env Δ), Ren.Agree r ρ σ →
      (e.rename r).failsP pool σ = e.failsP pool ρ := by
  induction e with
  | f32 | word | f64 | tnil | fail | bconst | isRn | var => intro _ r ρ σ h; rfl
  | let_ _ e body ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [ihe r ρ σ h, e.rename_evalP pool r ρ σ h, ihb _ _ _ (Ren.Agree.ext h _)]
  | unpack e body _ ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [ihe r ρ σ h, e.rename_evalP pool r ρ σ h, ihb _ _ _ (Ren.Agree.extL h _ _)]
  | call name hint body args _ _ iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [iha r ρ σ h, args.rename_evalP pool r ρ σ h]
  | ite c a b ihc iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [ihc r ρ σ h, c.rename_evalP pool r ρ σ h, iha r ρ σ h, ihb r ρ σ h]
  | fma a b c iha ihb ihc | fma64 a b c iha ihb ihc =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [iha r ρ σ h, ihb r ρ σ h, ihc r ρ σ h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb
  | lt a b iha ihb | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb
  | mul64 a b iha ihb | div64 a b iha ihb | tcons a b iha ihb | flag _ a b iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [iha r ρ σ h, ihb r ρ σ h]
  | neg a iha | abs a iha | bits a iha | ofBits a iha | zext a iha | trunc a iha | cvt a iha
  | ext a iha | rnd a iha | bits64 a iha | ofBits64 a iha | cvt64 a iha | neg64 a iha
  | sqrt a iha | sqrt64 a iha | opq64 a iha | shl a _ iha | shr a _ iha | expect a _ iha
  | table _ _ a iha | prim _ a iha | note _ a iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.failsP]
    rw [iha r ρ σ h]

end Mathri.IR
