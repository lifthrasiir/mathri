/-
Renaming the variables of a program: `Exp.rename` maps every variable through a renaming of its
context, under binders extended by the variables they bind. `Exp.lift` makes room for one more
binding at variable 0, as `let_` needs when a program built for a context is placed under it.
`rename_evalP` says a renamed program means the same on an environment that agrees through the
renaming.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- A renaming of the variables of `Γ` into `Δ`, preserving types. -/
abbrev Ren (Γ Δ : List Ty) := ∀ {t : Ty}, Var Γ t → Var Δ t

/-- The renaming under one more binding, which it keeps at variable 0. -/
def Ren.ext {Γ Δ : List Ty} {s : Ty} (r : Ren Γ Δ) : Ren (s :: Γ) (s :: Δ) := fun v =>
  match v with
  | .zero => .zero
  | .succ v => .succ (r v)

/-- The renaming under the bindings of an `unpack` of a tuple of type `ts`. -/
def Ren.extL {Γ Δ : List Ty} (r : Ren Γ Δ) : (ts : List Ty) → Ren (ts.reverseAux Γ) (ts.reverseAux Δ)
  | [] => r
  | s :: ts => Ren.extL (Ren.ext (s := s) r) ts

/-- The variables of an expression renamed by `r`. -/
def Exp.rename : {Γ Δ : List Ty} → {t : Ty} → Ren Γ Δ → Exp Γ t → Exp Δ t
  | _, _, _, r, .var i => .var (r i)
  | _, _, _, _, .f32 w => .f32 w
  | _, _, _, _, .word w => .word w
  | _, _, _, r, .add a b => .add (a.rename r) (b.rename r)
  | _, _, _, r, .sub a b => .sub (a.rename r) (b.rename r)
  | _, _, _, r, .mul a b => .mul (a.rename r) (b.rename r)
  | _, _, _, r, .div a b => .div (a.rename r) (b.rename r)
  | _, _, _, r, .fma a b c => .fma (a.rename r) (b.rename r) (c.rename r)
  | _, _, _, r, .neg a => .neg (a.rename r)
  | _, _, _, r, .abs a => .abs (a.rename r)
  | _, _, _, r, .bits a => .bits (a.rename r)
  | _, _, _, r, .ofBits a => .ofBits (a.rename r)
  | _, _, _, r, .xor a b => .xor (a.rename r) (b.rename r)
  | _, _, _, r, .and a b => .and (a.rename r) (b.rename r)
  | _, _, _, r, .or a b => .or (a.rename r) (b.rename r)
  | _, _, _, r, .iadd a b => .iadd (a.rename r) (b.rename r)
  | _, _, _, r, .isub a b => .isub (a.rename r) (b.rename r)
  | _, _, _, r, .imul a b => .imul (a.rename r) (b.rename r)
  | _, _, _, r, .umulhi a b => .umulhi (a.rename r) (b.rename r)
  | _, _, _, r, .shl a s => .shl (a.rename r) s
  | _, _, _, r, .shr a s => .shr (a.rename r) s
  | _, _, _, r, .shlv a b => .shlv (a.rename r) (b.rename r)
  | _, _, _, r, .shrv a b => .shrv (a.rename r) (b.rename r)
  | _, _, _, r, .ult a b => .ult (a.rename r) (b.rename r)
  | _, _, _, r, .eq a b => .eq (a.rename r) (b.rename r)
  | _, _, _, _, .bconst b => .bconst b
  | _, _, _, _, .isRn => .isRn
  | _, _, _, r, .expect c v => .expect (c.rename r) v
  | _, _, _, r, .zext a => .zext (a.rename r)
  | _, _, _, r, .trunc a => .trunc (a.rename r)
  | _, _, _, r, .table nm ws i => .table nm ws (i.rename r)
  | _, _, _, r, .cvt a => .cvt (a.rename r)
  | _, _, _, r, .lt a b => .lt (a.rename r) (b.rename r)
  | _, _, _, r, .lt64 a b => .lt64 (a.rename r) (b.rename r)
  | _, _, _, r, .ite c a b => .ite (c.rename r) (a.rename r) (b.rename r)
  | _, _, _, r, .let_ nm e body => .let_ nm (e.rename r) (body.rename r.ext)
  | _, _, _, _, .f64 w => .f64 w
  | _, _, _, r, .add64 a b => .add64 (a.rename r) (b.rename r)
  | _, _, _, r, .sub64 a b => .sub64 (a.rename r) (b.rename r)
  | _, _, _, r, .mul64 a b => .mul64 (a.rename r) (b.rename r)
  | _, _, _, r, .div64 a b => .div64 (a.rename r) (b.rename r)
  | _, _, _, r, .ext a => .ext (a.rename r)
  | _, _, _, r, .rnd a => .rnd (a.rename r)
  | _, _, _, r, .bits64 a => .bits64 (a.rename r)
  | _, _, _, r, .ofBits64 a => .ofBits64 (a.rename r)
  | _, _, _, r, .cvt64 a => .cvt64 (a.rename r)
  | _, _, _, r, .fma64 a b c => .fma64 (a.rename r) (b.rename r) (c.rename r)
  | _, _, _, r, .neg64 a => .neg64 (a.rename r)
  | _, _, _, r, .sqrt a => .sqrt (a.rename r)
  | _, _, _, r, .sqrt64 a => .sqrt64 (a.rename r)
  | _, _, _, r, .opq64 a => .opq64 (a.rename r)
  | _, _, _, _, .tnil => .tnil
  | _, _, _, r, .tcons a b => .tcons (a.rename r) (b.rename r)
  | _, _, _, r, @Exp.unpack _ ts _ e body nms => .unpack (e.rename r) (body.rename (r.extL ts)) nms
  | _, _, _, r, .call name hint body args nms => .call name hint body (args.rename r) nms
  | _, _, _, r, .prim p args => .prim p (args.rename r)
  | _, _, _, r, .note n e => .note n (e.rename r)
  | _, _, _, r, .fail args => .fail (args.rename r)
  | _, _, _, r, .flag k a e => .flag k (a.rename r) (e.rename r)

/-- Room for one more binding at variable 0. -/
def Exp.lift {Γ : List Ty} {s t : Ty} (e : Exp Γ t) : Exp (s :: Γ) t := e.rename Var.succ

/-- An environment through a renaming: `σ` holds at `r v` what `ρ` holds at `v`. -/
def Ren.Agree {Γ Δ : List Ty} (r : Ren Γ Δ) (ρ : Env Γ) (σ : Env Δ) : Prop :=
  ∀ {t : Ty} (v : Var Γ t), σ.get (r v) = ρ.get v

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

/-- **A renamed program means the same** on an environment that agrees through the renaming. -/
theorem Exp.rename_evalP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    ∀ {Δ : List Ty} (r : Ren Γ Δ) (ρ : Env Γ) (σ : Env Δ), Ren.Agree r ρ σ →
      (e.rename r).evalP pool σ = e.evalP pool ρ := by
  induction e with
  | var i => intro _ r ρ σ h; exact h i
  | let_ _ e body ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [ihe r ρ σ h]
    exact ihb _ _ _ (Ren.Agree.ext h _)
  | unpack e body _ ihe ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [ihe r ρ σ h]
    exact ihb _ _ _ (Ren.Agree.extL h _ _)
  | call name hint body args _ _ iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [iha r ρ σ h]
  | ite c a b ihc iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [ihc r ρ σ h, iha r ρ σ h, ihb r ρ σ h]
  | fma a b c iha ihb ihc =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [iha r ρ σ h, ihb r ρ σ h, ihc r ρ σ h]
  | fma64 a b c iha ihb ihc =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [iha r ρ σ h, ihb r ρ σ h, ihc r ρ σ h]
  | f32 | word | f64 | tnil | fail | bconst | isRn => intro _ r ρ σ h; rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb
  | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb | lt a b iha ihb
  | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb | mul64 a b iha ihb
  | div64 a b iha ihb | tcons a b iha ihb =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [iha r ρ σ h, ihb r ρ σ h]
  | neg a iha | abs a iha | bits a iha | ofBits a iha | shl a _ iha | shr a _ iha | zext a iha
  | trunc a iha | table _ _ a iha | cvt a iha | ext a iha | rnd a iha | bits64 a iha
  | ofBits64 a iha | cvt64 a iha | neg64 a iha | sqrt a iha | sqrt64 a iha | opq64 a iha
  | expect a _ iha | prim _ a iha | note _ a iha =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [iha r ρ σ h]
  | flag k a e _ ihe =>
    intro _ r ρ σ h
    dsimp only [Exp.rename, Exp.evalP]
    rw [ihe r ρ σ h]

theorem Exp.lift_evalP (pool : Nat → Binary32) {Γ : List Ty} {s t : Ty} (e : Exp Γ t)
    (x : s.denote) (ρ : Env Γ) : (e.lift (s := s)).evalP pool (.cons x ρ) = e.evalP pool ρ :=
  e.rename_evalP pool Var.succ ρ _ fun _ => rfl

end Mathri.IR
