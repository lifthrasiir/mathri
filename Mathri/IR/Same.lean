/-
Program transformations that keep the meaning: `Exp.Same a b` says that `a` and `b` compute the same in
every rounding mode (`evalM`, `evalP`) and fail on the same inputs (`failsP`). `Exp.bottomUp f`
rewrites every node of a program, the innermost first, by `f`; it keeps the meaning when `f` does
(`bottomUp_same`), so that a rewriting rule is proved on its own node only (`Mathri.Emit.Lower`).
-/
module

public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- `a` and `b` compute the same, in every mode, and fail alike. -/
def Exp.Same {Γ : List Ty} {t : Ty} (a b : Exp Γ t) : Prop :=
  (∀ m pool ρ, a.evalM m pool ρ = b.evalM m pool ρ) ∧ ∀ pool ρ, a.failsP pool ρ = b.failsP pool ρ

namespace Exp.Same

variable {Γ : List Ty} {t : Ty}

theorem refl (a : Exp Γ t) : a.Same a := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem symm {a b : Exp Γ t} (h : a.Same b) : b.Same a :=
  ⟨fun m p ρ => (h.1 m p ρ).symm, fun p ρ => (h.2 p ρ).symm⟩

theorem trans {a b c : Exp Γ t} (h : a.Same b) (h' : b.Same c) : a.Same c :=
  ⟨fun m p ρ => (h.1 m p ρ).trans (h'.1 m p ρ), fun p ρ => (h.2 p ρ).trans (h'.2 p ρ)⟩

theorem evalP {a b : Exp Γ t} (h : a.Same b) (pool : Nat → Binary32) (ρ : Env Γ) :
    a.evalP pool ρ = b.evalP pool ρ := by
  rw [← Exp.evalM_nearest, ← Exp.evalM_nearest, h.1]

end Exp.Same

/-- A rule: a rewriting of one node, told whether the function is a slow path (`Inline.cold`). -/
abbrev Rule := Bool → {Γ : List Ty} → {t : Ty} → Exp Γ t → Exp Γ t

/-- `f` on every node, the innermost first, in the bodies of the called functions too. -/
def Exp.bottomUp (f : Rule) (cold : Bool) : {Γ : List Ty} → {t : Ty} → Exp Γ t → Exp Γ t
  | _, _, .f32 w => f cold (.f32 w)
  | _, _, .word w => f cold (.word w)
  | _, _, .f64 w => f cold (.f64 w)
  | _, _, .bconst b => f cold (.bconst b)
  | _, _, .isRn => f cold (.isRn)
  | _, _, .tnil => f cold (.tnil)
  | _, _, .var i => f cold (.var i)
  | _, _, .neg a => f cold (.neg (a.bottomUp f cold))
  | _, _, .abs a => f cold (.abs (a.bottomUp f cold))
  | _, _, .bits a => f cold (.bits (a.bottomUp f cold))
  | _, _, .ofBits a => f cold (.ofBits (a.bottomUp f cold))
  | _, _, .zext a => f cold (.zext (a.bottomUp f cold))
  | _, _, .trunc a => f cold (.trunc (a.bottomUp f cold))
  | _, _, .cvt a => f cold (.cvt (a.bottomUp f cold))
  | _, _, .ext a => f cold (.ext (a.bottomUp f cold))
  | _, _, .rnd a => f cold (.rnd (a.bottomUp f cold))
  | _, _, .bits64 a => f cold (.bits64 (a.bottomUp f cold))
  | _, _, .ofBits64 a => f cold (.ofBits64 (a.bottomUp f cold))
  | _, _, .cvt64 a => f cold (.cvt64 (a.bottomUp f cold))
  | _, _, .neg64 a => f cold (.neg64 (a.bottomUp f cold))
  | _, _, .sqrt a => f cold (.sqrt (a.bottomUp f cold))
  | _, _, .sqrt64 a => f cold (.sqrt64 (a.bottomUp f cold))
  | _, _, .opq64 a => f cold (.opq64 (a.bottomUp f cold))
  | _, _, .fail a => f cold (.fail (a.bottomUp f cold))
  | _, _, .add a b => f cold (.add (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .sub a b => f cold (.sub (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .mul a b => f cold (.mul (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .div a b => f cold (.div (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .xor a b => f cold (.xor (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .and a b => f cold (.and (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .or a b => f cold (.or (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .iadd a b => f cold (.iadd (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .isub a b => f cold (.isub (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .imul a b => f cold (.imul (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .umulhi a b => f cold (.umulhi (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .shlv a b => f cold (.shlv (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .shrv a b => f cold (.shrv (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .ult a b => f cold (.ult (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .eq a b => f cold (.eq (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .lt a b => f cold (.lt (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .lt64 a b => f cold (.lt64 (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .add64 a b => f cold (.add64 (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .sub64 a b => f cold (.sub64 (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .mul64 a b => f cold (.mul64 (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .div64 a b => f cold (.div64 (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .tcons a b => f cold (.tcons (a.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .shl a s => f cold (.shl (a.bottomUp f cold) s)
  | _, _, .shr a s => f cold (.shr (a.bottomUp f cold) s)
  | _, _, .expect a s => f cold (.expect (a.bottomUp f cold) s)
  | _, _, .fma a b c => f cold (.fma (a.bottomUp f cold) (b.bottomUp f cold) (c.bottomUp f cold))
  | _, _, .fma64 a b c => f cold (.fma64 (a.bottomUp f cold) (b.bottomUp f cold) (c.bottomUp f cold))
  | _, _, .ite a b c => f cold (.ite (a.bottomUp f cold) (b.bottomUp f cold) (c.bottomUp f cold))
  | _, _, .table nm ws i => f cold (.table nm ws (i.bottomUp f cold))
  | _, _, .let_ nm e b => f cold (.let_ nm (e.bottomUp f cold) (b.bottomUp f cold))
  | _, _, .unpack e b nms => f cold (.unpack (e.bottomUp f cold) (b.bottomUp f cold) nms)
  | _, _, .call nm h b as ps => f cold (.call nm h (b.bottomUp f (decide (h = .cold))) (as.bottomUp f cold) ps)
  | _, _, .prim p a => f cold (.prim p (a.bottomUp f cold))
  | _, _, .note n a => f cold (.note n (a.bottomUp f cold))
  | _, _, .flag k a e => f cold (.flag k (a.bottomUp f cold) (e.bottomUp f cold))

/-- **Rewriting every node keeps the meaning** if the rule does. -/
theorem Exp.bottomUp_same {f : Rule}
    (hf : ∀ (cold : Bool) {Γ : List Ty} {t : Ty} (e : Exp Γ t), (f cold e).Same e)
    {Γ : List Ty} {t : Ty} (e : Exp Γ t) : ∀ cold : Bool, (e.bottomUp f cold).Same e := by
  induction e with
  | call nm h b as ps ihb iha =>
    intro cold
    refine (hf _ _).trans ?_
    have hb := ihb (decide (h = .cold)); have ha := iha cold
    exact ⟨fun m p ρ => by simp only [Exp.evalM, hb.1, ha.1],
      fun p ρ => by simp only [Exp.failsP, hb.2, ha.2, ha.evalP]⟩
  | f32 | word | f64 | bconst | isRn | tnil | var => intro cold; exact hf _ _
  | neg a iha | abs a iha | bits a iha | ofBits a iha | zext a iha | trunc a iha | cvt a iha
  | ext a iha | rnd a iha | bits64 a iha | ofBits64 a iha | cvt64 a iha | neg64 a iha | sqrt a iha
  | sqrt64 a iha | opq64 a iha | fail a iha | shl a _ iha | shr a _ iha | expect a _ iha
  | table _ _ a iha | prim _ a iha | note _ a iha =>
    intro cold
    refine (hf _ _).trans ?_
    have ha := iha cold
    exact ⟨fun m p ρ => by simp only [Exp.evalM, ha.1], fun p ρ => by simp only [Exp.failsP, ha.2]⟩
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb
  | lt a b iha ihb | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb | mul64 a b iha ihb
  | div64 a b iha ihb | tcons a b iha ihb | let_ _ a b iha ihb | unpack a b _ iha ihb
  | flag _ a b iha ihb =>
    intro cold
    refine (hf _ _).trans ?_
    have ha := iha cold; have hb := ihb cold
    exact ⟨fun m p ρ => by simp only [Exp.evalM, ha.1, hb.1],
      fun p ρ => by simp only [Exp.failsP, ha.2, hb.2, ha.evalP]⟩
  | fma a b c iha ihb ihc | fma64 a b c iha ihb ihc | ite a b c iha ihb ihc =>
    intro cold
    refine (hf _ _).trans ?_
    have ha := iha cold; have hb := ihb cold; have hc := ihc cold
    exact ⟨fun m p ρ => by simp only [Exp.evalM, ha.1, hb.1, hc.1],
      fun p ρ => by simp only [Exp.failsP, ha.2, hb.2, hc.2, ha.evalP]⟩

end Mathri.IR
