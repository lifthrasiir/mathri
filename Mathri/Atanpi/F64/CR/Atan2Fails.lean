/-
Where the binary64 `atan2pi` program fails (`atan2pFn_fails`): the shell (`Mathri.Atanpi.atan2pIR`)
and the general case (`a2pGenIR`) have no `fail` node of their own, so a run fails exactly where it
reaches a tiny branch or a tail that fails, as `atan2`'s (`Mathri.Atan2.atan2Fails` around
`Mathri.Atan2.a2GenK` of the failures of both).
-/
module

public import Mathri.Atanpi.F64.Atan2Shell
public import Mathri.Atan2.F64.CR.Fn

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan2 (a2GenK a2MagFails atan2Fails Tail64Ctx Tiny64Ctx)

section
variable (pool : Nat → Binary32)

private theorem a2pGenIR_fails {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Bool}
    (htn : ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'),
      tn.failsP pool (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) = tnF a b)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64} {tlF : Binary64 → Binary64 → Bool → Bool → Bool}
    (htl : ∀ {Γ' : List Ty} (A B : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
      tl.failsP pool (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) = tlF A B xp iv)
    {Γ : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ) :
    (a2pGenIR tn tl).failsP pool (.cons ux (.cons ax (.cons ay ρ))) =
      a2GenK (fun _ => false) tnF tlF ux ax ay := by
  simp only [a2pGenIR, Mathri.Atan2.a2NormIR, Exp.failsP, Exp.evalP, Env.get, htl, htn,
    Bool.false_or, Bool.or_false, ite_self]
  unfold a2GenK
  simp only [ite_self]
  rfl

private theorem a2pMagIR_fails {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.failsP pool (.cons ux (.cons ax (.cons ay ρ))) = gF ux ax ay)
    {Γ : List Ty} (ax ay ux : BitVec 64) (ρ : Env Γ) :
    (a2pMagIR gen).failsP pool (.cons ax (.cons ay (.cons ux ρ))) = a2MagFails gF ux ax ay := by
  simp only [a2pMagIR, Exp.failsP, Exp.evalP, Env.get, hgen, Bool.false_or, Bool.or_false,
    ite_self, decide_eq_true_eq]
  rfl

private theorem atan2pIR_fails {gen : ∀ {Γ' : List Ty}, Exp (.u64 :: .u64 :: .u64 :: Γ') .f64}
    {gF : BitVec 64 → BitVec 64 → BitVec 64 → Bool}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 64) (ρ : Env Γ'),
      gen.failsP pool (.cons ux (.cons ax (.cons ay ρ))) = gF ux ax ay)
    (y x : Binary64) :
    (atan2pIR gen).failsP pool (.cons x (.cons y .nil)) = atan2Fails gF y x := by
  simp only [atan2pIR, Exp.failsP, Exp.evalP, Env.get, a2pMagIR_fails pool hgen, Bool.false_or,
    Bool.or_false, decide_eq_true_eq]
  rfl

end

/-- **The function fails** exactly where its general case reaches a tiny branch or a tail that
fails. -/
theorem atan2pFn_fails {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnF : Binary64 → Binary64 → Bool}
    (htn : ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'),
      tn.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) = tnF a b)
    {tl : ∀ {Γ' : List Ty}, Exp (Tail64Ctx Γ') .f64} {tlF : Binary64 → Binary64 → Bool → Bool → Bool}
    (htl : ∀ {Γ' : List Ty} (A B : Binary64) (xp iv : Bool) (yv xv : Binary64) (ρ : Env Γ'),
      tl.failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons A (.cons B (.cons xp (.cons iv (.cons yv (.cons xv ρ)))))) = tlF A B xp iv)
    (name : String) (y x : Binary64) :
    (atan2pFn tn tl name).fails y x = atan2Fails (a2GenK (fun _ => false) tnF tlF) y x :=
  atan2pIR_fails _ (fun ux ax ay ρ => a2pGenIR_fails _ htn htl ux ax ay ρ) y x

end Mathri.Atanpi
