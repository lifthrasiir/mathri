/-
Where the frame of the far quotients (`Mathri.Atan2.farIR`) fails: where the program it is around fails
(`farIR_fails`), for the correctly rounded binary64 `atan2` and `atan2pi`.
-/
module

public import Mathri.Atan2.F64.Far
public import Mathri.Atan2.F64.CR.Fn

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats

private theorem farValIR_fails {c2 c1 : Nat} {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnB : Binary64 → Binary64 → Bool}
    (htn : ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'), tn.failsP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) = tnB a b) (y x : Binary64) :
    (farValIR c2 c1 tn).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      if (bits64 x).toNat < (0x8000000000000000#64).toNat then
        (if (absW x).toNat < (absW y).toNat then false else tnB (d64 (absW y).toNat) (d64 (absW x).toNat))
      else (if (absW x).toNat < (absW y).toNat then false else false) := by
  have ht : ∀ (a b : BitVec 64) (ρ : Env Flat), tn.failsP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons b (.cons a (.cons (d64 b.toNat) (.cons (d64 a.toNat) ρ)))) =
      tnB (d64 a.toNat) (d64 b.toNat) := fun a b ρ => by
    have := htn (d64 a.toNat) (d64 b.toNat) ρ
    rwa [bits_d64, bits_d64] at this
  unfold flatEnv flatLo flatHi
  simp only [farValIR, Exp.failsP, Exp.evalP, Env.get, ht, decide_eq_true_eq, Bool.false_or, Bool.or_false,
    ite_self]
  have hn' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) ||| (absW x - absW y)).toNat <
      (0x8000000000000000#64).toNat ↔ _ := far_need (bits64 x) (absW x) (absW y) (absW_lt _) (absW_lt _)
  simp only [hn']
  by_cases h1 : (bits64 x).toNat < (0x8000000000000000#64).toNat <;>
    by_cases h2 : (absW x).toNat < (absW y).toNat <;>
    simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_true, and_false, and_self, false_and, ↓reduceIte] <;> rfl

/-- **The far quotients fail** where the program does. -/
theorem farIR_fails {c2 c1 : Nat} {tn : ∀ {Γ' : List Ty}, Exp (Tiny64Ctx Γ') .f64}
    {tnB : Binary64 → Binary64 → Bool}
    (htn : ∀ {Γ' : List Ty} (a b : Binary64) (ρ : Env Γ'), tn.failsP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (bits64 b) (.cons (bits64 a) (.cons b (.cons a ρ)))) = tnB a b)
    {tlB : Binary64 → Binary64 → Bool → Bool → Bool} {S : Fn2D}
    (hS : ∀ y x, S.fails y x = atan2Fails (a2GenK (fun _ => false) tnB tlB) y x) (name : String)
    (y x : Binary64) :
    (farIR c2 c1 tn S.body name).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      S.fails y x := by
  have e : (farIR c2 c1 tn S.body name).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      if (farT (flatLo y x) (flatHi y x)).toNat < (0x8000000000000000#64).toNat then
        (farValIR c2 c1 tn).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x)
      else S.fails y x := by
    have h : (restIR S.body name).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
        S.fails y x := by
      rfl
    rw [← h]
    unfold flatEnv farT
    simp only [farIR, Exp.failsP, Exp.evalP, Env.get, decide_eq_true_eq, Bool.false_or]
  rw [e]
  split_ifs with h
  swap
  · rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := far_words h
  rw [farValIR_fails htn, hS]
  unfold atan2Fails a2MagFails
  dsimp only
  refine Eq.trans ?_ (ite_eq_left h1).symm
  refine Eq.trans ?_ (ite_eq_left h2).symm
  refine Eq.trans ?_ (ite_eq_left h3).symm
  refine Eq.trans ?_ (ite_eq_left h4).symm
  refine Eq.trans ?_ (ite_eq_right h5).symm
  refine Eq.trans ?_ (ite_eq_right h6).symm
  exact (a2GenK_far (fun _ => false) tnB tlB h).symm

end Mathri.Atan2
