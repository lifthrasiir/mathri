/-
The binary64 `atan_cr`, `asin_cr` and `acos_cr` programs compute their models
(`Mathri.Atan.atan64CRF` …), around an accurate path program that computes `accF`.
-/
module

public import Mathri.Atan.F64.CR.FnEval
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The pool of `Exp.eval`. -/
abbrev a64Pool : Nat → Binary32 := fun w => ExecFloat.Binary.ofNatBits w

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

section
variable {Γ : List Ty}

private theorem a64SelIR_eval (sgn : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (a64SelIR sgn acc k).evalP a64Pool (.cons (bits64 x) ρ) = a64Sel (H, L) accF x sgn := by
  unfold a64SelIR
  rw [a64note_eval, a64unpack_eval, hk]
  unfold a64Sel
  by_cases h : 0 < (bits64 (a64Ziv (H, L)).1 ^^^ bits64 (a64Ziv (H, L)).2).toNat
  · rw [ite_eq_left h]
    iteT h
    exact hacc _ _ _
  · rw [ite_eq_right h]
    iteF h
    cases sgn <;> rfl

end

private theorem atan64CRIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (spmd : Bool) (x : Binary64) :
    (atan64CRIR fm W acc spmd).evalP a64Pool (.cons x .nil) = atan64CRF fm W accF x := by
  unfold atan64CRIR atan64CRF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact a64SelIR_eval true hacc _ x _ (by
          cases spmd
          · exact (a64let_eval _ _ _ _).trans (a64AtanFIR_eval (fm := fm) _ W _ _)
          · exact (a64let_eval _ _ _ _).trans (a64AtanFVIR_eval (fm := fm) _ W _ _))
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

private theorem asin64CRIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (spmd : Bool) (x : Binary64) :
    (asin64CRIR fm W acc spmd).evalP a64Pool (.cons x .nil) = asin64CRF fm W accF x := by
  unfold asin64CRIR asin64CRF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact a64SelIR_eval true hacc _ x _ (by
        cases spmd
        · exact (a64let_eval _ _ _ _).trans (a64AsinFIR_eval (fm := fm) _ W _ _)
        · exact (a64let_eval _ _ _ _).trans (a64AsinFVIR_eval (fm := fm) _ W _ _))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

private theorem acos64CRIR_eval (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (spmd : Bool) (x : Binary64) :
    (acos64CRIR fm W acc spmd).evalP a64Pool (.cons x .nil) = acos64CRF fm W accF x := by
  unfold acos64CRIR acos64CRF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact a64SelIR_eval false hacc _ x _
        (by
          cases spmd
          · exact (a64let_eval _ _ _ _).trans (a64AcosFIR_eval (fm := fm) _ W _ (bits64 x) _)
          · exact (a64let_eval _ _ _ _).trans (a64AcosFVIR_eval (fm := fm) _ W _ (bits64 x) _))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem atan64CRIR_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (spmd : Bool := false) :
    (⟨name, atan64CRIR fm W acc spmd⟩ : Fn1D).run = atan64CRF fm W accF :=
  funext (atan64CRIR_eval (fm := fm) W hacc spmd)

theorem asin64CRIR_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (spmd : Bool := false) :
    (⟨name, asin64CRIR fm W acc spmd⟩ : Fn1D).run = asin64CRF fm W accF :=
  funext (asin64CRIR_eval (fm := fm) W hacc spmd)

theorem acos64CRIR_run (W : A64CRWords) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) (spmd : Bool := false) :
    (⟨name, acos64CRIR fm W acc spmd⟩ : Fn1D).run = acos64CRF fm W accF :=
  funext (acos64CRIR_eval (fm := fm) W hacc spmd)

end Mathri.Atan
