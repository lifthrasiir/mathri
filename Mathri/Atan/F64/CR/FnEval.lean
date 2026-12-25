/-
The fast paths of the binary64 `atan_cr`, `asin_cr` and `acos_cr` (`Mathri.Atan.F64.CR.Fn`)
compute their models (`Mathri.Atan.F64.CR.Fast`).
-/
module

public import Mathri.Atan.F64.CR.FnK2
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

section
variable (pool : Nat → Binary32) {Γ : List Ty}

/-- Take the true arm of the `ite` at the head of the left side. -/
local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

/-- Take the false arm of the `ite` at the head of the left side. -/
local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

theorem a64Comb2SubIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64Comb2SubIR ch cl k).evalP pool ρ =
      ((a64Comb2Sub (d64 ch) (d64 cl) (H, L)).1, (a64Comb2Sub (d64 ch) (d64 cl) (H, L)).2, ()) := by
  change (Exp.let_ _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64Comb2AddIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64Comb2AddIR ch cl k).evalP pool ρ =
      ((a64Comb2Add (d64 ch) (d64 cl) (H, L)).1, (a64Comb2Add (d64 ch) (d64 cl) (H, L)).2, ()) := by
  change (Exp.let_ _ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64AtanFIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AtanFIR fm W).evalP pool (.cons a ρ) = ((a64AtanF fm W a).1, (a64AtanF fm W a).2, ()) := by
  unfold a64AtanFIR a64AtanF
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · iteT h; rw [ite_eq_left h]; exact a64K2IR_eval pool W _ _ _
  · iteF h; rw [ite_eq_right h]
    change (a64Comb2SubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
    rw [a64DivSIR_eval (fm := fm)]
    exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2IR_eval pool W _ _ _)

private theorem a64K2LoIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64K2LoIR fm W).evalP pool (.cons a ρ) = ((a64K2Lo fm W a).1, (a64K2Lo fm W a).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64WLoIR fm _).evalP pool _) _) = _
  rw [a64WLoIR_eval (fm := fm)]
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64SqrtIR fm _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval (fm := fm)]
  change (a64K2IR _ _ _).evalP pool (Env.pushT ((a64DivAIR fm _ _ _).evalP pool _) _) = _
  rw [a64DivAIR_eval (fm := fm), a64K2IR_eval]
  rfl

private theorem a64K2HiIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64K2HiIR fm W).evalP pool (.cons a ρ) = ((a64K2Hi fm W a).1, (a64K2Hi fm W a).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64WHiIR fm _).evalP pool _) _) = _
  rw [a64WHiIR_eval (fm := fm)]
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64SqrtIR fm _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval (fm := fm)]
  change (a64K2IR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
  rw [a64DivSIR_eval (fm := fm), a64K2IR_eval]
  rfl

theorem a64AsinFIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AsinFIR fm W).evalP pool (.cons a ρ) = ((a64AsinF fm W a).1, (a64AsinF fm W a).2, ()) := by
  unfold a64AsinFIR a64AsinF
  by_cases h : (bits64 a).toNat < wISq2
  · iteT h; rw [ite_eq_left h]; exact a64K2LoIR_eval (fm := fm) pool W a ρ
  · iteF h; rw [ite_eq_right h]
    exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2HiIR_eval (fm := fm) pool W a ρ)

theorem a64AcosFIR_eval (W : A64CRWords) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosFIR fm W).evalP pool (.cons a (.cons ux ρ)) =
      ((a64AcosF fm W a (!decide (ux.toNat < 2 ^ 63))).1,
        (a64AcosF fm W a (!decide (ux.toNat < 2 ^ 63))).2, ()) := by
  unfold a64AcosFIR a64AcosF
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteT hs
      exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2LoIR_eval (fm := fm) pool W a _)
    · iteF h; rw [ite_eq_right h]; iteT hs
      exact a64K2HiIR_eval (fm := fm) pool W a _
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteF hs
      exact a64Comb2AddIR_eval pool _ _ _ _ (a64K2LoIR_eval (fm := fm) pool W a _)
    · iteF h; rw [ite_eq_right h]; iteF hs
      exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2HiIR_eval (fm := fm) pool W a _)

private theorem a64Sel2IR_T {c : Exp Γ .bool} {h1 l1 h2 l2 : Exp Γ .f64} {ρ : Env Γ}
    (hc : c.evalP pool ρ = true) :
    (a64Sel2IR c h1 l1 h2 l2).evalP pool ρ = (h1.evalP pool ρ, l1.evalP pool ρ, ()) := by
  show ((Exp.ite c h1 h2).evalP pool ρ, (Exp.ite c l1 l2).evalP pool ρ, ()) = _
  rw [a64ite_T pool hc, a64ite_T pool hc]

private theorem a64Sel2IR_F {c : Exp Γ .bool} {h1 l1 h2 l2 : Exp Γ .f64} {ρ : Env Γ}
    (hc : c.evalP pool ρ = false) :
    (a64Sel2IR c h1 l1 h2 l2).evalP pool ρ = (h2.evalP pool ρ, l2.evalP pool ρ, ()) := by
  show ((Exp.ite c h1 h2).evalP pool ρ, (Exp.ite c l1 l2).evalP pool ρ, ()) = _
  rw [a64ite_F pool hc, a64ite_F pool hc]

theorem a64AtanFVIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AtanFVIR fm W).evalP pool (.cons a ρ) = ((a64AtanF fm W a).1, (a64AtanF fm W a).2, ()) := by
  unfold a64AtanFVIR a64AtanF
  rw [a64note_eval, a64unpack_eval, a64unpack_eval, a64unpack_eval]
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word 0x3ff0000000000001#64)).evalP pool (Env.cons a ρ) = true := decide_eq_true h
    rw [ite_eq_left h, a64ite_T pool hc, a64K2IR_eval,
      a64Comb2SubIR_eval pool _ _ _ _ rfl]
    refine (a64Sel2IR_T pool ?_).trans rfl
    exact decide_eq_true h
  · have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word 0x3ff0000000000001#64)).evalP pool (Env.cons a ρ) = false := decide_eq_false h
    rw [ite_eq_right h, a64ite_F pool hc, a64DivSIR_eval (fm := fm), a64K2IR_eval,
      a64Comb2SubIR_eval pool _ _ _ _ rfl]
    refine (a64Sel2IR_F pool ?_).trans rfl
    exact decide_eq_false h

private theorem a64K2RedIR_lo (W : A64CRWords) (a : Binary64) (ρ : Env Γ) (h : (bits64 a).toNat < wISq2) :
    (a64K2RedIR fm W).evalP pool (.cons a ρ) = ((a64K2Lo fm W a).1, (a64K2Lo fm W a).2, ()) := by
  unfold a64K2RedIR
  rw [a64unpack_eval, a64RedIR_lo (fm := fm) pool a ρ h, a64K2IR_eval]
  rfl

private theorem a64K2RedIR_hi (W : A64CRWords) (a : Binary64) (ρ : Env Γ) (h : ¬(bits64 a).toNat < wISq2) :
    (a64K2RedIR fm W).evalP pool (.cons a ρ) = ((a64K2Hi fm W a).1, (a64K2Hi fm W a).2, ()) := by
  unfold a64K2RedIR
  rw [a64unpack_eval, a64RedIR_hi (fm := fm) pool a ρ h, a64K2IR_eval]
  rfl

theorem a64AsinFVIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AsinFVIR fm W).evalP pool (.cons a ρ) = ((a64AsinF fm W a).1, (a64AsinF fm W a).2, ()) := by
  unfold a64AsinFVIR a64AsinF
  rw [a64unpack_eval]
  by_cases h : (bits64 a).toNat < wISq2
  · rw [ite_eq_left h, a64K2RedIR_lo (fm := fm) pool W a ρ h, a64unpack_eval,
      a64Comb2SubIR_eval pool _ _ _ _ rfl]
    refine (a64Sel2IR_T pool ?_).trans rfl
    exact decide_eq_true h
  · rw [ite_eq_right h, a64K2RedIR_hi (fm := fm) pool W a ρ h, a64unpack_eval,
      a64Comb2SubIR_eval pool _ _ _ _ rfl]
    refine (a64Sel2IR_F pool ?_).trans rfl
    exact decide_eq_false h

theorem a64AcosFVIR_eval (W : A64CRWords) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosFVIR fm W).evalP pool (.cons a (.cons ux ρ)) =
      ((a64AcosF fm W a (!decide (ux.toNat < 2 ^ 63))).1,
        (a64AcosF fm W a (!decide (ux.toNat < 2 ^ 63))).2, ()) := by
  unfold a64AcosFVIR a64AcosF
  rw [a64note_eval, a64unpack_eval]
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · rw [ite_eq_left h, a64K2RedIR_lo (fm := fm) pool W a _ h, a64unpack_eval,
        a64Comb2SubIR_eval pool _ _ _ _ rfl, a64unpack_eval, a64Comb2AddIR_eval pool _ _ _ _ rfl,
        a64unpack_eval, a64Comb2SubIR_eval pool _ _ _ _ rfl]
      iteT h
      refine (a64Sel2IR_T pool ?_).trans rfl
      exact decide_eq_true hs
    · rw [ite_eq_right h, a64K2RedIR_hi (fm := fm) pool W a _ h, a64unpack_eval,
        a64Comb2SubIR_eval pool _ _ _ _ rfl, a64unpack_eval, a64Comb2AddIR_eval pool _ _ _ _ rfl,
        a64unpack_eval, a64Comb2SubIR_eval pool _ _ _ _ rfl]
      iteF h
      refine (a64Sel2IR_T pool ?_).trans rfl
      exact decide_eq_true hs
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · rw [ite_eq_left h, a64K2RedIR_lo (fm := fm) pool W a _ h, a64unpack_eval,
        a64Comb2SubIR_eval pool _ _ _ _ rfl, a64unpack_eval, a64Comb2AddIR_eval pool _ _ _ _ rfl,
        a64unpack_eval, a64Comb2SubIR_eval pool _ _ _ _ rfl]
      iteT h
      refine (a64Sel2IR_F pool ?_).trans rfl
      exact decide_eq_false hs
    · rw [ite_eq_right h, a64K2RedIR_hi (fm := fm) pool W a _ h, a64unpack_eval,
        a64Comb2SubIR_eval pool _ _ _ _ rfl, a64unpack_eval, a64Comb2AddIR_eval pool _ _ _ _ rfl,
        a64unpack_eval, a64Comb2SubIR_eval pool _ _ _ _ rfl]
      iteF h
      refine (a64Sel2IR_F pool ?_).trans rfl
      exact decide_eq_false hs

end

end Mathri.Atan
