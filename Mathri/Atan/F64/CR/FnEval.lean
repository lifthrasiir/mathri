/-
The fast paths of the binary64 `atan_cr`, `asin_cr` and `acos_cr` (`Mathri.Atan.F64.CR.Fn`)
compute their models (`Mathri.Atan.F64.CR.Fast`).
-/
import Mathri.Atan.F64.CR.FnK2

namespace Mathri.Atan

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
  change (Exp.let_ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64Comb2AddIR_eval (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) (ρ : Env Γ)
    {H L : Binary64} (hk : k.evalP pool ρ = (H, L, ())) :
    (a64Comb2AddIR ch cl k).evalP pool ρ =
      ((a64Comb2Add (d64 ch) (d64 cl) (H, L)).1, (a64Comb2Add (d64 ch) (d64 cl) (H, L)).2, ()) := by
  change (Exp.let_ _ _).evalP pool (Env.pushT (k.evalP pool ρ) ρ) = _
  rw [hk]; rfl

theorem a64AtanFIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AtanFIR W).evalP pool (.cons a ρ) = ((a64AtanF W a).1, (a64AtanF W a).2, ()) := by
  unfold a64AtanFIR a64AtanF
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · iteT h; rw [ite_eq_left h]; exact a64K2IR_eval pool W _ _ _
  · iteF h; rw [ite_eq_right h]
    change (a64Comb2SubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR _ _ _).evalP pool _) _) = _
    rw [a64DivSIR_eval]
    exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2IR_eval pool W _ _ _)

theorem a64K2LoIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64K2LoIR W).evalP pool (.cons a ρ) = ((a64K2Lo W a).1, (a64K2Lo W a).2, ()) := by
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64WLoIR _).evalP pool _) _) = _
  rw [a64WLoIR_eval]
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64SqrtIR _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval]
  change (a64K2IR _ _ _).evalP pool (Env.pushT ((a64DivAIR _ _ _).evalP pool _) _) = _
  rw [a64DivAIR_eval, a64K2IR_eval]
  rfl

theorem a64K2HiIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64K2HiIR W).evalP pool (.cons a ρ) = ((a64K2Hi W a).1, (a64K2Hi W a).2, ()) := by
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64WHiIR _).evalP pool _) _) = _
  rw [a64WHiIR_eval]
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64SqrtIR _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval]
  change (a64K2IR _ _ _).evalP pool (Env.pushT ((a64DivSIR _ _ _).evalP pool _) _) = _
  rw [a64DivSIR_eval, a64K2IR_eval]
  rfl

theorem a64AsinFIR_eval (W : A64CRWords) (a : Binary64) (ρ : Env Γ) :
    (a64AsinFIR W).evalP pool (.cons a ρ) = ((a64AsinF W a).1, (a64AsinF W a).2, ()) := by
  unfold a64AsinFIR a64AsinF
  by_cases h : (bits64 a).toNat < wISq2
  · iteT h; rw [ite_eq_left h]; exact a64K2LoIR_eval pool W a ρ
  · iteF h; rw [ite_eq_right h]
    exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2HiIR_eval pool W a ρ)

theorem a64AcosFIR_eval (W : A64CRWords) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosFIR W).evalP pool (.cons a (.cons ux ρ)) =
      ((a64AcosF W a (!decide (ux.toNat < 2 ^ 63))).1,
        (a64AcosF W a (!decide (ux.toNat < 2 ^ 63))).2, ()) := by
  unfold a64AcosFIR a64AcosF
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteT hs
      exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2LoIR_eval pool W a _)
    · iteF h; rw [ite_eq_right h]; iteT hs
      exact a64K2HiIR_eval pool W a _
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteF hs
      exact a64Comb2AddIR_eval pool _ _ _ _ (a64K2LoIR_eval pool W a _)
    · iteF h; rw [ite_eq_right h]; iteF hs
      exact a64Comb2SubIR_eval pool _ _ _ _ (a64K2HiIR_eval pool W a _)

end

end Mathri.Atan
