/-
The binary64 `atan_p0`, `asin_p0` and `acos_p0` programs compute their models: the functions on
`|x|` and the whole programs, from the steps of `Mathri.Atan.F64.FnEval`.
-/
module

public import Mathri.Atan.F64.FnEval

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

private theorem a64AtanKIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AtanKIR fm W).evalP pool (.cons a ρ) = a64AtanK fm W a := by
  unfold a64AtanKIR a64AtanK
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (a64KerIR_eval pool W _ _ _)
  · iteF h; rw [ite_eq_right h]
    change (a64CombSubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
    rw [a64DivSIR_eval (fm := fm)]
    exact a64CombSubIR_eval pool _ _ _ _ (a64KerIR_eval pool W _ _ _)

private theorem a64KLoIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64KLoIR fm W).evalP pool (.cons a ρ) = ((a64KLo fm W a).1, (a64KLo fm W a).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64WLoIR fm _).evalP pool _) _) = _
  rw [a64WLoIR_eval (fm := fm)]
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64SqrtIR fm _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval (fm := fm)]
  change (a64KerIR _ _ _).evalP pool (Env.pushT ((a64DivAIR fm _ _ _).evalP pool _) _) = _
  rw [a64DivAIR_eval (fm := fm), a64KerIR_eval]
  rfl

private theorem a64KHiIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64KHiIR fm W).evalP pool (.cons a ρ) = ((a64KHi fm W a).1, (a64KHi fm W a).2, ()) := by
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64WHiIR fm _).evalP pool _) _) = _
  rw [a64WHiIR_eval (fm := fm)]
  change (Exp.unpack _ _ _).evalP pool (Env.pushT ((a64SqrtIR fm _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval (fm := fm)]
  change (a64KerIR _ _ _).evalP pool (Env.pushT ((a64DivSIR fm _ _ _).evalP pool _) _) = _
  rw [a64DivSIR_eval (fm := fm), a64KerIR_eval]
  rfl

private theorem a64AsinKIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AsinKIR fm W).evalP pool (.cons a ρ) = a64AsinK fm W a := by
  unfold a64AsinKIR a64AsinK
  by_cases h : (bits64 a).toNat < wISq2
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (a64KLoIR_eval (fm := fm) pool W a ρ)
  · iteF h; rw [ite_eq_right h]
    exact a64CombSubIR_eval pool _ _ _ _ (a64KHiIR_eval (fm := fm) pool W a ρ)

private theorem a64AcosKIR_eval (W : A64Words) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosKIR fm W).evalP pool (.cons a (.cons ux ρ)) =
      a64AcosK fm W a (!decide (ux.toNat < 2 ^ 63)) := by
  unfold a64AcosKIR a64AcosK
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteT hs
      exact a64CombSubIR_eval pool _ _ _ _ (a64KLoIR_eval (fm := fm) pool W a _)
    · iteF h; rw [ite_eq_right h]; iteT hs
      exact a64SumIR_eval pool _ _ (a64KHiIR_eval (fm := fm) pool W a _)
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteF hs
      exact a64CombAddIR_eval pool _ _ _ _ (a64KLoIR_eval (fm := fm) pool W a _)
    · iteF h; rw [ite_eq_right h]; iteF hs
      exact a64CombSubIR_eval pool _ _ _ _ (a64KHiIR_eval (fm := fm) pool W a _)

private theorem a64AtanKVIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AtanKVIR fm W).evalP pool (.cons a ρ) = a64AtanK fm W a := by
  unfold a64AtanKVIR a64AtanK
  rw [a64note_eval, a64unpack_eval, a64unpack_eval]
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word 0x3ff0000000000001#64)).evalP pool (Env.cons a ρ) = true := decide_eq_true h
    rw [ite_eq_left h, a64ite_T pool hc]
    rw [a64KerIR_eval, a64let_eval, a64let_eval]
    iteT h
    exact a64SumIR_eval pool _ _ rfl
  · have hc : (Exp.ult (Γ := .f64 :: Γ) (Exp.bits64 (v# 0))
      (Exp.word 0x3ff0000000000001#64)).evalP pool (Env.cons a ρ) = false := decide_eq_false h
    rw [ite_eq_right h, a64ite_F pool hc, a64DivSIR_eval (fm := fm)]
    rw [a64KerIR_eval, a64let_eval, a64let_eval]
    iteF h
    exact a64CombSubIR_eval pool _ _ _ _ rfl

private theorem a64KRedIR_lo (W : A64Words) (a : Binary64) (ρ : Env Γ) (h : (bits64 a).toNat < wISq2) :
    (a64KRedIR fm W).evalP pool (.cons a ρ) = ((a64KLo fm W a).1, (a64KLo fm W a).2, ()) := by
  unfold a64KRedIR
  rw [a64unpack_eval, a64RedIR_lo (fm := fm) pool a ρ h, a64KerIR_eval]
  rfl

private theorem a64KRedIR_hi (W : A64Words) (a : Binary64) (ρ : Env Γ) (h : ¬(bits64 a).toNat < wISq2) :
    (a64KRedIR fm W).evalP pool (.cons a ρ) = ((a64KHi fm W a).1, (a64KHi fm W a).2, ()) := by
  unfold a64KRedIR
  rw [a64unpack_eval, a64RedIR_hi (fm := fm) pool a ρ h, a64KerIR_eval]
  rfl

private theorem a64AsinKVIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AsinKVIR fm W).evalP pool (.cons a ρ) = a64AsinK fm W a := by
  unfold a64AsinKVIR a64AsinK
  rw [a64unpack_eval]
  by_cases h : (bits64 a).toNat < wISq2
  · rw [ite_eq_left h, a64KRedIR_lo (fm := fm) pool W a ρ h, a64let_eval, a64let_eval]
    iteT h
    exact a64SumIR_eval pool _ _ rfl
  · rw [ite_eq_right h, a64KRedIR_hi (fm := fm) pool W a ρ h, a64let_eval, a64let_eval]
    iteF h
    exact a64CombSubIR_eval pool _ _ _ _ rfl

private theorem a64AcosKVIR_eval (W : A64Words) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosKVIR fm W).evalP pool (.cons a (.cons ux ρ)) =
      a64AcosK fm W a (!decide (ux.toNat < 2 ^ 63)) := by
  unfold a64AcosKVIR a64AcosK
  rw [a64note_eval, a64unpack_eval]
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · rw [ite_eq_left h, a64KRedIR_lo (fm := fm) pool W a _ h, a64let_eval, a64let_eval, a64let_eval,
        a64let_eval]
      iteT h; iteT hs
      exact a64CombSubIR_eval pool _ _ _ _ rfl
    · rw [ite_eq_right h, a64KRedIR_hi (fm := fm) pool W a _ h, a64let_eval, a64let_eval, a64let_eval,
        a64let_eval]
      iteF h; iteT hs
      exact a64SumIR_eval pool _ _ rfl
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · rw [ite_eq_left h, a64KRedIR_lo (fm := fm) pool W a _ h, a64let_eval, a64let_eval, a64let_eval,
        a64let_eval]
      iteT h; iteF hs
      exact a64CombAddIR_eval pool _ _ _ _ rfl
    · rw [ite_eq_right h, a64KRedIR_hi (fm := fm) pool W a _ h, a64let_eval, a64let_eval, a64let_eval,
        a64let_eval]
      iteF h; iteF hs
      exact a64CombSubIR_eval pool _ _ _ _ rfl

private theorem atan64IRk_evalP (W : A64Words) {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = a64AtanK fm W a)
    (x : Binary64) : (atan64IRk K).evalP pool (.cons x .nil) = atan64F fm W x := by
  unfold atan64IRk atan64F
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3]
        change ExecFloat.Binary.ofNatBits (bits64 ((K _).evalP pool (.cons _ _)) ^^^ _).toNat = _
        rw [hK]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

private theorem asin64IRk_evalP (W : A64Words) {K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ρ : Env Γ), (K Γ).evalP pool (.cons a ρ) = a64AsinK fm W a)
    (x : Binary64) : (asin64IRk K).evalP pool (.cons x .nil) = asin64F fm W x := by
  unfold asin64IRk asin64F
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3]
      change ExecFloat.Binary.ofNatBits (bits64 ((K _).evalP pool (.cons _ _)) ^^^ _).toNat = _
      rw [hK]; rfl
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

private theorem acos64IRk_evalP (W : A64Words) {K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64}
    (hK : ∀ (Γ : List Ty) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ),
      (K Γ).evalP pool (.cons a (.cons ux ρ)) = a64AcosK fm W a (!decide (ux.toNat < 2 ^ 63)))
    (x : Binary64) : (acos64IRk K).evalP pool (.cons x .nil) = acos64F fm W x := by
  unfold acos64IRk acos64F
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval, a64let_eval, a64let_eval]
      exact hK _ _ _ _
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end

theorem atan64IR_eval (W : A64Words) (x : Binary64) :
    (atan64IR fm W).eval (.cons x .nil) = atan64F fm W x :=
  atan64IRk_evalP (fm := fm) _ W (fun _ a ρ => a64AtanKIR_eval (fm := fm) _ W a ρ) x

theorem atan64VIR_eval (W : A64Words) (x : Binary64) :
    (atan64VIR fm W).eval (.cons x .nil) = atan64F fm W x :=
  atan64IRk_evalP (fm := fm) _ W (fun _ a ρ => a64AtanKVIR_eval (fm := fm) _ W a ρ) x

theorem asin64IR_eval (W : A64Words) (x : Binary64) :
    (asin64IR fm W).eval (.cons x .nil) = asin64F fm W x :=
  asin64IRk_evalP (fm := fm) _ W (fun _ a ρ => a64AsinKIR_eval (fm := fm) _ W a ρ) x

theorem asin64VIR_eval (W : A64Words) (x : Binary64) :
    (asin64VIR fm W).eval (.cons x .nil) = asin64F fm W x :=
  asin64IRk_evalP (fm := fm) _ W (fun _ a ρ => a64AsinKVIR_eval (fm := fm) _ W a ρ) x

theorem acos64IR_eval (W : A64Words) (x : Binary64) :
    (acos64IR fm W).eval (.cons x .nil) = acos64F fm W x :=
  acos64IRk_evalP (fm := fm) _ W (fun _ a ux ρ => a64AcosKIR_eval (fm := fm) _ W a ux ρ) x

theorem acos64VIR_eval (W : A64Words) (x : Binary64) :
    (acos64VIR fm W).eval (.cons x .nil) = acos64F fm W x :=
  acos64IRk_evalP (fm := fm) _ W (fun _ a ux ρ => a64AcosKVIR_eval (fm := fm) _ W a ux ρ) x

end Mathri.Atan
