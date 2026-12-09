/-
The binary64 `atan_p0`, `asin_p0` and `acos_p0` programs compute their models: the functions on
`|x|` and the whole programs, from the steps of `Mathri.Atan.F64.P0.FnEval`.
-/
import Mathri.Atan.F64.P0.FnEval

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

theorem a64AtanKIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AtanKIR W).evalP pool (.cons a ρ) = a64AtanK W a := by
  unfold a64AtanKIR a64AtanK
  by_cases h : (bits64 a).toNat < wOne64 + 1
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (a64KerIR_eval pool W _ _ _)
  · iteF h; rw [ite_eq_right h]
    change (a64CombSubIR _ _ _).evalP pool (Env.pushT ((a64DivSIR _ _ _).evalP pool _) _) = _
    rw [a64DivSIR_eval]
    exact a64CombSubIR_eval pool _ _ _ _ (a64KerIR_eval pool W _ _ _)

theorem a64KLoIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64KLoIR W).evalP pool (.cons a ρ) = ((a64KLo W a).1, (a64KLo W a).2, ()) := by
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64WLoIR _).evalP pool _) _) = _
  rw [a64WLoIR_eval]
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64SqrtIR _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval]
  change (a64KerIR _ _ _).evalP pool (Env.pushT ((a64DivAIR _ _ _).evalP pool _) _) = _
  rw [a64DivAIR_eval, a64KerIR_eval]
  rfl

theorem a64KHiIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64KHiIR W).evalP pool (.cons a ρ) = ((a64KHi W a).1, (a64KHi W a).2, ()) := by
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64WHiIR _).evalP pool _) _) = _
  rw [a64WHiIR_eval]
  change (Exp.unpack _ _).evalP pool (Env.pushT ((a64SqrtIR _ _).evalP pool _) _) = _
  rw [a64SqrtIR_eval]
  change (a64KerIR _ _ _).evalP pool (Env.pushT ((a64DivSIR _ _ _).evalP pool _) _) = _
  rw [a64DivSIR_eval, a64KerIR_eval]
  rfl

theorem a64AsinKIR_eval (W : A64Words) (a : Binary64) (ρ : Env Γ) :
    (a64AsinKIR W).evalP pool (.cons a ρ) = a64AsinK W a := by
  unfold a64AsinKIR a64AsinK
  by_cases h : (bits64 a).toNat < wISq2
  · iteT h; rw [ite_eq_left h]
    exact a64SumIR_eval pool _ _ (a64KLoIR_eval pool W a ρ)
  · iteF h; rw [ite_eq_right h]
    exact a64CombSubIR_eval pool _ _ _ _ (a64KHiIR_eval pool W a ρ)

theorem a64AcosKIR_eval (W : A64Words) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (a64AcosKIR W).evalP pool (.cons a (.cons ux ρ)) =
      a64AcosK W a (!decide (ux.toNat < 2 ^ 63)) := by
  unfold a64AcosKIR a64AcosK
  by_cases hs : ux.toNat < 2 ^ 63
  · simp only [hs, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteT hs
      exact a64CombSubIR_eval pool _ _ _ _ (a64KLoIR_eval pool W a _)
    · iteF h; rw [ite_eq_right h]; iteT hs
      exact a64SumIR_eval pool _ _ (a64KHiIR_eval pool W a _)
  · simp only [hs, decide_false, Bool.not_false, ↓reduceIte]
    by_cases h : (bits64 a).toNat < wISq2
    · iteT h; rw [ite_eq_left h]; iteF hs
      exact a64CombAddIR_eval pool _ _ _ _ (a64KLoIR_eval pool W a _)
    · iteF h; rw [ite_eq_right h]; iteF hs
      exact a64CombSubIR_eval pool _ _ _ _ (a64KHiIR_eval pool W a _)

theorem atan64IR_evalP (W : A64Words) (x : Binary64) :
    (atan64IR W).evalP pool (.cons x .nil) = atan64F W x := by
  unfold atan64IR atan64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < 0x7ff0000000000001
  · iteT h1; rw [ite_eq_left h1]
    by_cases h2 : (absW x).toNat < 0x4350000000000000
    · iteT h2; rw [ite_eq_left h2]
      by_cases h3 : (absW x).toNat < 0x3e40000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3]
        change ExecFloat.Binary.ofNatBits (bits64 ((a64AtanKIR W).evalP pool (.cons _ _)) ^^^ _).toNat = _
        rw [a64AtanKIR_eval]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl
  · iteF h1; rw [ite_eq_right h1]; rfl

theorem asin64IR_evalP (W : A64Words) (x : Binary64) :
    (asin64IR W).evalP pool (.cons x .nil) = asin64F W x := by
  unfold asin64IR asin64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3]
      change ExecFloat.Binary.ofNatBits (bits64 ((a64AsinKIR W).evalP pool (.cons _ _)) ^^^ _).toNat = _
      rw [a64AsinKIR_eval]; rfl
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem acos64IR_evalP (W : A64Words) (x : Binary64) :
    (acos64IR W).evalP pool (.cons x .nil) = acos64F W x := by
  unfold acos64IR acos64F
  rw [a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval, a64let_eval, a64let_eval]
      exact a64AcosKIR_eval pool W _ _ _
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

end

theorem atan64IR_eval (W : A64Words) (x : Binary64) :
    (atan64IR W).eval (.cons x .nil) = atan64F W x := atan64IR_evalP _ W x

theorem asin64IR_eval (W : A64Words) (x : Binary64) :
    (asin64IR W).eval (.cons x .nil) = asin64F W x := asin64IR_evalP _ W x

theorem acos64IR_eval (W : A64Words) (x : Binary64) :
    (acos64IR W).eval (.cons x .nil) = acos64F W x := acos64IR_evalP _ W x

end Mathri.Atan
