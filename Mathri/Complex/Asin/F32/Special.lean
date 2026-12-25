/-
The special values of the binary32 inverse sines and cosines, as programs: the real and the imaginary
part of `arcsin` and of `arccos` where a part of the argument is infinite or NaN. The hyperbolic
functions use the same with the parts exchanged.
-/
module

public import Mathri.Complex.Asin.Spec

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR

/-- `Re arcsin(x + iy)`. -/
def sinSpE {Γ : List Ty} (A : Angles) (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .ite (isInfE x)
    (.ite (isFinE y) (sgE x (.f32 A.a2)) (.ite (isInfE y) (sgE x (.f32 A.a1)) (.sub y y)))
  (.ite (isInfE y) (.ite (isFinE x) (sgE x (.f32 0)) (.sub x x))
  (.ite (isZeroE x) x (.sub x y)))

/-- `Re arccos(x + iy)`. -/
def cosSpE {Γ : List Ty} (A : Angles) (x y : Exp Γ .f32) : Exp Γ .f32 :=
  .ite (isInfE x)
    (.ite (isFinE y) (.ite (isNegE x) (.f32 A.a4) (.f32 0))
      (.ite (isInfE y) (.ite (isNegE x) (.f32 A.a3) (.f32 A.a1)) (.sub y y)))
  (.ite (isInfE y) (.ite (isFinE x) (.f32 A.a2) (.sub x x))
  (.ite (isZeroE x) (.f32 A.a2) (.sub x y)))

/-- The imaginary parts: the infinity `m` where a part is infinite, else a NaN. -/
def imSpE {Γ : List Ty} (x y m : Exp Γ .f32) : Exp Γ .f32 :=
  .ite (.ite (isInfE x) (.bconst true) (isInfE y)) m (.sub x y)

/-- `±∞` with the sign of `y`. -/
def infSgE {Γ : List Ty} (y : Exp Γ .f32) : Exp Γ .f32 := sgE y (.f32 0x7f800000)

theorem infSgE_eval {Γ : List Ty} (y : Exp Γ .f32) (ρ : Env Γ) :
    (infSgE y).eval ρ = sg32 (y.eval ρ) F32.inf32 := sgE_eval y (.f32 0x7f800000) ρ

open Classical in
noncomputable def sinSp (A : Angles) (x y : Binary32) : Binary32 :=
  if Inf32 x then
    (if F32.Fin32 y then sg32 x (ang A.a2) else if Inf32 y then sg32 x (ang A.a1) else y - y)
  else if Inf32 y then (if F32.Fin32 x then sg32 x F32.zero32 else x - x)
  else if F32.Fin32 x ∧ F32.val x = 0 then x else x - y

open Classical in
noncomputable def cosSp (A : Angles) (x y : Binary32) : Binary32 :=
  if Inf32 x then
    (if F32.Fin32 y then (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then ang A.a4 else F32.zero32)
     else if Inf32 y then (if 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x then ang A.a3 else ang A.a1)
     else y - y)
  else if Inf32 y then (if F32.Fin32 x then ang A.a2 else x - x)
  else if F32.Fin32 x ∧ F32.val x = 0 then ang A.a2 else x - y

open Classical in
noncomputable def imSp (x y m : Binary32) : Binary32 :=
  if Inf32 x ∨ Inf32 y then m else x - y

open Classical in
theorem sinSpE_eval {Γ : List Ty} (A : Angles) (x y : Exp Γ .f32) (ρ : Env Γ) :
    (sinSpE A x y).eval ρ = sinSp A (x.eval ρ) (y.eval ρ) :=
  ite_ev (isInf_ev x ρ) (ite_ev (isFinE_iff ρ y) (sgE_eval x (.f32 A.a2) ρ)
      (ite_ev (isInf_ev y ρ) (sgE_eval x (.f32 A.a1) ρ) rfl))
    (ite_ev (isInf_ev y ρ) (ite_ev (isFinE_iff ρ x) (sgE_eval x (.f32 0) ρ) rfl)
      (ite_ev (isZeroE_iff ρ x) rfl rfl))

open Classical in
theorem cosSpE_eval {Γ : List Ty} (A : Angles) (x y : Exp Γ .f32) (ρ : Env Γ) :
    (cosSpE A x y).eval ρ = cosSp A (x.eval ρ) (y.eval ρ) :=
  ite_ev (isInf_ev x ρ) (ite_ev (isFinE_iff ρ y) (ite_ev (isNegE_iff ρ x) rfl rfl)
      (ite_ev (isInf_ev y ρ) (ite_ev (isNegE_iff ρ x) rfl rfl) rfl))
    (ite_ev (isInf_ev y ρ) (ite_ev (isFinE_iff ρ x) rfl rfl)
      (ite_ev (isZeroE_iff ρ x) rfl rfl))

theorem anyInf_iff {Γ : List Ty} (x y : Exp Γ .f32) (ρ : Env Γ) :
    (Exp.ite (isInfE x) (.bconst true) (isInfE y)).eval ρ = true ↔
      Inf32 (x.eval ρ) ∨ Inf32 (y.eval ρ) := by
  have h1 := isInf_ev x ρ
  have h2 := isInf_ev y ρ
  by_cases k : (isInfE x).eval ρ = true
  · rw [ite_t k]; exact ⟨fun _ => .inl (h1.1 k), fun _ => rfl⟩
  · rw [ite_f k]
    exact ⟨fun k' => .inr (h2.1 k'), fun k' => h2.2 (k'.resolve_left (fun q => k (h1.2 q)))⟩

open Classical in
theorem imSpE_eval {Γ : List Ty} (x y m : Exp Γ .f32) (ρ : Env Γ) :
    (imSpE x y m).eval ρ = imSp (x.eval ρ) (y.eval ρ) (m.eval ρ) :=
  ite_ev (anyInf_iff x y ρ) rfl rfl

/-! ## The tables -/

variable {A : Angles} {x y m : Binary32}

theorem imSp_inf (h : Inf32 x ∨ Inf32 y) : imSp x y m = m := ite_eq_left h

theorem imSp_nan (hx : ¬ Inf32 x) (hy : ¬ Inf32 y) (h : NaN32 x ∨ NaN32 y) : NaN32 (imSp x y m) := by
  unfold imSp; rw [ite_eq_right (not_or.2 ⟨hx, hy⟩)]; exact nan_sub' h

theorem sinSp_zero (hx : F32.Fin32 x) (h0 : F32.val x = 0) (hy : NaN32 y) : sinSp A x y = x := by
  unfold sinSp
  rw [ite_eq_right (not_inf_fin hx), ite_eq_right (not_inf_nan hy), ite_eq_left ⟨hx, h0⟩]

theorem sinSp_inf_fin (hx : Inf32 x) (hy : F32.Fin32 y) : sinSp A x y = sg32 x (ang A.a2) := by
  unfold sinSp; rw [ite_eq_left hx, ite_eq_left hy]

theorem sinSp_inf_inf (hx : Inf32 x) (hy : Inf32 y) : sinSp A x y = sg32 x (ang A.a1) := by
  unfold sinSp; rw [ite_eq_left hx, ite_eq_right (not_fin_inf hy), ite_eq_left hy]

theorem sinSp_fin_inf (hx : F32.Fin32 x) (hy : Inf32 y) : sinSp A x y = sg32 x F32.zero32 := by
  unfold sinSp; rw [ite_eq_right (not_inf_fin hx), ite_eq_left hy, ite_eq_left hx]

theorem sinSp_mix (h : Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y) : NaN32 (sinSp A x y) := by
  unfold sinSp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right (not_fin_nan h2), ite_eq_right (not_inf_nan h2)]
    exact nan_sub' (.inl h2)
  · rw [ite_eq_right (not_inf_nan h1), ite_eq_left h2, ite_eq_right (not_fin_nan h1)]
    exact nan_sub' (.inl h1)

theorem sinSp_nan (hx : ¬ Inf32 x) (hy : ¬ Inf32 y) (h0 : ¬ (F32.Fin32 x ∧ F32.val x = 0))
    (h : NaN32 x ∨ NaN32 y) : NaN32 (sinSp A x y) := by
  unfold sinSp
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right h0]; exact nan_sub' h

private theorem ip : Inf32 F32.inf32 := .inl rfl
private theorem im : Inf32 F32.ninf32 := .inr rfl
private theorem pinf_word : ¬ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits F32.inf32 := by decide
private theorem ninf_word : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits F32.ninf32 := by decide

theorem cosSp_inf_fin (hy : F32.Fin32 y) :
    cosSp A F32.inf32 y = F32.zero32 ∧ cosSp A F32.ninf32 y = ang A.a4 := by
  unfold cosSp
  constructor
  · rw [ite_eq_left ip, ite_eq_left hy, ite_eq_right pinf_word]
  · rw [ite_eq_left im, ite_eq_left hy, ite_eq_left ninf_word]

theorem cosSp_inf_inf (hy : Inf32 y) :
    cosSp A F32.inf32 y = ang A.a1 ∧ cosSp A F32.ninf32 y = ang A.a3 := by
  unfold cosSp
  constructor
  · rw [ite_eq_left ip, ite_eq_right (not_fin_inf hy), ite_eq_left hy,
      ite_eq_right pinf_word]
  · rw [ite_eq_left im, ite_eq_right (not_fin_inf hy), ite_eq_left hy,
      ite_eq_left ninf_word]

theorem cosSp_fin_inf (hx : F32.Fin32 x) (hy : Inf32 y) : cosSp A x y = ang A.a2 := by
  unfold cosSp; rw [ite_eq_right (not_inf_fin hx), ite_eq_left hy, ite_eq_left hx]

theorem cosSp_mix (h : Inf32 x ∧ NaN32 y ∨ NaN32 x ∧ Inf32 y) : NaN32 (cosSp A x y) := by
  unfold cosSp
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right (not_fin_nan h2), ite_eq_right (not_inf_nan h2)]
    exact nan_sub' (.inl h2)
  · rw [ite_eq_right (not_inf_nan h1), ite_eq_left h2, ite_eq_right (not_fin_nan h1)]
    exact nan_sub' (.inl h1)

theorem cosSp_zero (hx : F32.Fin32 x) (h0 : F32.val x = 0) (hy : NaN32 y) :
    cosSp A x y = ang A.a2 := by
  unfold cosSp
  rw [ite_eq_right (not_inf_fin hx), ite_eq_right (not_inf_nan hy), ite_eq_left ⟨hx, h0⟩]

theorem cosSp_nan (hx : ¬ Inf32 x) (hy : ¬ Inf32 y) (h0 : ¬ (F32.Fin32 x ∧ F32.val x = 0))
    (h : NaN32 x ∨ NaN32 y) : NaN32 (cosSp A x y) := by
  unfold cosSp
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right h0]; exact nan_sub' h

/-- An infinite or NaN part: not both are finite. -/
theorem nfin_inf (h : Inf32 x ∨ Inf32 y) : ¬ (F32.Fin32 x ∧ F32.Fin32 y) := fun h' =>
  h.elim (fun k => not_fin_inf k h'.1) (fun k => not_fin_inf k h'.2)

theorem nfin_nan (h : NaN32 x ∨ NaN32 y) : ¬ (F32.Fin32 x ∧ F32.Fin32 y) := fun h' =>
  h.elim (fun k => not_fin_nan k h'.1) (fun k => not_fin_nan k h'.2)

end Mathri.Complex.Asin
