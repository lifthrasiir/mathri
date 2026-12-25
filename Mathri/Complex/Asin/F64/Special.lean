/-
The special values of the binary64 inverse sines and cosines, as programs: the real and the imaginary
part of `arcsin` and of `arccos` where a part of the argument is infinite or NaN. The hyperbolic
functions use the same with the parts exchanged.
-/
module

public import Mathri.Complex.Asin.Spec
public import Mathri.Complex.Sqrt.Sign64

@[expose] public section

namespace Mathri.Complex.Asin

open FloatLib.Floats Mathri.IR

/-- `Re arcsin(x + iy)`. -/
def sinSpE64 {Γ : List Ty} (A : Angles) (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (isInf64E x)
    (.ite (isFin64E y) (sgE64 x (.f64 A.a2)) (.ite (isInf64E y) (sgE64 x (.f64 A.a1)) (.sub64 y y)))
  (.ite (isInf64E y) (.ite (isFin64E x) (sgE64 x (.f64 0)) (.sub64 x x))
  (.ite (isZero64E x) x (.sub64 x y)))

/-- `Re arccos(x + iy)`. -/
def cosSpE64 {Γ : List Ty} (A : Angles) (x y : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (isInf64E x)
    (.ite (isFin64E y) (.ite (isNeg64E x) (.f64 A.a4) (.f64 0))
      (.ite (isInf64E y) (.ite (isNeg64E x) (.f64 A.a3) (.f64 A.a1)) (.sub64 y y)))
  (.ite (isInf64E y) (.ite (isFin64E x) (.f64 A.a2) (.sub64 x x))
  (.ite (isZero64E x) (.f64 A.a2) (.sub64 x y)))

/-- The imaginary parts: the infinity `m` where a part is infinite, else a NaN. -/
def imSpE64 {Γ : List Ty} (x y m : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.ite (isInf64E x) (.bconst true) (isInf64E y)) m (.sub64 x y)

/-- `±∞` with the sign of `y`. -/
def infSgE64 {Γ : List Ty} (y : Exp Γ .f64) : Exp Γ .f64 := sgE64 y (.f64 0x7ff0000000000000)

theorem infSgE64_eval {Γ : List Ty} (y : Exp Γ .f64) (ρ : Env Γ) :
    (infSgE64 y).eval ρ = sg64 (y.eval ρ) F64.inf64 := sgE64_eval y (.f64 0x7ff0000000000000) ρ

open Classical in
noncomputable def sinSp64 (A : Angles) (x y : Binary64) : Binary64 :=
  if Inf64 x then
    (if F64.Fin64 y then sg64 x (ang64 A.a2) else if Inf64 y then sg64 x (ang64 A.a1) else y - y)
  else if Inf64 y then (if F64.Fin64 x then sg64 x F64.zero64 else x - x)
  else if F64.Fin64 x ∧ F64.val x = 0 then x else x - y

open Classical in
noncomputable def cosSp64 (A : Angles) (x y : Binary64) : Binary64 :=
  if Inf64 x then
    (if F64.Fin64 y then (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then ang64 A.a4 else F64.zero64)
     else if Inf64 y then (if 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x then ang64 A.a3 else ang64 A.a1)
     else y - y)
  else if Inf64 y then (if F64.Fin64 x then ang64 A.a2 else x - x)
  else if F64.Fin64 x ∧ F64.val x = 0 then ang64 A.a2 else x - y

open Classical in
noncomputable def imSp64 (x y m : Binary64) : Binary64 :=
  if Inf64 x ∨ Inf64 y then m else x - y

open Classical in
theorem sinSpE64_eval {Γ : List Ty} (A : Angles) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (sinSpE64 A x y).eval ρ = sinSp64 A (x.eval ρ) (y.eval ρ) :=
  ite_ev (isInf64_ev x ρ) (ite_ev (isFin64E_iff ρ y) (sgE64_eval x (.f64 A.a2) ρ)
      (ite_ev (isInf64_ev y ρ) (sgE64_eval x (.f64 A.a1) ρ) rfl))
    (ite_ev (isInf64_ev y ρ) (ite_ev (isFin64E_iff ρ x) (sgE64_eval x (.f64 0) ρ) rfl)
      (ite_ev (isZero64E_iff ρ x) rfl rfl))

open Classical in
theorem cosSpE64_eval {Γ : List Ty} (A : Angles) (x y : Exp Γ .f64) (ρ : Env Γ) :
    (cosSpE64 A x y).eval ρ = cosSp64 A (x.eval ρ) (y.eval ρ) :=
  ite_ev (isInf64_ev x ρ) (ite_ev (isFin64E_iff ρ y) (ite_ev (isNeg64E_iff ρ x) rfl rfl)
      (ite_ev (isInf64_ev y ρ) (ite_ev (isNeg64E_iff ρ x) rfl rfl) rfl))
    (ite_ev (isInf64_ev y ρ) (ite_ev (isFin64E_iff ρ x) rfl rfl)
      (ite_ev (isZero64E_iff ρ x) rfl rfl))

theorem anyInf_iff64 {Γ : List Ty} (x y : Exp Γ .f64) (ρ : Env Γ) :
    (Exp.ite (isInf64E x) (.bconst true) (isInf64E y)).eval ρ = true ↔
      Inf64 (x.eval ρ) ∨ Inf64 (y.eval ρ) := by
  have h1 := isInf64_ev x ρ
  have h2 := isInf64_ev y ρ
  by_cases k : (isInf64E x).eval ρ = true
  · rw [ite_t k]; exact ⟨fun _ => .inl (h1.1 k), fun _ => rfl⟩
  · rw [ite_f k]
    exact ⟨fun k' => .inr (h2.1 k'), fun k' => h2.2 (k'.resolve_left (fun q => k (h1.2 q)))⟩

open Classical in
theorem imSpE64_eval {Γ : List Ty} (x y m : Exp Γ .f64) (ρ : Env Γ) :
    (imSpE64 x y m).eval ρ = imSp64 (x.eval ρ) (y.eval ρ) (m.eval ρ) :=
  ite_ev (anyInf_iff64 x y ρ) rfl rfl

/-! ## The tables -/

variable {A : Angles} {x y m : Binary64}

theorem imSp64_inf (h : Inf64 x ∨ Inf64 y) : imSp64 x y m = m := ite_eq_left h

theorem imSp64_nan (hx : ¬ Inf64 x) (hy : ¬ Inf64 y) (h : NaN64 x ∨ NaN64 y) : NaN64 (imSp64 x y m) := by
  unfold imSp64; rw [ite_eq_right (not_or.2 ⟨hx, hy⟩)]; exact nan_sub64' h

theorem sinSp64_zero (hx : F64.Fin64 x) (h0 : F64.val x = 0) (hy : NaN64 y) : sinSp64 A x y = x := by
  unfold sinSp64
  rw [ite_eq_right (not_inf_fin64 hx), ite_eq_right (not_inf_nan64 hy), ite_eq_left ⟨hx, h0⟩]

theorem sinSp64_inf_fin (hx : Inf64 x) (hy : F64.Fin64 y) : sinSp64 A x y = sg64 x (ang64 A.a2) := by
  unfold sinSp64; rw [ite_eq_left hx, ite_eq_left hy]

theorem sinSp64_inf_inf (hx : Inf64 x) (hy : Inf64 y) : sinSp64 A x y = sg64 x (ang64 A.a1) := by
  unfold sinSp64; rw [ite_eq_left hx, ite_eq_right (inf64_not_fin hy), ite_eq_left hy]

theorem sinSp64_fin_inf (hx : F64.Fin64 x) (hy : Inf64 y) : sinSp64 A x y = sg64 x F64.zero64 := by
  unfold sinSp64; rw [ite_eq_right (not_inf_fin64 hx), ite_eq_left hy, ite_eq_left hx]

theorem sinSp64_mix (h : Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y) : NaN64 (sinSp64 A x y) := by
  unfold sinSp64
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right (not_fin_nan64 h2), ite_eq_right (not_inf_nan64 h2)]
    exact nan_sub64' (.inl h2)
  · rw [ite_eq_right (not_inf_nan64 h1), ite_eq_left h2, ite_eq_right (not_fin_nan64 h1)]
    exact nan_sub64' (.inl h1)

theorem sinSp64_nan (hx : ¬ Inf64 x) (hy : ¬ Inf64 y) (h0 : ¬ (F64.Fin64 x ∧ F64.val x = 0))
    (h : NaN64 x ∨ NaN64 y) : NaN64 (sinSp64 A x y) := by
  unfold sinSp64
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right h0]; exact nan_sub64' h

private theorem ip : Inf64 F64.inf64 := .inl rfl
private theorem im : Inf64 F64.ninf64 := .inr rfl
private theorem pinf_word : ¬ 2 ^ 63 ≤ ExecFloat.Binary.toNatBits F64.inf64 := by decide
private theorem ninf_word : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits F64.ninf64 := by decide

theorem cosSp64_inf_fin (hy : F64.Fin64 y) :
    cosSp64 A F64.inf64 y = F64.zero64 ∧ cosSp64 A F64.ninf64 y = ang64 A.a4 := by
  unfold cosSp64
  constructor
  · rw [ite_eq_left ip, ite_eq_left hy, ite_eq_right pinf_word]
  · rw [ite_eq_left im, ite_eq_left hy, ite_eq_left ninf_word]

theorem cosSp64_inf_inf (hy : Inf64 y) :
    cosSp64 A F64.inf64 y = ang64 A.a1 ∧ cosSp64 A F64.ninf64 y = ang64 A.a3 := by
  unfold cosSp64
  constructor
  · rw [ite_eq_left ip, ite_eq_right (inf64_not_fin hy), ite_eq_left hy,
      ite_eq_right pinf_word]
  · rw [ite_eq_left im, ite_eq_right (inf64_not_fin hy), ite_eq_left hy,
      ite_eq_left ninf_word]

theorem cosSp64_fin_inf (hx : F64.Fin64 x) (hy : Inf64 y) : cosSp64 A x y = ang64 A.a2 := by
  unfold cosSp64; rw [ite_eq_right (not_inf_fin64 hx), ite_eq_left hy, ite_eq_left hx]

theorem cosSp64_mix (h : Inf64 x ∧ NaN64 y ∨ NaN64 x ∧ Inf64 y) : NaN64 (cosSp64 A x y) := by
  unfold cosSp64
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, ite_eq_right (not_fin_nan64 h2), ite_eq_right (not_inf_nan64 h2)]
    exact nan_sub64' (.inl h2)
  · rw [ite_eq_right (not_inf_nan64 h1), ite_eq_left h2, ite_eq_right (not_fin_nan64 h1)]
    exact nan_sub64' (.inl h1)

theorem cosSp64_zero (hx : F64.Fin64 x) (h0 : F64.val x = 0) (hy : NaN64 y) :
    cosSp64 A x y = ang64 A.a2 := by
  unfold cosSp64
  rw [ite_eq_right (not_inf_fin64 hx), ite_eq_right (not_inf_nan64 hy), ite_eq_left ⟨hx, h0⟩]

theorem cosSp64_nan (hx : ¬ Inf64 x) (hy : ¬ Inf64 y) (h0 : ¬ (F64.Fin64 x ∧ F64.val x = 0))
    (h : NaN64 x ∨ NaN64 y) : NaN64 (cosSp64 A x y) := by
  unfold cosSp64
  rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right h0]; exact nan_sub64' h

/-- An infinite or NaN part: not both are finite. -/
theorem nfin_inf64 (h : Inf64 x ∨ Inf64 y) : ¬ (F64.Fin64 x ∧ F64.Fin64 y) := fun h' =>
  h.elim (fun k => inf64_not_fin k h'.1) (fun k => inf64_not_fin k h'.2)

theorem nfin_nan64 (h : NaN64 x ∨ NaN64 y) : ¬ (F64.Fin64 x ∧ F64.Fin64 y) := fun h' =>
  h.elim (fun k => not_fin_nan64 k h'.1) (fun k => not_fin_nan64 k h'.2)

end Mathri.Complex.Asin
