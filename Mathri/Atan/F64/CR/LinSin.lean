/-
The part shared by the accurate paths of binary64 `asin` and `acos` as a word program
(`gSinTh`): from the word of `w`, `A = |x|·F`, one call of `arc_sqrt` for `S ≈ √(F² - A²)`, the
arguments `(2S, 2A)` or `(2A, 2S)` of `θ` selected by `|x| < 1/√2`, and one call of `arc_theta`:
the 7 limbs of `arcSinTheta D w`, for words that meet `ArcPreSin`.
-/
module

public import Mathri.Atan.F64.CR.LinAtan
public import Mathri.Atan.F64.CR.LinSqrtFn

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `arcSinXY` by the selecting bit. -/
private theorem arcSinXY_sel (D : ArcAccData) (w : ℕ) :
    (arcSinXY D w).1 = (if decide (w % 2 ^ 63 < wISq2N) then 2 * arcSqrt D (arcA w) else 2 * arcA w) ∧
    (arcSinXY D w).2 = (if decide (w % 2 ^ 63 < wISq2N) then 2 * arcA w else 2 * arcSqrt D (arcA w)) := by
  unfold arcSinXY
  by_cases h : w % 2 ^ 63 < wISq2N
  · rw [Mathri.IR.Lin.ite_t h]; simp only [decide_eq_true h, ↓reduceIte, and_self]
  · rw [Mathri.IR.Lin.ite_f h]; simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, and_self]

/-- Under `ArcPreSin`, both `2S` and `2A` are below `2F`. -/
private theorem sin_two_lt {D : ArcAccData} {w : ℕ} (hP : ArcPreSin D w) :
    2 * arcSqrt D (arcA w) < 2 * aF ∧ 2 * arcA w < 2 * aF := by
  obtain ⟨hA, _, hX2, hYX⟩ := hP
  obtain ⟨h1, h2⟩ := arcSinXY_sel D w
  rw [h1] at hX2 hYX; rw [h2] at hYX
  constructor
  · split_ifs at hX2 hYX <;> omega
  · omega

private theorem arcA_pos (w : ℕ) : 0 < arcA w := by
  unfold arcA; exact Nat.mul_pos (by unfold arcM; omega) (by positivity)

/-- The shared part: the words of the context, the selecting bit, the sign and `θ`. -/
def gSinTh (D : ArcAccData) (xb : ℕ) : Gen ((ℕ × ℕ × ℕ) × ℕ × ℕ × List ℕ) := do
  let c ⇐ Gen.noted "Shared by asin and acos: A = |x|*F (F = 2^190), S = sqrt(F^2 - A^2)." gCst
  let d ⇐ gDec c xb
  let A ⇐ gA c d.2.1 d.2.2.2.1
  let S ⇐ gSqrt D A
  let S2 ⇐ Gen.noted
      "(X, Y) = (2S, 2A) if |x| < 1/sqrt 2, else (2A, 2S): X in [F, 2F), Y <= X." <|
      gAdd c S S
  let A2 ⇐ gAdd c A A
  let cW ⇐ Gen.emit (.const (ow wISq2N))
  let lt ⇐ Gen.emit (.ltu d.1 cW)
  let X ⇐ selLimbs lt (S2.take 6) (A2.take 6)
  let Y ⇐ selLimbs lt (A2.take 6) (S2.take 6)
  let th ⇐ gTheta D X Y
  return (c, lt, d.2.2.2.2, th)

theorem gSinTh_spec (ρ₀ : Env Γ₀) {D : ArcAccData} (hD : ArcLinOK D = true) {xb w : ℕ} (hw : w < 2 ^ 64)
    (hP : ArcPreSin D w) :
    Spec ρ₀ (gSinTh D xb) (fun vs => Has vs xb (ow w))
      (fun o vs => Cst vs o.1 ∧ Has vs o.2.1 (ow (if decide (w % 2 ^ 63 < wISq2N) then 1 else 0)) ∧
        Has vs o.2.2.1 (if arcS w then 1 else 0) ∧ LV vs o.2.2.2 7 (arcSinTheta D w)) := by
  unfold gSinTh
  obtain ⟨hS2, hA2⟩ := sin_two_lt hP
  obtain ⟨hXs, hYs⟩ := arcSinXY_sel D w
  obtain ⟨hA, hX1, hX2, hYX⟩ := hP
  rw [hXs] at hX1 hX2 hYX; rw [hYs] at hYX
  refine Spec.start fun vs0 hx => ?_
  refine Spec.gen_step (gCst_spec ρ₀) (fun _ _ => trivial) fun c vs1 e1 hc => ?_
  refine Spec.gen_step (gDec_spec ρ₀ (c := c) hw) (fun vs hv => ⟨hc.mono hv, hx.mono (by ext_tac)⟩)
    fun d vs2 e2 ⟨hix, hE, _, hm, hsg⟩ => ?_
  refine Spec.gen_step (gA_spec ρ₀ (c := c) (arcE_lt w))
    (fun vs hv => ⟨hc.mono (by ext_tac), hE.mono hv, hm.mono hv⟩) fun A vs3 e3 hAl => ?_
  rw [gA_val (lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) hA) (by norm_num [aF])) (by unfold arcM; omega)] at hAl
  refine Spec.gen_step (gSqrt_spec ρ₀ hD (arcA_pos w) hA) (fun vs hv => hAl.mono hv)
    fun S vs4 e4 hS => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hS.mono hv, hS.mono hv⟩) fun S2 vs5 e5 hS2l => ?_
  refine Spec.gen_step (gAdd_spec ρ₀ (c := c))
    (fun vs hv => ⟨hc.mono (by ext_tac), hAl.mono (by ext_tac), hAl.mono (by ext_tac)⟩)
    fun A2 vs6 e6 hA2l => ?_
  have hS6 := (hS2l.take 6 (by norm_num) (by rw [← two_mul]; exact lt_trans hS2 (by norm_num [aF]))).eq
    (two_mul _).symm
  have hA6 := (hA2l.take 6 (by norm_num) (by rw [← two_mul]; exact lt_trans hA2 (by norm_num [aF]))).eq
    (two_mul _).symm
  refine Spec.emit_step (w := ow wISq2N) (fun _ _ => rfl) fun cW vs7 e7 hcW => ?_
  refine Spec.emit_step (w := ow (if decide (w % 2 ^ 63 < wISq2N) then 1 else 0))
    (fun vs hv => by
      rw [sem_ltu (hix.mono (by ext_tac)) (hcW.mono hv), ow_ltu (by omega) (by norm_num)]
      (split_ifs <;> simp_all); omega) fun lt vs8 e8 hlt => ?_
  refine Spec.gen_step (gSel_spec ρ₀ (s := lt))
    (fun vs hv => ⟨hlt.mono hv, hS6.mono (by ext_tac), hA6.mono (by ext_tac)⟩) fun X vs9 e9 hX => ?_
  rw [sel01] at hX
  refine Spec.gen_step (gSel_spec ρ₀ (s := lt))
    (fun vs hv => ⟨hlt.mono (by ext_tac), hA6.mono (by ext_tac), hS6.mono (by ext_tac)⟩)
    fun Y vs10 e10 hY => ?_
  rw [sel01] at hY
  refine Spec.gen_step (gTheta_spec ρ₀ hD hX1 hX2 hYX) (fun vs hv => ⟨hX.mono (by ext_tac), hY.mono hv⟩)
    fun th vs11 e11 hth => ?_
  refine Spec.ret fun vs hv => ⟨hc.mono (by ext_tac), hlt.mono (by ext_tac), hsg.mono (by ext_tac), ?_⟩
  rw [arcSinTheta_eq, hXs, hYs]
  exact hth.mono hv

end Mathri.Atan
