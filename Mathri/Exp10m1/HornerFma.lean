/-
Horner's scheme on binary64 words with one FMA per step, in any rounding mode: the model
(`hornerFM`), its MathriIR (`hornerFIR`) and its error (`hornerFM_err`), within the same
`hornerE` as the FMA-free `hornerM` (one rounding per step instead of two).
-/
module

public import Mathri.Exp10m1.Horner

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Horner's scheme with FMA in the mode `m`: `c₀ + r·(c₁ + r·(… + r·cₙ))`, each step one
`fma`. -/
def hornerFM (m : Mode) (r : Binary64) : List Nat → Binary64
  | [] => f64w 0
  | [c] => f64w c
  | c :: d :: cs => fma64M m r (hornerFM m r (d :: cs)) (f64w c)

/-- The MathriIR of `hornerFM`. -/
def hornerFIR {Γ : List Ty} (r : Exp Γ .f64) : List Nat → Exp Γ .f64
  | [] => .f64 0
  | [c] => .f64 c
  | c :: d :: cs => .fma64 r (hornerFIR r (d :: cs)) (.f64 c)

theorem hornerFIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (r : Exp Γ .f64)
    (ρ : Env Γ) : ∀ cs : List Nat,
      (hornerFIR r cs).evalM m pool ρ = hornerFM m (r.evalM m pool ρ) cs
  | [] => rfl
  | [_] => rfl
  | c :: d :: cs => by
    simp only [hornerFIR, hornerFM, Exp.evalM, hornerFIR_evalM m pool r ρ (d :: cs)]

private theorem hU_eq : ((hU : ℚ) : ℝ) = 2 * u := by unfold hU u; push_cast; norm_num
private theorem hH_eq : ((hH : ℚ) : ℝ) = 2 * η := by
  unfold hH η; push_cast; norm_num

/-- **Horner's scheme with FMA in any mode**: as `Mathri.Exp10m1.hornerM_err`, with the same bound
`hornerE R cs`. -/
theorem hornerFM_err (m : Mode) {R : ℚ} (hR : 0 ≤ R) (hR2 : R ≤ 1 / 2) {r : Binary64}
    (hr : Fin64 r) (hrR : |val r| ≤ R) :
    ∀ {ws : List Nat} {cs : List ℚ}, List.Forall₂ (fun w c => decodes w c = true) ws cs →
      (∀ c ∈ cs, |c| ≤ 8) → cs ≠ [] →
      Fin64 (hornerFM m r ws) ∧ |val (hornerFM m r ws) - hornerR (val r) cs| ≤ hornerE R cs
  | [], [], _, _, hne => absurd rfl hne
  | [w], [c], .cons hwc .nil, _, _ => by
    obtain ⟨hf, hv⟩ := of_decodes hwc
    refine ⟨hf, ?_⟩
    simp only [hornerFM, hornerR, hornerE, hv, sub_self, abs_zero]; norm_num
  | w :: w' :: ws, c :: c' :: cs, .cons hwc (.cons hwc' hrest), hb, _ => by
    obtain ⟨hf0, hv0⟩ := of_decodes hwc
    have hb' : ∀ c ∈ c' :: cs, |c| ≤ 8 := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    obtain ⟨hfa, hea⟩ := hornerFM_err m hR hR2 hr hrR (ws := w' :: ws) (cs := c' :: cs)
      (.cons hwc' hrest) hb' (by simp)
    obtain ⟨hBq, hEq⟩ := hornerBE_le R hR hR2 (c' :: cs) hb'
    set a := hornerFM m r (w' :: ws) with had
    set A := hornerR (val r) (c' :: cs) with hAd
    set B : ℚ := hornerB R (c' :: cs) with hBd
    set e : ℚ := hornerE R (c' :: cs) with hed
    have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast hornerB_nonneg R hR (c' :: cs)
    have he0 : (0 : ℝ) ≤ e := by exact_mod_cast hornerE_nonneg R hR (c' :: cs)
    have hBq' : (B : ℝ) ≤ 16 := by exact_mod_cast hBq
    have hEq' : (e : ℝ) ≤ 1 := by exact_mod_cast hEq
    have hR' : ((R : ℚ) : ℝ) ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
    have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
    have hAB : |A| ≤ B := hornerR_le hR hrR (c' :: cs)
    have haA : |val a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub (val a) A
      linarith only [hea, hAB, this]
    have hc8 : |(c : ℝ)| ≤ 8 := by exact_mod_cast hb c (by simp)
    have hcv : |val (f64w w)| ≤ 8 := by rw [hv0]; exact hc8
    have hRB : (R : ℝ) * (B + e) ≤ 9 := by nlinarith
    obtain ⟨hfs, hes, -⟩ := rm_fma m hr hfa hf0 hrR haA hcv (A := R) (B := B + e) (C := 8)
      (by linarith only [hRB])
    refine ⟨hfs, ?_⟩
    rw [hv0] at hes
    set s := val (fma64M m r a (f64w w)) with hsd
    have hp1 : |val r * val a| ≤ R * (B + e) := by
      rw [abs_mul]; exact mul_le_mul hrR haA (abs_nonneg _) hR0
    have hp2 : |val r * val a - val r * A| ≤ R * e := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul hrR hea (abs_nonneg _) hR0
    have hsum : |val r * val a + c| ≤ |(c : ℝ)| + R * B + R * e := by
      have h3 : |val r * A| ≤ R * B := by
        rw [abs_mul]; exact mul_le_mul hrR hAB (abs_nonneg _) hR0
      have h4 : |val r * val a| ≤ |val r * A| + R * e := by
        have := abs_sub_abs_le_abs_sub (val r * val a) (val r * A)
        linarith only [this, hp2]
      calc |val r * val a + c| ≤ |val r * val a| + |(c : ℝ)| := abs_add_le _ _
        _ ≤ _ := by linarith only [h3, h4]
    have hU0 : (0 : ℝ) ≤ hU := by unfold hU; norm_num
    have hH0 : (0 : ℝ) ≤ hH := by unfold hH; norm_num
    have hp0 : (0 : ℝ) ≤ hU * (R * (B + e)) := by positivity
    have hes' : |s - (val r * val a + c)| ≤ hU * (|(c : ℝ)| + R * B + R * e) + hH := by
      rw [hU_eq, hH_eq]
      have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 * u by norm_num)
      linarith only [hes, this]
    have key : |s - ((c : ℝ) + val r * A)| ≤
        (((R * e + hU * (R * (B + e)) + hH) + hU * (|c| + R * B + (R * e + hU * (R * (B + e)) + hH))
          + hH : ℚ) : ℝ) := by
      push_cast
      have e1 : s - ((c : ℝ) + val r * A) =
          (s - (val r * val a + c)) + (val r * val a - val r * A) := by
        ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      have : (hU : ℝ) * (|(c : ℝ)| + R * B + R * e) ≤
          hU * (|(c : ℝ)| + R * B + (R * e + hU * (R * (B + e)) + hH)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp0, hH0]) hU0
      linarith only [hes', hp2, this, hp0, hH0]
    exact key

end Mathri.Exp10m1
