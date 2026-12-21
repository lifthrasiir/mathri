/-
The tail `c1l + z·Q(z)` of a double-double head with FMA (`tailF`: Horner's scheme with one `fma`
per step, `Mathri.Exp10m1.hornerFM`), and its bound, that of `Mathri.Erf.tail_spec` (an FMA step
errs less than a product and a sum): `tailF_spec`.
-/
module

public import Mathri.Erf.F64.Poly
public import Mathri.F64.Horner
public import Mathri.Exp10m1.HornerFma
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR
open Mathri.Exp10m1 (hornerM hornerR hornerB hornerE hornerR_le hornerBE_le hornerB_nonneg
  hornerE_nonneg hU hH hornerFM hornerFM_err)

set_option exponentiation.threshold 2000

/-! ## The tail -/

/-- The tail `c1l + z·Q(z)` in the mode `m`, one FMA. -/
noncomputable def tailF (m : Mode) (c1l z : Binary64) (qs : List ℕ) : Binary64 :=
  fma64M m z (hornerFM m z qs) c1l

/-- **The tail with FMA** keeps the promise of `Mathri.Erf.tail_spec`. -/
theorem tailF_spec : TailSpec tailF := by
  intro m R A hR hR2 c1l z ws qs fc fz hc hA hzR hws h8 hne
  obtain ⟨fq, eq⟩ := hornerFM_err m hR hR2 fz hzR hws h8 hne
  obtain ⟨hB16, hE1⟩ := hornerBE_le R hR hR2 qs h8
  have hRr : (R : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hR2; push_cast at this; exact this
  have hR0 : (0 : ℝ) ≤ R := by exact_mod_cast hR
  have hBq : |val (hornerFM m z ws)| ≤ tailBq R qs := by
    have h1 := hornerR_le hR hzR qs
    have h2 := abs_sub_abs_le_abs_sub (val (hornerFM m z ws)) (hornerR (val z) qs)
    unfold tailBq; push_cast; linarith only [h1, h2, eq]
  have hBq0 : (0 : ℝ) ≤ tailBq R qs := (abs_nonneg _).trans hBq
  have hBq17 : (tailBq R qs : ℝ) ≤ 17 := by
    unfold tailBq; push_cast
    have h1 : (hornerB R qs : ℝ) ≤ 16 := by exact_mod_cast hB16
    have h2 : (hornerE R qs : ℝ) ≤ 1 := by exact_mod_cast hE1
    linarith only [h1, h2]
  have hzq : |val z * val (hornerFM m z ws)| ≤ R * tailBq R qs := by
    rw [abs_mul]; exact mul_le_mul hzR hBq (abs_nonneg _) hR0
  have hRB : (R : ℝ) * tailBq R qs ≤ 9 := by
    have := mul_le_mul hRr hBq17 hBq0 (by norm_num); linarith only [this]
  have hRB0 : (0 : ℝ) ≤ R * tailBq R qs := mul_nonneg hR0 hBq0
  have hA' : (A : ℝ) ≤ 1 := by exact_mod_cast hA
  have hsum : |val z * val (hornerFM m z ws) + val c1l| ≤ A + R * tailBq R qs := by
    refine (abs_add_le _ _).trans ?_; linarith only [hzq, hc]
  obtain ⟨fr, er, -⟩ := rm_fma m fz fq fc hzR hBq hc
    (A := (R : ℝ)) (B := tailBq R qs) (C := A) (by
      have := mul_le_mul hRr hBq17 hBq0 (by norm_num); linarith only [this, hA'])
  have er' : |val (tailF m c1l z ws) - (val z * val (hornerFM m z ws) + val c1l)| ≤
      ddU * (A + R * tailBq R qs) + ddH := by
    unfold tailF; exact rnd_le' er hsum
  have hU0 : (0 : ℝ) ≤ ddU := by unfold ddU; positivity
  have hH0 : (0 : ℝ) ≤ ddH := by unfold ddH; positivity
  have hEt : (0 : ℝ) ≤ ddU * (R * tailBq R qs) + ddH := by positivity
  have hEr2 : (0 : ℝ) ≤ ddU * (A + R * tailBq R qs + (ddU * (R * tailBq R qs) + ddH)) + ddH :=
      by
    have : (0 : ℝ) ≤ A := (abs_nonneg _).trans hc
    positivity
  have hle : (ddU : ℝ) * (A + R * tailBq R qs) + ddH ≤
      ddU * (R * tailBq R qs) + ddH +
        (ddU * (A + R * tailBq R qs + (ddU * (R * tailBq R qs) + ddH)) + ddH) := by
    have : (0 : ℝ) ≤ A := (abs_nonneg _).trans hc
    nlinarith only [hU0, hH0, hRB0, hEt, this]
  refine ⟨fr, ?_, ?_⟩
  · have hq : |val z * val (hornerFM m z ws) - val z * hornerR (val z) qs| ≤ R * hornerE R qs :=
      by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hzR eq (abs_nonneg _) hR0
    have e1 : val (tailF m c1l z ws) - (val c1l + val z * hornerR (val z) qs) =
        (val (tailF m c1l z ws) - (val z * val (hornerFM m z ws) + val c1l)) +
          (val z * val (hornerFM m z ws) - val z * hornerR (val z) qs) := by ring
    rw [e1]
    unfold tailEr tailEr2 tailEt; push_cast
    have a1 := abs_add_le (val (tailF m c1l z ws) - (val z * val (hornerFM m z ws) + val c1l))
      (val z * val (hornerFM m z ws) - val z * hornerR (val z) qs)
    linarith only [a1, er', hq, hle]
  · have := abs_sub_abs_le_abs_sub (val (tailF m c1l z ws)) (val z * val (hornerFM m z ws) + val
    c1l)
    unfold tailBr tailEr2 tailEt; push_cast
    linarith only [hsum, er', this, hle]

end Mathri.Erf
