/-
The rational kernel `a·P(s)/Q(s)` in binary32 with FMA, `s = a·a`, `P` and `Q` evaluated by
Horner's rule from `1` (`Mathri.Kernel.hornerF`), and its rounding error for every pair of
coefficient lists, on `0 ≤ a ≤ 16`:

    s = a·a,  P = fma(s, fma(s, …, p1), 1),  Q = fma(s, fma(s, …, q1), 1),  y = (a·P)/Q

The bound is `|y - a·P(a²)/Q(a²)| ≤ a·rA(a²) + rB(a²)` with `rA`, `rB` explicit real functions of
`S = a²` alone (`rat_spec`), as `Mathri.Kernel.oddPoly_spec` for the odd polynomial.
-/
module

public import Mathri.Sin.F32.OddPoly
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Kernel FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The kernel -/

/-- `a·P(s)/Q(s)` in binary32, `s = a·a`, `P`, `Q` by Horner's rule from `one`. -/
def ratF (one : Binary32) (ps qs : List Binary32) (a : Binary32) : Binary32 :=
  (a * hornerF (a * a) one ps) / hornerF (a * a) one qs

section
variable (ps qs : List ℝ) (S : ℝ)

/-- `P(S)`, `Q(S)` in exact arithmetic. -/
def ratP : ℝ := hornerR S 1 ps
def ratQ : ℝ := hornerR S 1 qs

/-- The bounds of `hornerF`'s errors on `P` and `Q`. -/
noncomputable def ratEP : ℝ := hornerE S (kEs S) 1 ps
noncomputable def ratEQ : ℝ := hornerE S (kEs S) 1 qs

/-- The least value of the rounded `Q`. -/
noncomputable def ratQm : ℝ := ratQ qs S - ratEQ qs S

/-- The error of `a·P`, per unit of `a`. -/
noncomputable def ratNA : ℝ := u * (|ratP ps S| + ratEP ps S) + ratEP ps S

/-- The part of the kernel's error proportional to `a`. -/
noncomputable def rA : ℝ :=
  (u * (|ratP ps S| + ratNA ps S) + ratNA ps S + |ratP ps S| * ratEQ qs S / ratQ qs S) /
    ratQm qs S

/-- The absolute part of the kernel's error. -/
noncomputable def rB : ℝ := η * (u + 1) / ratQm qs S + η

/-- No operation overflows, and `Q` stays above `1/2`, for `0 ≤ a ≤ 16`. -/
def rSafe : Prop :=
  hornerSafe S (kEs S) 1 ps ∧ hornerSafe S (kEs S) 1 qs ∧ 1 / 2 ≤ ratQm qs S ∧
    |ratP ps S| + ratNA ps S ≤ 2 ^ (100 : ℤ)

end

theorem ratEP_nonneg (ps : List ℝ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ ratEP ps S :=
  hornerE_nonneg S (kEs S) (by unfold kEs; positivity) 1 ps

theorem ratEQ_nonneg (qs : List ℝ) {S : ℝ} (hS : 0 ≤ S) : 0 ≤ ratEQ qs S :=
  hornerE_nonneg S (kEs S) (by unfold kEs; positivity) 1 qs

theorem rB_nonneg (qs : List ℝ) {S : ℝ} (h : 1 / 2 ≤ ratQm qs S) : 0 ≤ rB qs S := by
  unfold rB
  have : (0 : ℝ) < ratQm qs S := by linarith only [h]
  positivity

/-! ## Division -/

theorem div_fin32' {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

theorem div_err32' {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    |val (a / b) - val a / val b| ≤ u * |val a / val b| + η := by
  have h' : (Model.div (ExecFloat.Binary.toModel a)
      (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  have e : val (a / b) = Model.roundAt fmt (val a / val b) := by
    unfold val ExecFloat.Binary.toReal
    rw [ExecFloat.Binary.toModel_hDiv]
    exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'
  rw [e]; exact round_err _

/-- The quotient of approximations, against the quotient of the exact values. -/
theorem quot_err {n q A P Q EQ NA : ℝ} (h0 : 0 ≤ A) (hqpos : 0 < q) (hQ0 : 0 < Q)
    (hQm0 : 0 < Q - EQ) (hqlo : Q - EQ ≤ q) (hne : |n - A * P| ≤ A * NA + η)
    (eQ' : |q - Q| ≤ EQ) :
    |n / q - A * P / Q| ≤ (A * NA + η) / (Q - EQ) + A * |P| * EQ / ((Q - EQ) * Q) := by
  have e : n / q - A * P / Q = (n - A * P) / q - A * P * (q - Q) / (q * Q) := by
    field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hqpos]
    exact div_le_div₀ ((abs_nonneg _).trans hne) hne hQm0 hqlo
  · rw [abs_div, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_pos (mul_pos hqpos hQ0)]
    exact div_le_div₀ (by have := (abs_nonneg _).trans eQ'; positivity)
      (mul_le_mul_of_nonneg_left eQ' (by positivity))
      (mul_pos hQm0 hQ0) (mul_le_mul_of_nonneg_right hqlo hQ0.le)

/-! ## The error -/

set_option maxHeartbeats 1000000 in
/-- **The rational kernel's rounding error**, on `0 ≤ a ≤ 16`. -/
theorem rat_spec (one : Binary32) (ps qs : List Binary32) (h1 : Fin32 one) (hv1 : val one = 1)
    (hps : ∀ d ∈ ps, Fin32 d) (hqs : ∀ d ∈ qs, Fin32 d)
    (a : Binary32) (ha : Fin32 a) (h0 : 0 ≤ val a) (h16 : val a ≤ 16)
    (hsafe : rSafe (ps.map val) (qs.map val) (val a ^ 2)) :
    Fin32 (ratF one ps qs a) ∧
      |val (ratF one ps qs a) -
          val a * ratP (ps.map val) (val a ^ 2) / ratQ (qs.map val) (val a ^ 2)| ≤
        val a * rA (ps.map val) (qs.map val) (val a ^ 2) + rB (qs.map val) (val a ^ 2) := by
  obtain ⟨hsP, hsQ, hQm, hNb⟩ := hsafe
  set A := val a with hAd
  set S := A ^ 2 with hSd
  have hS0 : 0 ≤ S := by positivity
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hes0 : 0 ≤ kEs S := by unfold kEs; positivity
  -- `s = a·a`
  have hAA : A * A = S := by rw [hSd]; ring
  have hsfin : Fin32 (a * a) := mul_fin ha ha (by
    rw [hAA, abs_of_nonneg hS0, hSd]
    have : A ^ 2 ≤ 16 ^ 2 := pow_le_pow_left₀ h0 h16 2
    exact this.trans (by norm_num))
  have hs := mul_err hsfin
  rw [hAA, abs_of_nonneg hS0] at hs
  have hes : |val (a * a) - S| ≤ kEs S := by unfold kEs; exact hs
  -- `P`, `Q`
  have h1' : val one = 1 := hv1
  obtain ⟨fP, eP⟩ := horner_spec (a * a) S (kEs S) hsfin hes one ps h1 hps (by rw [h1']; exact hsP)
  obtain ⟨fQ, eQ⟩ := horner_spec (a * a) S (kEs S) hsfin hes one qs h1 hqs (by rw [h1']; exact hsQ)
  rw [h1'] at eP eQ
  have eP' : |val (hornerF (a * a) one ps) - ratP (ps.map val) S| ≤ ratEP (ps.map val) S := eP
  have eQ' : |val (hornerF (a * a) one qs) - ratQ (qs.map val) S| ≤ ratEQ (qs.map val) S := eQ
  unfold ratF
  generalize hornerF (a * a) one ps = p at fP eP' ⊢
  generalize hornerF (a * a) one qs = q at fQ eQ' ⊢
  unfold rA rB ratNA ratQm at *
  generalize ratP (ps.map val) S = P at *
  generalize ratQ (qs.map val) S = Q at *
  generalize ratEP (ps.map val) S = EP at *
  generalize ratEQ (qs.map val) S = EQ at *
  have hEP0 : 0 ≤ EP := (abs_nonneg _).trans eP'
  have hEQ0 : 0 ≤ EQ := (abs_nonneg _).trans eQ'
  have hQm0 : 0 < Q - EQ := by linarith only [hQm]
  have hQ0 : 0 < Q := by linarith only [hQm0, hEQ0]
  -- `n = a·p`
  have hpabs : |val p| ≤ |P| + EP := by
    have := abs_sub_abs_le_abs_sub (val p) P; linarith only [this, eP']
  set NA := u * (|P| + EP) + EP with hNAd
  have hNA0 : 0 ≤ NA := by positivity
  have hnz : |A * val p| ≤ 16 * (|P| + EP) := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul h16 hpabs (abs_nonneg _) (by norm_num)
  have hnfin : Fin32 (a * p) := mul_fin ha fP (by
    refine hnz.trans ?_
    have hk : 0 ≤ u * (|P| + EP) := by positivity
    have : |P| + EP ≤ 2 ^ (100 : ℤ) := by linarith only [hNb, hNAd, hk]
    calc 16 * (|P| + EP) ≤ 16 * 2 ^ (100 : ℤ) := by linarith only [this]
      _ ≤ 2 ^ (127 : ℤ) := by norm_num)
  have hn := mul_err hnfin
  set n := val (a * p) with hnd
  have hApP : |A * val p - A * P| ≤ A * EP := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left eP' h0
  have hApabs : |A * val p| ≤ A * (|P| + EP) := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left hpabs h0
  have hne : |n - A * P| ≤ A * NA + η := by
    have k := abs_sub_le n (A * val p) (A * P)
    have k2 := mul_le_mul_of_nonneg_left hApabs hu0
    rw [hNAd]
    nlinarith only [k, hn, hApP, k2]
  have hnabs : |n| ≤ A * (|P| + NA) + η := by
    have := abs_sub_abs_le_abs_sub n (A * P)
    rw [abs_mul, abs_of_nonneg h0] at this
    nlinarith only [this, hne]
  -- `q ≥ Q - EQ`
  have hq' := abs_le.1 eQ'
  have hqlo : Q - EQ ≤ val q := by linarith only [hq'.1]
  have hqpos : 0 < val q := lt_of_lt_of_le hQm0 hqlo
  -- `y = n/q`
  have hy_fin : Fin32 ((a * p) / q) := by
    refine Mathri.Sinh.div_fin32' hnfin fQ hqpos.ne' ?_
    rw [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
    have hq12 : (1 : ℝ) / 2 ≤ val q := hQm.trans hqlo
    have hn' : |n| ≤ 16 * 2 ^ (100 : ℤ) + 1 := by
      have : A * (|P| + NA) ≤ 16 * 2 ^ (100 : ℤ) :=
        mul_le_mul h16 hNb (by positivity) (by norm_num)
      have : η ≤ 1 := by rw [η_eq]; norm_num
      linarith only [hnabs, this, ‹A * (|P| + NA) ≤ 16 * 2 ^ (100 : ℤ)›]
    have : (16 * 2 ^ (100 : ℤ) + 1 : ℝ) ≤ 2 ^ (127 : ℤ) * (1 / 2) := by norm_num
    nlinarith only [hn', this, hq12]
  refine ⟨hy_fin, ?_⟩
  have hy := Mathri.Sinh.div_err32' fQ hy_fin
  rw [← hnd] at hy
  -- `|n/q - A·P/Q|`
  have hnq := quot_err h0 hqpos hQ0 hQm0 hqlo hne eQ'
  have hndq : |n / val q| ≤ (A * (|P| + NA) + η) / (Q - EQ) := by
    rw [abs_div, abs_of_pos hqpos]
    exact div_le_div₀ (by positivity) hnabs hQm0 hqlo
  calc |val ((a * p) / q) - A * P / Q|
      ≤ |val ((a * p) / q) - n / val q| + |n / val q - A * P / Q| := abs_sub_le _ _ _
    _ ≤ (u * ((A * (|P| + NA) + η) / (Q - EQ)) + η) +
          ((A * NA + η) / (Q - EQ) + A * |P| * EQ / ((Q - EQ) * Q)) := by
        refine add_le_add (hy.trans ?_) hnq
        have := mul_le_mul_of_nonneg_left hndq hu0
        linarith only [this]
    _ = A * ((u * (|P| + NA) + NA + |P| * EQ / Q) / (Q - EQ)) + (η * (u + 1) / (Q - EQ) + η) := by
        field_simp; ring

end Mathri.Sinh
