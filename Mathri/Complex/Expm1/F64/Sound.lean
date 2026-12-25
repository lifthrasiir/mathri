/-
`cm1Fn` (`Mathri.Complex.Expm1.F64.Core`) keeps the promise `Cm1Spec64` at `5/2·κ + 49/10` ulp of the
modulus, for real functions and an angle that satisfy `Par`; `κ·2^-53` is the relative error of the
computed cosine and sine.
-/
module

public import Mathri.Complex.Expm1.F64.Core
public import Mathri.Complex.Expm1.F64.Real
import Mathri.Complex.Expm1.F64.Big
import Mathri.Complex.Sinh.F64.Last
import Mathri.Complex.Sinh.Special
import Mathri.F64.Exact
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Complex.Expm1

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)

/-- `w` is `v` rounded, or `+∞` where `v` is beyond binary64. -/
def Rn (w : Binary64) (v : ℝ) : Prop :=
  (Fin64 w ∧ Rnd (val w) v) ∨ (w = F64.inf64 ∧ F64.max64 < v)

/-- `C` and `S` are the cosine and the sine of `θ`, relatively within `κ·2^-53`. -/
structure Ang (C S : Binary64) (θ κ : ℝ) : Prop where
  fC : Fin64 C
  eC : |val C - Real.cos θ| ≤ κ * uu * |Real.cos θ|
  c0 : Real.cos θ ≠ 0
  fS : Fin64 S
  eS : |val S - Real.sin θ| ≤ κ * uu * |Real.sin θ| + hh
  s0 : val S ≠ 0
  sS : val S < 0 ↔ Real.sin θ < 0

/-- What the program asks of `B^x` (`e`), `B^x - 1` (`m`), the angle and the word of `x₀`. -/
structure Par (e m : Fn1D) (ang : Exp [.f64, .f64] (.tup [.f64, .f64])) (w : ℕ) (L κ x0 : ℝ) :
    Prop where
  κ1 : 1 ≤ κ
  κ5 : κ ≤ 5
  hE : ∀ x, Fin64 x → Rn (e.run x) (Real.exp (val x * L))
  hM : ∀ x, Fin64 x → Rn (m.run x) (Real.exp (val x * L) - 1)
  mz : ∀ x, Fin64 x → val x = 0 → m.run x = x
  mi : m.run F64.inf64 = F64.inf64 ∧ m.run F64.ninf64 = mone64
  mn : ∀ x, NaN64 x → NaN64 (m.run x)
  hw : Fin64 (F64.d64 w) ∧ val (F64.d64 w) = x0
  small : ∀ t, t ≤ x0 → Real.exp (t * L) ≤ 2 ^ 1010
  big : ∀ t, x0 < t → 1 ≤ t ∧ 2 ^ 800 ≤ Real.exp (t * L)
  ang : ∀ x y, Fin64 y → val y ≠ 0 → Ang (cosA ang x y) (sinA ang x y) (val y * L) κ

/-! ## For the instances -/

theorem max_lt : F64.max64 + 1 < 2 ^ 1024 := by
  rw [F64.max64_def]
  have h : (1 : ℝ) < 2 ^ 971 := one_lt_pow₀ (by norm_num) (by norm_num)
  generalize (2 : ℝ) ^ 971 = a at h ⊢
  generalize (2 : ℝ) ^ 1024 = b
  linarith only [h]

/-- From the end of the range of `B^x` up. -/
theorem max_lt_exp {a : ℝ} (h : 1024 * Real.log 2 ≤ a) : F64.max64 + 1 < Real.exp a := by
  refine max_lt.trans_le (le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h))
  have h1 : (1024 : ℝ) * Real.log 2 = Real.log (2 ^ 1024) := by
    rw [Real.log_pow]; norm_cast
  rw [h1, Real.exp_log (by positivity)]

theorem word_nat (w n : ℕ) (h : F64.decodes w n = true) :
    Fin64 (F64.d64 w) ∧ val (F64.d64 w) = n := by
  obtain ⟨h1, h2⟩ := F64.of_decodes h
  exact ⟨h1, by rw [F64.d64, h2]; exact_mod_cast rfl⟩

/-! ## Operations -/

/-- A bound of the finite `B^x`, opaque. -/
private irreducible_def P0 : ℝ := 2 ^ 1010

private theorem p1010 : P0 ≤ F64.max64 ∧ 1 ≤ P0 ∧ (2 : ℝ) ^ (1023 : ℤ) = 8192 * P0 := by
  rw [P0_def]
  have h : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
  refine ⟨?_, one_le_pow₀ (by norm_num), ?_⟩
  · rw [F64.max64_def, show (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 by rw [← pow_add],
      show (2 : ℝ) ^ 1010 = 2 ^ 971 * 2 ^ 39 by rw [← pow_add]]
    generalize (2 : ℝ) ^ 971 = m at h ⊢
    norm_num; linarith only [h]
  · rw [show (1023 : ℤ) = ((1010 + 13 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add]
    generalize (2 : ℝ) ^ 1010 = m
    norm_num; ring

private theorem Rnd.le {w t B : ℝ} (h : Rnd w t) (ht : |t| ≤ B) (hB : 1 ≤ B) : |w| ≤ 2 * B := by
  unfold Rnd at h
  have h1 := abs_sub_abs_le_abs_sub w t
  have h2 := hh_le
  norm_num at h2
  rw [uu_eq] at h
  linarith only [h, h1, h2, ht, hB]

private theorem mul_op {a b : Binary64} {A B : ℝ} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (h : A * B ≤ 8192 * P0) :
    Fin64 (a * b) ∧ Rnd (val (a * b)) (val a * val b) := by
  have f := F64.mul_fin fa fb (by
    rw [p1010.2.2, abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans h)
  exact ⟨f, F64.mul_val f ▸ rnd_roundAt _⟩

private theorem sub_op {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a| + |val b| ≤ 8192 * P0) :
    Fin64 (a - b) ∧ Rnd (val (a - b)) (val a - val b) := by
  have f := F64.sub_fin fa fb (by rw [p1010.2.2]; exact (abs_sub _ _).trans h)
  exact ⟨f, F64.sub_val f ▸ rnd_roundAt _⟩

private theorem one_spec : Fin64 one64 ∧ val one64 = 1 := by
  obtain ⟨h1, h2⟩ := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨h1, h2.trans (by norm_num)⟩

private theorem half_spec : Fin64 half64 ∧ val half64 = 1 / 2 := by
  obtain ⟨h1, h2⟩ := F64.of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  exact ⟨h1, h2.trans (by norm_num)⟩

/-! ## The exact parts -/

private theorem parts (a θ : ℝ) :
    (Complex.exp ⟨a, θ⟩ - 1).re = Real.exp a * Real.cos θ - 1 ∧
      (Complex.exp ⟨a, θ⟩ - 1).im = Real.exp a * Real.sin θ := by
  rw [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im]
  simp

private theorem norm_sq (a θ : ℝ) : ‖Complex.exp ⟨a, θ⟩ - 1‖ * ‖Complex.exp ⟨a, θ⟩ - 1‖ =
    (Real.exp a - 1) * (Real.exp a - 1) + 2 * (1 + (Real.exp a - 1)) * (1 - Real.cos θ) := by
  obtain ⟨h1, h2⟩ := parts a θ
  rw [← sq, Complex.sq_norm, Complex.normSq_apply, h1, h2]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination Real.exp a ^ 2 * this

/-- `|X - 1| ≤ ‖v‖`. -/
private theorem norm_ge (a θ : ℝ) : |Real.exp a - 1| ≤ ‖Complex.exp ⟨a, θ⟩ - 1‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [sq, sq, norm_sq]
  have := mul_nonneg (Real.exp_pos a).le (sub_nonneg.2 (Real.cos_le_one θ))
  linarith only [this]

section

variable {e m : Fn1D} {ang : Exp [.f64, .f64] (.tup [.f64, .f64])} {w : ℕ} {L κ x0 : ℝ}

private theorem kappa (hP : Par e m ang w L κ x0) : uu ≤ κ * uu ∧ κ * uu ≤ 5 * uu := by
  have hu : 0 ≤ uu := by unfold uu; positivity
  have h := mul_le_mul_of_nonneg_right hP.κ1 hu
  exact ⟨by linarith only [h], mul_le_mul_of_nonneg_right hP.κ5 hu⟩

/-- The sign of the computed cosine, and the sizes of both. -/
private theorem ang_facts {C S : Binary64} {θ : ℝ} (hP : Par e m ang w L κ x0) (h : Ang C S θ κ) :
    (C < F64.zero64 ↔ Real.cos θ < 0) ∧ (val C < 0 ↔ Real.cos θ < 0) ∧ val C ≠ 0 ∧ |val C| ≤ 2 ∧
      |val S| ≤ 2 := by
  obtain ⟨-, k5⟩ := kappa hP
  have hs := sign_rel (k := κ * uu) (by rw [uu_eq] at k5 ⊢; linarith only [k5]) h.eC h.c0
  have h1 := mul_le_mul k5 (Real.abs_cos_le_one θ) (abs_nonneg _) (by rw [uu_eq]; norm_num)
  have h2 := mul_le_mul k5 (Real.abs_sin_le_one θ) (abs_nonneg _) (by rw [uu_eq]; norm_num)
  have h3 := abs_sub_abs_le_abs_sub (val C) (Real.cos θ)
  have h4 := abs_sub_abs_le_abs_sub (val S) (Real.sin θ)
  have h5 := hh_le
  norm_num at h5
  have h6 := h.eC
  have h7 := h.eS
  rw [uu_eq] at h1 h2 h6 h7
  refine ⟨?_, hs.2, hs.1, ?_, ?_⟩
  · rw [F64.lt_iff h.fC F64.zero64_spec.1, F64.zero64_spec.2]; exact hs.2
  · linarith only [h1, h3, h6, Real.abs_cos_le_one θ]
  · linarith only [h2, h4, h5, h7, Real.abs_sin_le_one θ]

/-- `x ≤ x₀`: `B^x` and `B^x - 1` are finite. -/
private theorem small_fin (hP : Par e m ang w L κ x0) {x : Binary64} (hx : Fin64 x)
    (h : val x ≤ x0) :
    (Fin64 (e.run x) ∧ Rnd (val (e.run x)) (Real.exp (val x * L)) ∧ |val (e.run x)| ≤ 2 * P0) ∧
    (Fin64 (m.run x) ∧ Rnd (val (m.run x)) (Real.exp (val x * L) - 1) ∧
      |val (m.run x)| ≤ 2 * P0) := by
  have h1 := hP.small _ h
  rw [← P0_def] at h1
  have h0 := Real.exp_pos (val x * L)
  obtain ⟨h2, h3, -⟩ := p1010
  have hE := hP.hE x hx
  have hM := hP.hM x hx
  generalize Real.exp (val x * L) = X at *
  constructor
  · rcases hE with ⟨f, r⟩ | ⟨-, r⟩
    · exact ⟨f, r, r.le (by rw [abs_of_pos h0]; exact h1) h3⟩
    · exact absurd r (not_lt.2 (h1.trans h2))
  · rcases hM with ⟨f, r⟩ | ⟨-, r⟩
    · exact ⟨f, r, r.le (abs_le.2 ⟨by linarith only [h0, h3], by linarith only [h1]⟩) h3⟩
    · exact absurd r (not_lt.2 (by linarith only [h1, h2]))

/-- The imaginary part, `x ≤ x₀`. -/
private theorem small_im (hP : Par e m ang w L κ x0) {E S : Binary64} {a θ : ℝ} (fE : Fin64 E)
    (rE : Rnd (val E) (Real.exp a)) (bE : |val E| ≤ 2 * P0) (fS : Fin64 S) (bS : |val S| ≤ 2)
    (eS : |val S - Real.sin θ| ≤ κ * uu * |Real.sin θ| + hh) :
    Within64 (E * S) (Real.exp a * Real.sin θ)
      ((5 / 2 * κ + 49 / 10) * F64.ulp ‖Complex.exp ⟨a, θ⟩ - 1‖) := by
  obtain ⟨k1, k5⟩ := kappa hP
  obtain ⟨-, h3, -⟩ := p1010
  obtain ⟨f, r⟩ := mul_op fE fS bE bS (by linarith only [h3])
  refine .inl ⟨f, ?_⟩
  have h := prod_rnd' k1 k5 rE eS (Real.abs_sin_le_one θ) r
  have hN := norm_nonneg (Complex.exp ⟨a, θ⟩ - 1)
  have h1 : |Real.exp a * Real.sin θ| ≤ ‖Complex.exp ⟨a, θ⟩ - 1‖ := by
    rw [← (parts a θ).2]; exact Complex.abs_im_le_norm _
  have h2 := (abs_le.1 (norm_ge a θ)).2
  rw [abs_of_pos (Real.exp_pos a)] at h
  generalize ‖Complex.exp ⟨a, θ⟩ - 1‖ = N at *
  have hκ := hP.κ1
  have hu : 0 < uu := by unfold uu; positivity
  refine to_ulp (g := κ + 202 / 100) (B := 304 / 100) hN (by norm_num) (h.trans ?_)
    (by linarith only [hκ]) (by linarith only [hκ])
  have h4 := mul_le_mul_of_nonneg_left h1 (add_nonneg (hu.le.trans k1) (by positivity) : 0 ≤ κ * uu + 201 / 100 * uu)
  have h5 := mul_le_mul_of_nonneg_left (show Real.exp a ≤ N + 1 by linarith only [h2]) hh_pos.le
  have h6 : hh * N ≤ uu / 200 * N :=
    mul_le_mul_of_nonneg_right (hh_le.trans (by rw [uu_eq]; norm_num)) hN
  have h7 := hh_pos
  have h8 := mul_nonneg hu.le hN
  generalize uu = v at h4 h6 h8 ⊢
  linarith only [h4, h5, h6, h7, h8]

/-- The real part, `x ≤ x₀`, by the first form. -/
private theorem small_re1 (hP : Par e m ang w L κ x0) {M C S : Binary64} {a θ : ℝ} (fM : Fin64 M)
    (rM : Rnd (val M) (Real.exp a - 1)) (bM : |val M| ≤ 2 * P0) (h : Ang C S θ κ)
    (hc : 0 ≤ Real.cos θ) :
    Within64 (M * C - S * S / (one64 + C)) (Real.exp a * Real.cos θ - 1)
      ((5 / 2 * κ + 49 / 10) * F64.ulp ‖Complex.exp ⟨a, θ⟩ - 1‖) := by
  obtain ⟨k1, k5⟩ := kappa hP
  obtain ⟨-, h3, -⟩ := p1010
  obtain ⟨-, sC, -, bC, bS⟩ := ang_facts hP h
  have hC0 : 0 ≤ val C := not_lt.1 (fun h' => not_lt.2 hc (sC.1 h'))
  obtain ⟨fA, rA⟩ := mul_op fM h.fC bM bC (by linarith only [h3])
  obtain ⟨fQ, rQ⟩ := mul_op h.fS h.fS bS bS (by linarith only [h3])
  obtain ⟨fW, vW⟩ := F64.add_ok one_spec.1 h.fC (by
    rw [one_spec.2]
    exact (abs_add_le _ _).trans (by rw [abs_one]; norm_num; linarith only [bC]))
  have rW : Rnd (val (one64 + C)) (1 + val C) := by
    rw [vW, one_spec.2]; exact rnd_roundAt _
  have hW : 1 / 2 ≤ val (one64 + C) := by
    have h1 := rW
    unfold Rnd at h1
    have h2 := hh_le
    norm_num at h2
    rw [abs_of_nonneg (a := 1 + val C) (by linarith only [hC0]), uu_eq] at h1
    linarith only [(abs_le.1 h1).1, h2, hC0]
  have hW0 : 0 < val (one64 + C) := by linarith only [hW]
  have bA : |val (M * C)| ≤ 2 * (4 * P0) := rA.le (by
    rw [abs_mul]
    refine (mul_le_mul bM bC (abs_nonneg _) (by linarith only [h3])).trans (le_of_eq (by ring)))
    (by linarith only [h3])
  have bQ : |val (S * S)| ≤ 2 * 4 := rQ.le (by
    rw [abs_mul]
    exact (mul_le_mul bS bS (abs_nonneg _) (by norm_num)).trans (by norm_num)) (by norm_num)
  have bQW : |val (S * S) / val (one64 + C)| ≤ 16 := by
    rw [abs_div, abs_of_pos hW0, div_le_iff₀ hW0]; linarith only [bQ, hW]
  obtain ⟨fD, vD⟩ := F64.div_ok fQ fW hW0.ne' (bQW.trans (by norm_num))
  have rD : Rnd (val (S * S / (one64 + C))) (val (S * S) / val (one64 + C)) := by
    rw [vD]; exact rnd_roundAt _
  have bD := rD.le bQW (by norm_num)
  obtain ⟨fR, rR⟩ := sub_op fA fD (by linarith only [bA, bD, h3])
  refine .inl ⟨fR, ?_⟩
  have hcs : Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = 1 := by
    have := Real.sin_sq_add_cos_sq θ; rwa [sq, sq] at this
  have key := first_form k1 k5 hc hcs rM h.eC h.eS rA rQ rW (fun _ => rD) rR
  have er : (Real.exp a - 1) * Real.cos θ - (1 - Real.cos θ) = Real.exp a * Real.cos θ - 1 := by ring
  have hr : |(Real.exp a - 1) * Real.cos θ - (1 - Real.cos θ)| ≤ ‖Complex.exp ⟨a, θ⟩ - 1‖ := by
    rw [er, ← (parts a θ).1]; exact Complex.abs_re_le_norm _
  rw [← er]
  exact first_ulp hP.κ1 hP.κ5 hc (Real.cos_le_one θ) (norm_nonneg _) (norm_ge a θ) (norm_sq a θ) hr key

/-- The real part, `x ≤ x₀`, by the second form. -/
private theorem small_re2 (hP : Par e m ang w L κ x0) {E C S : Binary64} {a θ : ℝ} (fE : Fin64 E)
    (rE : Rnd (val E) (Real.exp a)) (bE : |val E| ≤ 2 * P0) (h : Ang C S θ κ)
    (hc : Real.cos θ < 0) :
    Within64 (E * C - one64) (Real.exp a * Real.cos θ - 1)
      ((5 / 2 * κ + 49 / 10) * F64.ulp ‖Complex.exp ⟨a, θ⟩ - 1‖) := by
  obtain ⟨k1, k5⟩ := kappa hP
  obtain ⟨-, h3, -⟩ := p1010
  obtain ⟨-, -, -, bC, -⟩ := ang_facts hP h
  obtain ⟨fA, rA⟩ := mul_op fE h.fC bE bC (by linarith only [h3])
  have bA : |val (E * C)| ≤ 2 * (4 * P0) := rA.le (by
    rw [abs_mul]
    refine (mul_le_mul bE bC (abs_nonneg _) (by linarith only [h3])).trans (le_of_eq (by ring)))
    (by linarith only [h3])
  obtain ⟨fR, rR⟩ := sub_op fA one_spec.1 (by
    rw [one_spec.2, abs_one]; linarith only [bA, h3])
  rw [one_spec.2] at rR
  refine .inl ⟨fR, ?_⟩
  have hr : |Real.exp a * Real.cos θ - 1| ≤ ‖Complex.exp ⟨a, θ⟩ - 1‖ := by
    rw [← (parts a θ).1]; exact Complex.abs_re_le_norm _
  have key := second_form k1 k5 (Real.exp_pos a).le hc.le (Real.neg_one_le_cos θ) hr rE h.eC rA rR
  have hκ := hP.κ1
  exact to_ulp (g := κ + 303 / 100) (B := 0) (norm_nonneg _) le_rfl
    (key.trans (le_of_eq (by ring))) (by linarith only [hκ]) (by linarith only [hκ])

/-- `x > x₀`: `H = B^(x/2)`. -/
private theorem big_H (hP : Par e m ang w L κ x0) {x : Binary64} (hx : Fin64 x) (h : x0 < val x) :
    ∃ q : ℝ, q * q = Real.exp (val x * L) ∧ 2 ^ 400 ≤ q ∧
      ((Fin64 (e.run (x * half64)) ∧ |val (e.run (x * half64)) - q| ≤ uu * q + hh) ∨
        (e.run (x * half64) = F64.inf64 ∧ 2 ^ 1023 ≤ q)) := by
  obtain ⟨h1, h2⟩ := hP.big _ h
  have g : F64.OnGrid (val x * val half64) := by
    rw [half_spec.2, show val x * (1 / 2) = val x / 2 by ring]
    refine F64.onGrid_half (F64.onGrid_val hx) (le_trans ?_ (h1.trans (le_abs_self _)))
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have f : Fin64 (x * half64) := by
    refine F64.mul_fin hx half_spec.1 ?_
    have h3 := (val_lt_1024 hx).le
    rw [show (1024 : ℤ) = 1023 + 1 by norm_num, zpow_add₀ (by norm_num), zpow_one] at h3
    rw [half_spec.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [h3]
  have v : val (x * half64) = val x / 2 := by
    rw [F64.mul_exact f g, half_spec.2]; ring
  have e2 : Real.exp (val x / 2 * L) * Real.exp (val x / 2 * L) = Real.exp (val x * L) := by
    rw [← Real.exp_add]; congr 1; ring
  have h0 := Real.exp_pos (val x / 2 * L)
  refine ⟨Real.exp (val x / 2 * L), e2, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ h0.le
    rw [sq (Real.exp _), e2, ← pow_mul]; exact h2
  · have := hP.hE _ f
    rw [v] at this
    rcases this with ⟨f', r⟩ | ⟨i, r⟩
    · refine .inl ⟨f', ?_⟩
      unfold Rnd at r; rwa [abs_of_pos h0] at r
    · refine .inr ⟨i, le_trans ?_ r.le⟩
      rw [F64.max64_def, show (2 : ℝ) ^ 1024 = 2 ^ 971 * 2 ^ 53 by rw [← pow_add],
        show (2 : ℝ) ^ 1023 = 2 ^ 971 * 2 ^ 52 by rw [← pow_add]]
      have h : (1 : ℝ) ≤ 2 ^ 971 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 971 = m at h ⊢
      norm_num; linarith only [h]

/-- The real axis. -/
private theorem axis (hP : Par e m ang w L κ x0) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y)
    (h0 : val y = 0) : NClose64 (m.run x, y) (Complex.exp ⟨val x * L, val y * L⟩ - 1)
      (5 / 2 * κ + 49 / 10) := by
  obtain ⟨p1, p2⟩ := parts (val x * L) (val y * L)
  have h1 := norm_ge (val x * L) (val y * L)
  have hκ := hP.κ1
  have hU := mul_nonneg (by linarith only [hκ] : 0 ≤ 5 / 2 * κ + 49 / 10)
    (ulp64_nonneg ‖Complex.exp ⟨val x * L, val y * L⟩ - 1‖)
  unfold NClose64
  rw [p1, p2]
  rw [h0, zero_mul] at h1 hU ⊢
  rw [Real.cos_zero, Real.sin_zero, mul_zero, mul_one]
  constructor
  · rcases hP.hM x hx with ⟨f, r⟩ | ⟨i, r⟩
    · refine .inl ⟨f, to_ulp (g := 1) (B := 1) (norm_nonneg _) (by norm_num) (r.trans ?_)
        (by norm_num) (by linarith only [hκ])⟩
      have := mul_le_mul_of_nonneg_left h1 (by unfold uu; positivity : 0 ≤ uu)
      linarith only [this]
    · exact .inr (.inl ⟨i, by linarith only [r, hU]⟩)
  · refine .inl ⟨hy, ?_⟩
    rw [sub_zero]; change |val y| ≤ _; rw [h0, abs_zero]; exact hU

/-- **The finite arguments.** -/
private theorem fin_close (nm : String) (hP : Par e m ang w L κ x0) {x y : Binary64} (hx : Fin64 x)
    (hy : Fin64 y) : NClose64 ((cm1Fn nm e m ang w).run x y)
      (Complex.exp ⟨val x * L, val y * L⟩ - 1) (5 / 2 * κ + 49 / 10) := by
  by_cases h0 : val y = 0
  · rw [run_zero nm e m ang w hy h0]; exact axis hP hx hy h0
  have hA := hP.ang x y hy h0
  obtain ⟨p1, p2⟩ := parts (val x * L) (val y * L)
  obtain ⟨c1, c2, c3, -, -⟩ := ang_facts hP hA
  by_cases h : F64.d64 w < x
  · rw [run_big nm e m ang w hy h0 hx h]
    rw [F64.lt_iff hP.hw.1 hx, hP.hw.2] at h
    obtain ⟨q, q1, q2, q3⟩ := big_H hP hx h
    have h1 := (abs_le.1 (norm_ge (val x * L) (val y * L))).2
    have hκ := hP.κ1
    unfold NClose64
    rw [p1, p2]
    constructor
    · refine big_part hP.κ1 hP.κ5 q3 q2 hA.fC (hA.eC.trans (le_add_of_nonneg_right hh_pos.le))
        (Real.abs_cos_le_one _) c3 c2 (by rw [q1]; linarith only [h1]) ?_ (by linarith only [hκ])
      rw [q1, sub_sub_cancel_left, abs_neg, abs_one]
    · refine big_part hP.κ1 hP.κ5 q3 q2 hA.fS hA.eS
        (Real.abs_sin_le_one _) hA.s0 hA.sS (by rw [q1]; linarith only [h1]) ?_ (by linarith only [hκ])
      rw [q1, sub_self, abs_zero]; norm_num
  · rw [run_small nm e m ang w hy h0 hx h]
    rw [F64.lt_iff hP.hw.1 hx, hP.hw.2, not_lt] at h
    obtain ⟨⟨fE, rE, bE⟩, fM, rM, bM⟩ := small_fin hP hx h
    obtain ⟨-, -, -, -, bS⟩ := ang_facts hP hA
    unfold NClose64
    rw [p1, p2]
    refine ⟨?_, small_im hP fE rE bE hA.fS bS hA.eS⟩
    by_cases hc : cosA ang x y < F64.zero64
    · rw [ite_eq_left hc]; exact small_re2 hP fE rE bE hA (c1.1 hc)
    · rw [ite_eq_right hc]; exact small_re1 hP fM rM bM hA (not_lt.1 (fun h' => hc (c1.2 h')))

private theorem ninf_nf : ¬ Fin64 F64.ninf64 := by decide
private theorem inf_nf : ¬ Fin64 F64.inf64 := by decide
private theorem inf_ne : F64.inf64 ≠ F64.ninf64 := by decide

private theorem nan_ne {x : Binary64} (hx : NaN64 x) :
    ¬ Fin64 x ∧ x ≠ F64.ninf64 ∧ x ≠ F64.inf64 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := F64.not_nan_of_fin h
    unfold NaN64 at hx; rw [hx] at this; exact absurd this (by decide)
  · rintro rfl; revert hx; unfold NaN64; decide
  · rintro rfl; revert hx; unfold NaN64; decide

/-- The special values. -/
private theorem ends (nm : String) (hP : Par e m ang w L κ x0) :
    Cm1Ends64 L (cm1Fn nm e m ang w).run := by
  refine ⟨fun x y hx h0 hy h1 => ?_, fun y hy h => ?_, fun y hy h => ?_, fun y hy => ?_,
    fun x y hx => ?_⟩
  · rw [run_zero nm e m ang w hy h1, hP.mz x hx h0]
  · simp only [run_zero nm e m ang w hy h]
    exact ⟨fun _ => trivial, hP.mi⟩
  · constructor
    · have hA := hP.ang F64.inf64 y hy h
      rw [run_pinf nm e m ang w hy h]
      exact Prod.ext (infOf64E_eval _ _ hA.fC (ang_facts hP hA).2.1) (infOf64E_eval _ _ hA.fS hA.sS)
    · have hA := hP.ang F64.ninf64 y hy h
      rw [run_ninf nm e m ang w hy h]
      exact Prod.ext rfl (zeroOf64E_eval _ _ hA.fS hA.sS)
  · have hn := nan_self_sub64 hy
    refine ⟨fun x hx => ?_, ?_, ?_, run_bad_ninf nm e m ang w hy⟩
    · have hi : x ≠ F64.ninf64 := fun h => ninf_nf (h ▸ hx)
      rw [(run_bad nm e m ang w hy hi).1 hx]; exact ⟨hn, hn⟩
    · rw [(run_bad nm e m ang w hy inf_ne).2 inf_nf]
    · rw [(run_bad nm e m ang w hy inf_ne).2 inf_nf]; exact hn
  · obtain ⟨n1, n2, n3⟩ := nan_ne hx
    by_cases hy : Fin64 y
    · by_cases h0 : val y = 0
      · rw [run_zero nm e m ang w hy h0]
        exact ⟨hP.mn x hx, fun h => absurd ⟨hy, h0⟩ h⟩
      · rw [run_nan nm e m ang w hy h0 n1 n2 n3]; exact ⟨hx, fun _ => hx⟩
    · rw [(run_bad nm e m ang w hy n2).2 n1]
      exact ⟨hx, fun _ => nan_self_sub64 hy⟩

/-- **The shared program keeps its promise.** -/
theorem cm1_sound (nm : String) (hP : Par e m ang w L κ x0) {E : ℂ → ℂ}
    (hE : ∀ a b : ℝ, E ⟨a, b⟩ = Complex.exp ⟨a * L, b * L⟩) :
    Cm1Spec64 E L (cm1Fn nm e m ang w).run (5 / 2 * κ + 49 / 10) := by
  refine ⟨fun x y hx hy => ?_, ends nm hP⟩
  unfold c64
  rw [hE]
  exact fin_close nm hP hx hy

end

end Mathri.Complex.Expm1
