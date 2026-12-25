/-
The series of `betaf` for `h ≥ 80`, `l < 80`: `L` (`Mathri.Special.Beta.F32.bigF`) is within `2^-33` of
`log Γ(h + l) - log Γ(h)` (`bigF_spec`).
-/
module

public import Mathri.Special.Beta.F32.Fn
public import Mathri.Special.Beta.F32.Err
public import Mathri.Log.Spec
public import Mathri.Log1p.Spec
import Mathri.Special.Real.RelErr
import Mathri.F64.Bits
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Beta.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem beta0 : (0 : ℝ) < 1 / 2 ^ 1000 ∧ (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 240 :=
  ⟨by positivity, one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩

/-- `RN(s)` relatively, from `2^-149` on. -/
theorem rn_rel {s : ℝ} (h : 1 / 2 ^ 149 ≤ s) : |Model.roundAt fmt s - s| ≤ 1 / 2 ^ 53 * s := by
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) h
  obtain ⟨E, h1, h2⟩ := exists_binade h0.ne'
  rw [abs_of_pos h0] at h1 h2
  have hE : -1021 ≤ E := by
    have h3 : (2 : ℝ) ^ (-149 : ℤ) < 2 ^ (E + 1) := lt_of_le_of_lt (by norm_num at h ⊢; exact h) h2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h3
    omega
  refine (round_near s E hE (by rwa [abs_of_pos h0]) (by rwa [abs_of_pos h0])).1.trans ?_
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num]
  linarith only [h1]

/-- The corrections move little. -/
theorem corr2_near {a b : ℝ} (ha : 80 ≤ a) (hb : 80 ≤ b) (h : |a - b| ≤ 1 / 2 ^ 53 * b) :
    |corr2 a - corr2 b| ≤ 1 / 2 ^ 56 := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [hb]
  have u1 : a⁻¹ ≤ 1 / 80 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) ha
  have v1 : b⁻¹ ≤ 1 / 80 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hb
  have u0 : 0 < a⁻¹ := inv_pos.2 a0
  have v0 : 0 < b⁻¹ := inv_pos.2 b0
  have e : corr2 a - corr2 b = (b - a) * (a⁻¹ * b⁻¹) *
      (1 / 12 - (a⁻¹ * a⁻¹ + a⁻¹ * b⁻¹ + b⁻¹ * b⁻¹) / 360) := by
    unfold corr2; field_simp; ring
  have k1 : |b - a| * (a⁻¹ * b⁻¹) ≤ 1 / 2 ^ 53 * (1 / 80) := by
    rw [abs_sub_comm]
    calc |a - b| * (a⁻¹ * b⁻¹) ≤ 1 / 2 ^ 53 * b * (a⁻¹ * b⁻¹) := by gcongr
      _ = 1 / 2 ^ 53 * a⁻¹ := by field_simp
      _ ≤ _ := by gcongr
  have k2 : |1 / 12 - (a⁻¹ * a⁻¹ + a⁻¹ * b⁻¹ + b⁻¹ * b⁻¹) / 360| ≤ 1 := by
    have p1 : a⁻¹ * a⁻¹ ≤ 1 / 80 * (1 / 80) := by gcongr
    have p2 : a⁻¹ * b⁻¹ ≤ 1 / 80 * (1 / 80) := by gcongr
    have p3 : b⁻¹ * b⁻¹ ≤ 1 / 80 * (1 / 80) := by gcongr
    have q1 := mul_pos u0 u0
    have q2 := mul_pos u0 v0
    have q3 := mul_pos v0 v0
    rw [abs_le]
    constructor <;> linarith only [p1, p2, p3, q1, q2, q3]
  rw [e, abs_mul, abs_mul, abs_of_pos (mul_pos u0 v0)]
  exact (mul_le_mul k1 k2 (abs_nonneg _) (by positivity)).trans (by norm_num)

theorem corr2_bd {y : ℝ} (hy : 80 ≤ y) : |corr2 y| ≤ 1 / 900 := by
  have y0 : 0 < y := by linarith only [hy]
  have p : 6400 ≤ y * y := by have := mul_le_mul hy hy (by norm_num) y0.le; linarith only [this]
  have q0 : 0 < 1 / 360 / (y * y) := by positivity
  have q : 1 / 360 / (y * y) ≤ 1 / 12 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [p]
  unfold corr2
  rw [abs_div, abs_of_pos y0, abs_of_nonneg (by linarith only [q]), div_le_iff₀ y0]
  linarith only [q0, hy]

/-- The corrections. -/
theorem corF_spec {Y : Binary64} (fY : Fin64 Y) (h1 : 80 ≤ val Y) (h2 : val Y ≤ 2 ^ 130) :
    Ap (corF Y) (corr2 (val Y)) (1 / 2 ^ 50) := by
  obtain ⟨f1, v1⟩ : Fin64 (d64 0x3fb5555555555555) ∧ val (d64 0x3fb5555555555555) =
    ((6004799503160661 / 72057594037927936 : ℚ) : ℝ) := of_decodes (by decide +kernel)
  obtain ⟨f2, v2⟩ : Fin64 (d64 0x3f66c16c16c16c17) ∧ val (d64 0x3f66c16c16c16c17) =
    ((6405119470038039 / 2305843009213693952 : ℚ) : ℝ) := of_decodes (by decide +kernel)
  push_cast at v1 v2
  obtain ⟨b0, b1⟩ := beta0
  have y0 : 0 < val Y := by linarith only [h1]
  have p : 6400 ≤ val Y * val Y := by have := mul_le_mul h1 h1 (by norm_num) y0.le; linarith only [this]
  have p' : val Y * val Y ≤ 2 ^ 130 * 2 ^ 130 := by gcongr
  have fS : Fin64 (Y * Y) := mul_fin fY fY (by
    rw [abs_of_nonneg (by linarith only [p])]
    exact (p'.trans (by norm_num)).trans (big_le (m := 260) (by norm_num)))
  have eS : |val (Y * Y) - val Y * val Y| ≤ 1 / 2 ^ 50 * |val Y * val Y| := by
    rw [mul_val fS]
    have := rn64 (val Y * val Y)
    rw [abs_of_nonneg (by linarith only [p] : 0 ≤ val Y * val Y)] at this ⊢
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    norm_num at b1 this ⊢
    linarith only [this, b1, p]
  obtain ⟨s0, eq⟩ := Mathri.Real.quot_err (N := val (d64 0x3f66c16c16c16c17)) (n := 1 / 360)
    (D := val (Y * Y)) (d := val Y * val Y) (α := 1 / 2 ^ 50) (β := 0) (δ := 1) (by positivity)
    (by norm_num) le_rfl one_pos (by rw [abs_of_nonneg (by linarith only [p])]; linarith only [p])
    (by rw [v2]; norm_num [abs_le]) eS
  have q0 : 0 < 1 / 360 / (val Y * val Y) := by positivity
  have q1 : 1 / 360 / (val Y * val Y) ≤ 1 / 2 ^ 20 := by
    rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [p]
  rw [abs_of_pos q0] at eq
  have aD : Ap (d64 0x3f66c16c16c16c17 / (Y * Y)) (1 / 360 / (val Y * val Y)) (1 / 2 ^ 60) := by
    have e1 : |val (d64 0x3f66c16c16c16c17) / val (Y * Y) - 1 / 360 / (val Y * val Y)| ≤ 1 / 2 ^ 68 := by
      refine eq.trans ?_
      norm_num at q1 ⊢; linarith only [q1]
    have fd : Fin64 (d64 0x3f66c16c16c16c17 / (Y * Y)) := div_fin f2 fS s0
      (fin_ap e1 (M := 1) (by rw [abs_of_pos q0]; exact q1.trans (by norm_num)) (by norm_num))
    refine ⟨fd, ?_⟩
    rw [div_val fS fd]
    refine (rn_ap e1 (M := 1 / 2 ^ 20) (by rw [abs_of_pos q0]; exact q1)).trans ?_
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    norm_num at b1 ⊢; linarith only [b1]
  have a1 : Ap (d64 0x3fb5555555555555) (1 / 12) (1 / 2 ^ 57) := ⟨f1, by rw [v1]; norm_num [abs_le]⟩
  have aC := (a1.sub aD (M := 1) (by
    generalize 1 / 360 / (val Y * val Y) = w at q0 q1 ⊢
    rw [abs_le]; norm_num at q1 ⊢; constructor <;> linarith only [q0, q1]) (by norm_num)).mono
    (f := 1 / 2 ^ 51) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  have hy1 : 1 ≤ val Y := by linarith only [h1]
  have ed : 1 / 2 ^ 51 / val Y ≤ 1 / 2 ^ 57 := by
    rw [div_le_iff₀ y0]; norm_num; linarith only [h1]
  refine (aC.div fY hy1 (A := 1) ((corr2_bd h1).trans (by norm_num)) (by
    refine le_trans (add_le_add_right ed 1) (by norm_num))).mono ?_
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  generalize 1 / 2 ^ 51 / val Y = z at *
  norm_num at b1 ed ⊢
  linarith only [b1, ed]

/-- **`L`**, for `80 ≤ h < 2^128` and `0 < l < 80`, `S = RN(h + l)`. -/
theorem bigF_spec {lg lp : Binary64 → Binary64} (hlg : Log.LogSpec64 lg 0) (hlp : Log1p.Log1pSpec64 lp 0)
    {h l S : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fS : Fin64 S) (h1 : 80 ≤ val h) (h2 : val h < 2 ^ 128)
    (l0 : 0 < val l) (l1 : val l < 80) (hS1 : 80 ≤ val S) (eS : |val S - (val h + val l)| ≤ 1 / 2 ^ 53 * (val h + val l)) :
    Ap (bigF lg lp h l S) (lG (val h + val l) - lG (val h)) (1 / 2 ^ 33) := by
  obtain ⟨fH, vH⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = ((1 / 2 : ℚ) : ℝ) :=
    of_decodes (by decide +kernel)
  push_cast at vH
  obtain ⟨b0, b1⟩ := beta0
  have h0 : 0 < val h := by linarith only [h1]
  have hS := beta_stir h1 l0
  set H := val h
  set l' := val l
  set s := H + l'
  have hs1 : 80 ≤ s := by linarith only [h1, l0]
  have hs0 : 0 < s := by linarith only [hs1]
  have hs2 : s ≤ 2 ^ 129 := by norm_num at h2 ⊢; linarith only [h2, l1]
  have eS' := abs_le.1 eS
  have hS2 : val S ≤ 2 ^ 130 := by norm_num at eS' hs2 ⊢; linarith only [eS'.2, hs2]
  -- `l/h`
  set q := l' / H with hq
  have q0 : 0 < q := div_pos l0 h0
  have q1 : q ≤ 1 := by rw [hq, div_le_one h0]; linarith only [h1, l1]
  have qH : H * q = l' := by rw [hq]; field_simp
  have aQ : Ap (l / h) q (1 / 2 ^ 53 * q + 1 / 2 ^ 1000) := by
    have z : |l' / H - q| ≤ 0 := by rw [hq, sub_self, abs_zero]
    have fd : Fin64 (l / h) := div_fin fl fh h0.ne' (fin_ap z (M := 1) (by rwa [abs_of_pos q0]) (by norm_num))
    refine ⟨fd, ?_⟩
    rw [div_val fh fd]
    have := rn64 (l' / H)
    rwa [← hq, abs_of_pos q0] at this
  have Q0 : 0 ≤ val (l / h) := by
    rw [div_val fh aQ.1]
    have := Model.roundAt_mono fmt (div_pos l0 h0).le
    rwa [roundAt_of_onGrid onGrid_zero] at this
  -- `log1p(l/h)`
  have la : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → Real.log (1 + u) - Real.log (1 + v) ≤ |u - v| := fun {u v} hu hv => by
    have p1 : 0 < 1 + u := by linarith only [hu]
    have p2 : 0 < 1 + v := by linarith only [hv]
    rw [← Real.log_div p1.ne' p2.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p1 p2)).trans ?_
    rw [div_sub_one p2.ne', div_le_iff₀ p2, show 1 + u - (1 + v) = u - v by ring]
    have := mul_nonneg (abs_nonneg (u - v)) hv
    linarith only [this, le_abs_self (u - v)]
  have lq0 : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith only [q0])
  have lq1 : Real.log (1 + q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (x := 1 + q) (by linarith only [q0]); linarith only [this]
  obtain ⟨fP, eP⟩ := hlp.1 _ aQ.1 (by linarith only [Q0])
  have eP' : |val (lp (l / h)) - Real.log (1 + q)| ≤ 1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000) := by
    have k1 := ulp_rel eP
    have k2 : |Real.log (1 + val (l / h)) - Real.log (1 + q)| ≤ |val (l / h) - q| := by
      rw [abs_le]
      have := la q0.le Q0
      rw [abs_sub_comm] at this
      exact ⟨by linarith only [this], la Q0 q0.le⟩
    have k3 := abs_sub_abs_le_abs_sub (Real.log (1 + val (l / h))) (Real.log (1 + q))
    have k4 := abs_sub_le (val (lp (l / h))) (Real.log (1 + val (l / h))) (Real.log (1 + q))
    have k5 := aQ.2
    rw [abs_of_nonneg lq0] at k3
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    norm_num at k1 k5 ⊢
    linarith only [k1, k2, k3, k4, k5, lq1, b0, q0]
  -- `h - 1/2`
  have aM : Ap (h - d64 0x3fe0000000000000) (H - 1 / 2) (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) := by
    have z : |H - val (d64 0x3fe0000000000000) - (H - 1 / 2)| ≤ 0 := by rw [vH, sub_self, abs_zero]
    have hb : |H - 1 / 2| ≤ H := by rw [abs_le]; constructor <;> linarith only [h1]
    have fd := sub_fin fh fH (fin_ap z hb (by
      rw [add_zero]; exact h2.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
    refine ⟨fd, ?_⟩
    rw [sub_val fd]
    have := rn_ap z hb
    rwa [zero_add, add_zero] at this
  have bH : 1 / 2 ^ 1000 * H ≤ 1 / 2 ^ 240 := by
    have e : (1 : ℝ) / 2 ^ 1000 = 1 / 2 ^ 500 * (1 / 2 ^ 500) := by rw [one_div_mul_one_div, ← pow_add]
    have k1 : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 240 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have k2 : (1 : ℝ) / 2 ^ 500 * H ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
      exact h2.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    calc 1 / 2 ^ 1000 * H = 1 / 2 ^ 500 * (1 / 2 ^ 500 * H) := by rw [e]; ring
      _ ≤ 1 / 2 ^ 240 * 1 := by gcongr
      _ = _ := mul_one _
  have bq : 1 / 2 ^ 1000 * q ≤ 1 / 2 ^ 1000 := mul_le_of_le_one_right b0.le q1
  have bb : (1 : ℝ) / 2 ^ 1000 * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 1000 := mul_le_of_le_one_right b0.le
    (b1.trans (by norm_num))
  have aT1 : Ap ((h - d64 0x3fe0000000000000) * lp (l / h)) ((H - 1 / 2) * Real.log (1 + q)) (1 / 2 ^ 42) := by
    have em : (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * q + H * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) +
        (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) ≤ 1 / 2 ^ 43 := by
      have e : (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * q + H * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) +
          (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) =
          (1 / 2 ^ 53 + 1 / 2 ^ 50 + 1 / 2 ^ 53 * (1 / 2 ^ 50)) * (H * q) +
          (1 + 1 / 2 ^ 50) * (1 / 2 ^ 1000 * q) + (4 + 4 / 2 ^ 53) * (1 / 2 ^ 1000 * H) +
          4 * (1 / 2 ^ 1000 * (1 / 2 ^ 1000)) := by ring
      rw [e, qH]
      generalize 1 / 2 ^ 1000 * q = x1 at *
      generalize 1 / 2 ^ 1000 * H = x2 at *
      generalize (1 : ℝ) / 2 ^ 1000 * (1 / 2 ^ 1000) = x3 at *
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 bH ⊢
      linarith only [l1, bq, bb, b1, bH]
    refine (aM.mul ⟨fP, eP'⟩ (A := H) (B := q) (by rw [abs_le]; constructor <;> linarith only [h1])
      (by rwa [abs_of_nonneg lq0]) ?_).mono ?_
    · rw [qH]
      refine (add_le_add l1.le em).trans ?_
      norm_num
    · rw [qH]
      generalize (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * q + H * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) +
        (1 / 2 ^ 53 * H + 1 / 2 ^ 1000) * (1 / 2 ^ 50 * q + 4 * (1 / 2 ^ 1000)) = E at *
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 em ⊢
      linarith only [em, b1, l1]
  -- `l·log(s) - l`
  have ls0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith only [hs1])
  have ls1 : Real.log s ≤ 90 := by
    refine (Real.log_le_log hs0 hs2).trans ?_
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; norm_num at this ⊢; linarith only [this]
  have S0 : 0 < val S := by linarith only [hS1]
  obtain ⟨fL, eL⟩ := hlg.1 S fS S0
  have aL : Ap (lg S) (Real.log s) (1 / 2 ^ 45) := by
    refine ⟨fL, ?_⟩
    have k1 := ulp_rel eL
    have k2 : |Real.log (val S) - Real.log s| ≤ 1 / 2 ^ 52 := by
      have m1 : Real.log (val S) - Real.log s ≤ 1 / 2 ^ 52 := by
        rw [← Real.log_div S0.ne' hs0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos S0 hs0)).trans ?_
        rw [div_sub_one hs0.ne', div_le_iff₀ hs0]
        norm_num at eS' ⊢; linarith only [eS'.2, hs0]
      have m2 : Real.log s - Real.log (val S) ≤ 1 / 2 ^ 52 := by
        rw [← Real.log_div hs0.ne' S0.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hs0 S0)).trans ?_
        rw [div_sub_one S0.ne', div_le_iff₀ S0]
        norm_num at eS' ⊢; linarith only [eS'.1, hs0]
      rw [abs_le]; constructor <;> linarith only [m1, m2]
    have k3 := abs_sub_abs_le_abs_sub (Real.log (val S)) (Real.log s)
    have k4 := abs_sub_le (val (lg S)) (Real.log (val S)) (Real.log s)
    rw [abs_of_nonneg ls0] at k3
    generalize (1 : ℝ) / 2 ^ 1000 = β at *
    norm_num at k1 k2 b1 ⊢
    linarith only [k1, k2, k3, k4, b1, ls1]
  have al : Ap l l' 0 := ⟨fl, by rw [sub_self, abs_zero]⟩
  have aT2 := (al.mul aL (A := 80) (B := 90) (by rw [abs_of_pos l0]; exact l1.le)
    (by rwa [abs_of_nonneg ls0]) (by norm_num)).mono (f := 1 / 2 ^ 37) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  have hT2 : |l' * Real.log s - l'| ≤ 7300 := by
    have k1 : l' * Real.log s ≤ 80 * 90 := by gcongr
    have k2 : 0 ≤ l' * Real.log s := by positivity
    rw [abs_le]; constructor <;> linarith only [k1, k2, l0, l1]
  have aT3 := (aT2.sub al hT2 (by norm_num)).mono (f := 1 / 2 ^ 36) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  -- the corrections
  have cS := corF_spec fS hS1 hS2
  have cs : Ap (corF S) (corr2 s) (1 / 2 ^ 49) := by
    refine ⟨cS.1, ?_⟩
    have k1 := corr2_near hS1 hs1 eS
    have k2 := abs_sub_le (val (corF S)) (corr2 (val S)) (corr2 s)
    have k3 := cS.2
    norm_num at k1 k3 ⊢
    linarith only [k1, k2, k3]
  have ch := corF_spec fh h1 (h2.le.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have c1 := abs_le.1 (corr2_bd hs1)
  have c2 := abs_le.1 (corr2_bd h1)
  have hc : |corr2 s - corr2 H| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2]
  have aC := (cs.sub ch hc (by norm_num)).mono (f := 1 / 2 ^ 47) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  -- the sum
  have hT1 : |(H - 1 / 2) * Real.log (1 + q)| ≤ 80 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [h1]) lq0)]
    calc (H - 1 / 2) * Real.log (1 + q) ≤ H * q := by gcongr; linarith only
      _ = l' := qH
      _ ≤ 80 := l1.le
  have m1 : |(H - 1 / 2) * Real.log (1 + q) + (l' * Real.log s - l')| ≤ 7400 :=
    (abs_add_le _ _).trans (by linarith only [hT1, hT2])
  have aU := (aT1.add aT3 m1 (by norm_num)).mono (f := 1 / 2 ^ 35) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  have aV := (aU.add aC (M := 7500) ((abs_add_le _ _).trans (by linarith only [m1, hc])) (by norm_num)).mono
    (f := 1 / 2 ^ 34) (by
      generalize (1 : ℝ) / 2 ^ 1000 = β at *
      norm_num at b1 ⊢; linarith only [b1])
  refine ⟨aV.1, ?_⟩
  have k1 := aV.2
  rw [show (H - 1 / 2) * Real.log (1 + q) + (l' * Real.log s - l') + (corr2 s - corr2 H) =
    (H - 1 / 2) * Real.log (1 + l' / H) + l' * Real.log (H + l') - l' + (corr2 (H + l') - corr2 H) by ring] at k1
  rw [abs_sub_comm] at hS
  have k2 := (abs_sub_le (val (bigF lg lp h l S)) _ _).trans (add_le_add k1 hS)
  refine k2.trans (by norm_num)

end Mathri.Special.Beta.F32
