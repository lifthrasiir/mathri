/-
The real part of the binary64 complex logarithms (`Mathri.Complex.Log.F64.Re`) is within 8 ulp off the
pole (`reF64_close`) and `-∞` at it (`reF64_pole`); here the two scaled ways (`big_close`,
`tiny_close`).
-/
module

public import Mathri.Complex.Log.F64.Re
import Mathri.Complex.Log.F64.Ways
import Mathri.Complex.Log.F64.Mid
import Mathri.Complex.Log.Real
import Mathri.F64.Exact
import Mathri.F64.Ovf
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR
open Mathri.F64 (Fin64 val d64 OnGrid fmt)

set_option exponentiation.threshold 2000

section

variable {sc : Option Nat} {kw : ℕ} {L : ℝ} {lg lp : Binary64 → Binary64}

/-- A factor `s` in front of `log`. -/
private theorem log_scale {u y s : ℝ} (hs : 0 < s) (hw : 0 < u ^ 2 + y ^ 2) :
    Real.log ((u * s) ^ 2 + (y * s) ^ 2) = Real.log (u ^ 2 + y ^ 2) + 2 * Real.log s := by
  rw [show (u * s) ^ 2 + (y * s) ^ 2 = (u ^ 2 + y ^ 2) * s ^ 2 by ring,
    Real.log_mul hw.ne' (by positivity), Real.log_pow]
  norm_num

/-- Scaling a value by `2^-600`. -/
private theorem down_near {P : Binary64} {p : ℝ} (fP : Fin64 P)
    (h : |val P - p| ≤ 1 / 2 ^ 53 * |p|) :
    Fin64 (P * d64 wDown) ∧ |val (P * d64 wDown) - p * (1 / 2 ^ 600)| ≤
      1 / 2 ^ 53 * |p * (1 / 2 ^ 600)| + 2 ^ (-1074 : ℤ) := by
  obtain ⟨fd, vd⟩ := wDown_spec
  have bP : |val P| ≤ (Model.posMaxFinite fmt).toReal :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ fP
  have ps : (0 : ℝ) < 1 / 2 ^ 600 := by positivity
  have s1 : (1 : ℝ) / 2 ^ 600 ≤ 1 := by norm_num
  have f := F64.mul_fin_max fP fd (by
    rw [vd, abs_mul, abs_of_pos ps]
    exact (mul_le_of_le_one_right (abs_nonneg _) s1).trans bP)
  refine ⟨f, ?_⟩
  have e : |Model.roundAt fmt (val P * (1 / 2 ^ 600)) - val P * (1 / 2 ^ 600)| ≤ 2 ^ (-1074 : ℤ) := by
    obtain ⟨m, e, hv, hm, he⟩ := F64.onGrid_val fP
    have e1 : val P * (1 / 2 ^ 600) = m * 2 ^ (e - 600) := by
      rw [hv, zpow_sub₀ (by norm_num), mul_assoc]; congr 1; rw [mul_one_div]; norm_cast
    rw [e1]
    by_cases h6 : -1074 ≤ e - 600
    · rw [F64.roundAt_int_mul _ _ hm h6, sub_self, abs_zero]; positivity
    · have hsm : |(m : ℝ) * 2 ^ (e - 600)| ≤ 2 ^ (-1021 : ℤ) := by
        rw [abs_mul, abs_of_pos (F64.two_zpow_pos _)]
        have h7 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm.le
        have h8 : (2 : ℝ) ^ (e - 600) ≤ 2 ^ (-1075 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h9 := mul_le_mul h7 h8 (F64.two_zpow_pos _).le (by positivity)
        refine h9.trans ?_
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [halfSub_facts.2.2]
      by_cases h0 : (m : ℝ) * 2 ^ (e - 600) = 0
      · rw [h0, F64.roundAt_of_onGrid F64.onGrid_zero, sub_self, abs_zero]
        linarith only [halfSub_facts.1]
      · have a := Model.abs_roundAt_sub_le fmt ((m : ℝ) * 2 ^ (e - 600))
        have b := F64.ulp_le_of_lt h0 (E := -1020) (by norm_num)
          (hsm.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
        have c : Model.halfUlpAt fmt ((m : ℝ) * 2 ^ (e - 600)) =
            F64.ulp ((m : ℝ) * 2 ^ (e - 600)) / 2 := by unfold Model.halfUlpAt F64.ulp; ring
        rw [c] at a
        have d : (2 : ℝ) ^ (-1020 - 53 : ℤ) = 2 * 2 ^ (-1074 : ℤ) := by norm_num
        rw [d, halfSub_facts.2.2] at b
        exact a.trans ((div_le_div_of_nonneg_right b (by norm_num)).trans (le_of_eq (by ring)))
  rw [F64.mul_val f, vd]
  have a := abs_sub_le (Model.roundAt fmt (val P * (1 / 2 ^ 600))) (val P * (1 / 2 ^ 600))
    (p * (1 / 2 ^ 600))
  have b : |val P * (1 / 2 ^ 600) - p * (1 / 2 ^ 600)| ≤ 1 / 2 ^ 53 * |p * (1 / 2 ^ 600)| := by
    rw [← sub_mul, abs_mul, abs_mul, abs_of_pos ps, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h ps.le
  linarith only [a, b, e]

/-- Scaling a small value by `2^600`. -/
private theorem up_near {P : Binary64} {p : ℝ} (fP : Fin64 P) (hP : |val P| ≤ 2 ^ 400)
    (h : |val P - p| ≤ 1 / 2 ^ 53 * |p|) :
    Fin64 (P * d64 wUp) ∧ val (P * d64 wUp) = val P * 2 ^ 600 ∧
      |val (P * d64 wUp) - p * 2 ^ 600| ≤ 1 / 2 ^ 53 * |p * 2 ^ 600| + 2 ^ (-1074 : ℤ) := by
  obtain ⟨fd, vd⟩ := wUp_spec
  have ps : (0 : ℝ) < 2 ^ 600 := by positivity
  have f := F64.mul_fin fP fd (by
    rw [vd, abs_mul, abs_of_pos ps]
    refine (mul_le_mul_of_nonneg_right hP ps.le).trans ?_
    norm_num)
  have g : OnGrid (val P * 2 ^ 600) := by
    obtain ⟨m, e, hv, hm, he⟩ := F64.onGrid_val fP
    refine ⟨m, e + 600, ?_, hm, by omega⟩
    rw [hv, zpow_add₀ (by norm_num), mul_assoc]; norm_cast
  have v : val (P * d64 wUp) = val P * 2 ^ 600 := by
    rw [F64.mul_val f, vd, F64.roundAt_of_onGrid g]
  refine ⟨f, v, ?_⟩
  rw [v, ← sub_mul, abs_mul, abs_mul, abs_of_pos ps, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h ps.le).trans (le_add_of_nonneg_right (by positivity))


/-- The scaled result's parts: `t = L v`, `a` half the logarithm and `±c` the shift. -/
private theorem scaled_range {a c t i l : ℝ} (i0 : 1 / 4 ≤ i) (i1 : i ≤ 29 / 20)
    (l0 : 693 / 1000 ≤ l) (l1 : l ≤ 694 / 1000) (h1 : |a| ≤ |t|) (hc : |c| = 600 * l)
    (h2 : 498 * l ≤ |t|) (h3 : |t| ≤ 1080 * l) :
    |a * i| ≤ |t * i| ∧ |c * i| ≤ 5 / 4 * |t * i| ∧ 80 ≤ |t * i| ∧ |t * i| ≤ 2000 := by
  have hi : 0 ≤ i := by linarith only [i0]
  have t0 := abs_nonneg t
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hi, hc]
  have a1 := mul_le_mul_of_nonneg_right h1 hi
  have a2 := mul_le_mul_of_nonneg_right h2 hi
  have a3 := mul_le_mul_of_nonneg_left i0 t0
  have a4 := mul_le_mul_of_nonneg_left i1 t0
  have a5 : 0 ≤ l * i := mul_nonneg (by linarith only [l0]) hi
  refine ⟨a1, by linarith only [a2, a5], by linarith only [a3, h2, l0], by linarith only [a4, h3, l1]⟩

private theorem log2_near : 693 / 1000 ≤ Real.log 2 ∧ Real.log 2 ≤ 694 / 1000 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  norm_num at h1 h2 ⊢
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- A part above `2^500`. -/
private theorem big_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {U Y : Binary64}
    {u y : ℝ} (fU : Fin64 U) (fY : Fin64 Y) (hU : |val U - u| ≤ 1 / 2 ^ 53 * |u|)
    (hY : |val Y - y| ≤ 1 / 2 ^ 53 * |y|) (h : 2 ^ 500 < max |val U| |val Y|) :
    F64.Close64 (d64 wHalf * lg (nF (U * d64 wDown) (Y * d64 wDown)) + d64 kw)
      (Real.log (u ^ 2 + y ^ 2) / L / 2) 3 := by
  obtain ⟨hL, hi0, hi1⟩ := hs.inv
  obtain ⟨f1, e1⟩ := down_near fU hU
  obtain ⟨f2, e2⟩ := down_near fY hY
  have ps : (0 : ℝ) < 1 / 2 ^ 600 := by positivity
  have t1024 : (Model.posMaxFinite fmt).toReal ≤ 2 ^ 1024 := F64.max_lt_two_1024.le
  -- the sizes
  have hi : ∀ {P : Binary64} {p : ℝ}, Fin64 P → |val P - p| ≤ 1 / 2 ^ 53 * |p| →
      |p * (1 / 2 ^ 600)| ≤ 2 ^ 425 := by
    intro P p fP h
    have a : |val P| ≤ 2 ^ 1024 := (Model.abs_toReal_le_posMaxFinite_of_isFinite _ fP).trans t1024
    have b := abs_sub_abs_le_abs_sub p (val P)
    rw [abs_sub_comm] at b
    have t : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := by norm_num
    have c : |p| ≤ 2 ^ 1025 := by rw [t]; linarith only [a, b, h, abs_nonneg p]
    rw [abs_mul, abs_of_pos ps]
    refine (mul_le_mul_of_nonneg_right c ps.le).trans (le_of_eq ?_)
    norm_num
  have lo : ∀ {P : Binary64} {p : ℝ}, |val P - p| ≤ 1 / 2 ^ 53 * |p| → 2 ^ 500 < |val P| →
      1 / 2 ^ (2 * 101) ≤ (p * (1 / 2 ^ 600)) ^ 2 := by
    intro P p h h'
    have b := abs_sub_abs_le_abs_sub (val P) p
    have t : (2 : ℝ) ^ 500 = 2 * 2 ^ 499 := by norm_num
    have c : 2 ^ 499 ≤ |p| := by rw [t] at h'; linarith only [b, h, h', abs_nonneg p]
    refine le_sq_of ?_
    rw [abs_mul, abs_of_pos ps]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c ps.le)
    norm_num
  have v1 : 1 / 2 ^ 202 ≤ (u * (1 / 2 ^ 600)) ^ 2 + (y * (1 / 2 ^ 600)) ^ 2 := by
    rcases lt_max_iff.1 h with h | h
    · linarith only [lo hU h, sq_nonneg (y * (1 / 2 ^ 600))]
    · linarith only [lo hY h, sq_nonneg (u * (1 / 2 ^ 600))]
  have v2 : (u * (1 / 2 ^ 600)) ^ 2 + (y * (1 / 2 ^ 600)) ^ 2 ≤ 2 ^ 851 := by
    have a := sq_le_of (hi fU hU)
    have b := sq_le_of (hi fY hY)
    have t : (2 : ℝ) ^ 851 = 2 * 2 ^ (2 * 425) := by norm_num
    rw [t]; linarith only [a, b]
  have v0 := lt_of_lt_of_le (by positivity) v1
  have t505 : (2 : ℝ) ^ 425 ≤ 2 ^ 505 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fN, eN⟩ := nF_near f1 f2 e1 e2 ((hi fU hU).trans t505) ((hi fY hY).trans t505)
    (le_trans (by norm_num) v1)
  obtain ⟨g1, g2⟩ := log_between v0 v2 v1
  have w0 : 0 < u ^ 2 + y ^ 2 := by
    have e : (u * (1 / 2 ^ 600)) ^ 2 + (y * (1 / 2 ^ 600)) ^ 2 =
        (u ^ 2 + y ^ 2) * (1 / 2 ^ 600) ^ 2 := by ring
    rw [e] at v0
    exact (pos_iff_pos_of_mul_pos v0).2 (by positivity)
  have es := log_scale (u := u) (y := y) ps w0
  rw [one_div, Real.log_inv, Real.log_pow, ← one_div] at es
  obtain ⟨l0, l1⟩ := log2_near
  set V := (u * (1 / 2 ^ 600)) ^ 2 + (y * (1 / 2 ^ 600)) ^ 2
  push_cast at es g1 g2
  have et : Real.log (u ^ 2 + y ^ 2) / L / 2 = Real.log V / L / 2 + 600 * Real.log 2 / L := by
    rw [es]; field_simp; ring
  have et' : Real.log (u ^ 2 + y ^ 2) / L / 2 =
      (Real.log V / 2 + 600 * Real.log 2) * (1 / L) := by rw [et]; ring
  have tp : 0 ≤ Real.log V / 2 + 600 * Real.log 2 := by linarith only [g2, l0]
  obtain ⟨r1, r2, r3, r4⟩ := scaled_range (a := Real.log V / 2) (c := 600 * Real.log 2)
    (t := Real.log V / 2 + 600 * Real.log 2) (i := 1 / L)
    (by rw [le_div_iff₀ hL]; linarith only [hs.hi]) hi1 l0 l1
    (by rw [abs_of_nonneg tp, abs_le]; constructor <;> linarith only [g1, g2, l0])
    (abs_of_nonneg (by linarith only [l0]))
    (by rw [abs_of_nonneg tp]; linarith only [g2, l0])
    (by rw [abs_of_nonneg tp]; linarith only [g1, l0])
  rw [← et'] at r1 r2 r3 r4
  exact (scaled_close hs hl fN v0 eN hs.shift.1 hs.shift.2 et
    (by rwa [show Real.log V / L / 2 = Real.log V / 2 * (1 / L) by ring])
    (by rwa [show 600 * Real.log 2 / L = 600 * Real.log 2 * (1 / L) by ring]) r3 r4).2

/-- A nonzero binary64 value. -/
private theorem ge_min {P : Binary64} (fP : Fin64 P) (h : val P ≠ 0) : 1 / 2 ^ 1074 ≤ |val P| := by
  obtain ⟨m, e, hm, -, he⟩ := F64.onGrid_val fP
  rw [hm, abs_mul, abs_of_pos (F64.two_zpow_pos _)]
  have hm0 : m ≠ 0 := by rintro rfl; apply h; rw [hm]; simp
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have h2 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  have h3 := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
  rw [one_mul] at h3
  exact le_trans (le_of_eq (by norm_num)) h3

/-- Both parts below `2^-500`. -/
private theorem tiny_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {U Y : Binary64}
    {u y : ℝ} (fU : Fin64 U) (fY : Fin64 Y) (hU : |val U - u| ≤ 1 / 2 ^ 53 * |u|)
    (hY : |val Y - y| ≤ 1 / 2 ^ 53 * |y|) (h : max |val U| |val Y| < 1 / 2 ^ 500)
    (h0 : val U ≠ 0 ∨ val Y ≠ 0) :
    F64.Close64 (d64 wHalf * lg (nF (U * d64 wUp) (Y * d64 wUp)) + -d64 kw)
      (Real.log (u ^ 2 + y ^ 2) / L / 2) 3 := by
  obtain ⟨hL, hi0, hi1⟩ := hs.inv
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  have t0 : (1 : ℝ) / 2 ^ 500 ≤ 2 ^ 400 := by norm_num
  obtain ⟨f1, -, e1⟩ := up_near fU (h1.le.trans t0) hU
  obtain ⟨f2, -, e2⟩ := up_near fY (h2.le.trans t0) hY
  have ps : (0 : ℝ) < 2 ^ 600 := by positivity
  -- the sizes
  have hi : ∀ {P : Binary64} {p : ℝ}, |val P - p| ≤ 1 / 2 ^ 53 * |p| → |val P| < 1 / 2 ^ 500 →
      |p * 2 ^ 600| ≤ 2 ^ 101 := by
    intro P p h a
    have b := abs_sub_abs_le_abs_sub p (val P)
    rw [abs_sub_comm] at b
    have t : (1 : ℝ) / 2 ^ 499 = 2 * (1 / 2 ^ 500) := by norm_num
    have c : |p| ≤ 1 / 2 ^ 499 := by rw [t]; linarith only [a, b, h, abs_nonneg p]
    rw [abs_mul, abs_of_pos ps]
    refine (mul_le_mul_of_nonneg_right c ps.le).trans (le_of_eq ?_)
    norm_num
  have lo : ∀ {P : Binary64} {p : ℝ}, Fin64 P → |val P - p| ≤ 1 / 2 ^ 53 * |p| → val P ≠ 0 →
      1 / 2 ^ (2 * 475) ≤ (p * 2 ^ 600) ^ 2 := by
    intro P p fP h h'
    have h' := ge_min fP h'
    have b := abs_sub_abs_le_abs_sub (val P) p
    have t : (1 : ℝ) / 2 ^ 1074 = 2 * (1 / 2 ^ 1075) := by norm_num
    have c : 1 / 2 ^ 1075 ≤ |p| := by rw [t] at h'; linarith only [b, h, h', abs_nonneg p]
    refine le_sq_of ?_
    rw [abs_mul, abs_of_pos ps]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c ps.le)
    norm_num
  have v1 : 1 / 2 ^ 950 ≤ (u * 2 ^ 600) ^ 2 + (y * 2 ^ 600) ^ 2 := by
    rcases h0 with h | h
    · linarith only [lo fU hU h, sq_nonneg (y * 2 ^ 600)]
    · linarith only [lo fY hY h, sq_nonneg (u * 2 ^ 600)]
  have v2 : (u * 2 ^ 600) ^ 2 + (y * 2 ^ 600) ^ 2 ≤ 2 ^ 203 := by
    have a := sq_le_of (hi hU h1)
    have b := sq_le_of (hi hY h2)
    have t : (2 : ℝ) ^ 203 = 2 * 2 ^ (2 * 101) := by norm_num
    rw [t]; linarith only [a, b]
  have v0 := lt_of_lt_of_le (by positivity) v1
  have t505 : (2 : ℝ) ^ 101 ≤ 2 ^ 505 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fN, eN⟩ := nF_near f1 f2 e1 e2 ((hi hU h1).trans t505) ((hi hY h2).trans t505)
    (le_trans (by norm_num) v1)
  obtain ⟨g1, g2⟩ := log_between v0 v2 v1
  have w0 : 0 < u ^ 2 + y ^ 2 := by
    have e : (u * 2 ^ 600) ^ 2 + (y * 2 ^ 600) ^ 2 = (u ^ 2 + y ^ 2) * (2 ^ 600) ^ 2 := by ring
    rw [e] at v0
    exact (pos_iff_pos_of_mul_pos v0).2 (by positivity)
  have es := log_scale (u := u) (y := y) ps w0
  rw [Real.log_pow] at es
  obtain ⟨l0, l1⟩ := log2_near
  set V := (u * 2 ^ 600) ^ 2 + (y * 2 ^ 600) ^ 2
  push_cast at es g1 g2
  have et : Real.log (u ^ 2 + y ^ 2) / L / 2 = Real.log V / L / 2 + -(600 * Real.log 2 / L) := by
    rw [es]; field_simp; ring
  have et' : Real.log (u ^ 2 + y ^ 2) / L / 2 =
      (Real.log V / 2 + -(600 * Real.log 2)) * (1 / L) := by rw [et]; ring
  have tp : Real.log V / 2 + -(600 * Real.log 2) ≤ 0 := by linarith only [g1, l0]
  obtain ⟨r1, r2, r3, r4⟩ := scaled_range (a := Real.log V / 2) (c := -(600 * Real.log 2))
    (t := Real.log V / 2 + -(600 * Real.log 2)) (i := 1 / L)
    (by rw [le_div_iff₀ hL]; linarith only [hs.hi]) hi1 l0 l1
    (by rw [abs_of_nonpos tp, abs_le]; constructor <;> linarith only [g1, g2, l0])
    (by rw [abs_neg]; exact abs_of_nonneg (by linarith only [l0]))
    (by rw [abs_of_nonpos tp]; linarith only [g1, l0])
    (by rw [abs_of_nonpos tp]; linarith only [g2, l0])
  rw [← et'] at r1 r2 r3 r4
  exact (scaled_close hs hl fN v0 eN (F64.neg_fin hs.shift.1) (k := -(600 * Real.log 2 / L))
    (by rw [F64.val_neg hs.shift.1, abs_neg, ← neg_sub_neg, neg_neg, neg_neg, abs_sub_comm]
        exact hs.shift.2) et
    (by rwa [show Real.log V / L / 2 = Real.log V / 2 * (1 / L) by ring])
    (by rwa [show -(600 * Real.log 2 / L) = -(600 * Real.log 2) * (1 / L) by ring]) r3 r4).2

/-- **The real part**, off the pole. -/
theorem reF64_close (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {one : Bool} {X Y : Binary64}
    (fX : Fin64 X) (fY : Fin64 Y) (hw : off one + val X ≠ 0 ∨ val Y ≠ 0) :
    F64.Close64 (reF64 one lg lp kw X Y)
      (Real.log ((off one + val X) ^ 2 + val Y ^ 2) / L / 2) 3 := by
  obtain ⟨fU, eU⟩ := uF64_near one fX
  have eY : |val Y - val Y| ≤ 1 / 2 ^ 53 * |val Y| := by rw [sub_self, abs_zero]; positivity
  obtain ⟨fM, vM⟩ := maxF_spec fU fY
  obtain ⟨fb, vb⟩ := wBig_spec
  obtain ⟨ft, vt⟩ := wTiny_spec
  unfold reF64
  by_cases h1 : 2 ^ 500 < max |val (uF64 one X)| |val Y|
  · rw [ite_eq_left ((ltw fb fM vb vM).2 h1)]
    exact big_close hs hl fU fY eU eY h1
  rw [ite_eq_right (fun h' => h1 ((ltw fb fM vb vM).1 h'))]
  by_cases h2 : max |val (uF64 one X)| |val Y| < 1 / 2 ^ 500
  · rw [ite_eq_left ((ltw fM ft vM vt).2 h2)]
    refine tiny_close hs hl fU fY eU eY h2 (hw.imp_left fun h h' => ?_)
    rw [h', zero_sub, abs_neg] at eU
    have := abs_pos.2 h
    linarith only [this, eU]
  · rw [ite_eq_right (fun h' => h2 ((ltw fM ft vM vt).1 h'))]
    exact midF_close hs hl fX fY (not_lt.1 h1) (not_lt.1 h2)

/-- At the pole `-∞`. -/
theorem reF64_pole (hs : ScaleOK64 sc kw L) (hl : LogsOK L lg lp) {one : Bool} {X Y : Binary64}
    (fX : Fin64 X) (fY : Fin64 Y) (h0 : off one + val X = 0) (h0' : val Y = 0) :
    reF64 one lg lp kw X Y = F64.ninf64 := by
  obtain ⟨fU, eU⟩ := uF64_near one fX
  rw [h0, sub_zero, abs_zero, mul_zero] at eU
  have vU := abs_nonpos_iff.1 eU
  obtain ⟨fM, vM⟩ := maxF_spec fU fY
  rw [vU, h0', abs_zero, max_self] at vM
  obtain ⟨fb, vb⟩ := wBig_spec
  obtain ⟨ft, vt⟩ := wTiny_spec
  have h400 : (0 : ℝ) ≤ 2 ^ 400 := by positivity
  obtain ⟨f1, v1, -⟩ := up_near fU (by rwa [vU, abs_zero]) (p := val (uF64 one X))
    (by rw [sub_self, abs_zero]; positivity)
  obtain ⟨f2, v2, -⟩ := up_near fY (by rwa [h0', abs_zero]) (p := val Y)
    (by rw [sub_self, abs_zero]; positivity)
  rw [vU, zero_mul] at v1
  rw [h0', zero_mul] at v2
  have z : ∀ {P : Binary64}, Fin64 P → val P = 0 → Fin64 (P * P) ∧ val (P * P) = 0 := by
    intro P fP hP
    have f := F64.mul_fin fP fP (by rw [hP, zero_mul, abs_zero]; positivity)
    exact ⟨f, by rw [F64.mul_val f, hP, zero_mul, F64.roundAt_of_onGrid F64.onGrid_zero]⟩
  obtain ⟨q1, w1⟩ := z f1 v1
  obtain ⟨q2, w2⟩ := z f2 v2
  have fN : Fin64 (nF (uF64 one X * d64 wUp) (Y * d64 wUp)) := F64.add_fin q1 q2 (by rw [w1, w2, add_zero, abs_zero]; positivity)
  have vN : val (nF (uF64 one X * d64 wUp) (Y * d64 wUp)) = 0 := by
    refine (F64.add_val fN).trans ?_
    rw [w1, w2, add_zero, F64.roundAt_of_onGrid F64.onGrid_zero]
  unfold reF64
  rw [ite_eq_right (fun h' => absurd ((ltw fb fM vb vM).1 h') (not_lt.2 (by positivity))),
    ite_eq_left ((ltw fM ft vM vt).2 (by positivity)), hl.lg_zero _ fN vN]
  exact hs.pole

end

end Mathri.Complex.Log
