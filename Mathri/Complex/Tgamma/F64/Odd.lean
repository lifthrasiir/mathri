/-
The factors of `2^500 sin(πz)` in the binary64 `ctgamma`: `2^500 sin(πx)` and `2^500 sinh(πy)`, linear
below `2^-30` (`rel_oddsin`, `rel_oddsinh`), and `cosh(πy)` (`rel_ch`), for `|y| < 12`.
-/
module

public import Mathri.Complex.Tgamma.F64.Large
public import Mathri.Complex.Pi.Trig
import Mathri.F64.Ops
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub absF absF_spec)

set_option exponentiation.threshold 2000

theorem big_ok : Fin64 (d64 wBig) ∧ val (d64 wBig) = 2 ^ 500 := by
  have a := F64.of_decodes (w := wBig) (q := 2 ^ 500) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by norm_num)⟩

theorem tiny_ok : Fin64 (d64 wTiny) ∧ val (d64 wTiny) = 1 / 2 ^ 30 := by
  have a := F64.of_decodes (w := wTiny) (q := 1 / 2 ^ 30) (by decide +kernel)
  exact ⟨a.1, a.2.trans (by norm_num)⟩

/-- Magnitudes with room on both sides. -/
def Rm (a b : ℕ) (v : ℝ) : Prop := v = 0 ∨ (1 / 2 ^ a ≤ |v| ∧ |v| ≤ 2 ^ b)

theorem Rm.nml {a b : ℕ} {v : ℝ} (h : Rm a b v) (ha : a ≤ 1000) (hb : b ≤ 1000) : v = 0 ∨ Nml v := by
  refine h.imp id fun h => ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem Rm.mul {a b c d : ℕ} {v w : ℝ} (h : Rm a b v) (h' : Rm c d w) : Rm (a + c) (b + d) (v * w) := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact .inl (zero_mul _)
  rcases h' with rfl | ⟨h3, h4⟩
  · exact .inl (mul_zero _)
  refine .inr ⟨?_, ?_⟩ <;> rw [abs_mul, pow_add]
  · rw [← one_div_mul_one_div]; exact mul_le_mul h1 h3 (by positivity) (abs_nonneg _)
  · exact mul_le_mul h2 h4 (abs_nonneg _) (by positivity)

theorem Rm.mono {a b c d : ℕ} {v : ℝ} (h : Rm a b v) (h1 : a ≤ c) (h2 : b ≤ d) : Rm c d v :=
  h.imp id fun h => ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h1)).trans h.1,
    h.2.trans (pow_le_pow_right₀ (by norm_num) h2)⟩

theorem rm_big : Rm 0 500 ((2 : ℝ) ^ 500) :=
  .inr (by rw [abs_of_pos (by positivity)]; exact ⟨by rw [pow_zero, div_one]; exact one_le_pow₀ (by norm_num), le_rfl⟩)

theorem rel_pi : Rel (d64 piW) Real.pi (36 / 100 * uu) := by
  refine ⟨pi_ok.1, pi_ok.2.1.trans (le_of_eq ?_)⟩
  rw [abs_of_pos Real.pi_pos, uu_eq]; norm_num

theorem val_rm {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 2 ^ 50) : Rm 1074 50 (val x) := by
  by_cases h0 : val x = 0
  · exact .inl h0
  · refine .inr ⟨le_trans (le_of_eq ?_) (val_lower64 hx h0), h⟩
    rw [zpow_neg, one_div]; norm_cast

/-- `π·(x·2^500)`. -/
private theorem lin {x : Binary64} (hx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 30) :
    Rel (d64 piW * (x * d64 wBig)) (Real.pi * val x * 2 ^ 500) (2361 / 1000 * uu) ∧
      (val x ≠ 0 → 1 / 2 ^ 574 ≤ |Real.pi * val x * 2 ^ 500|) := by
  have r := val_rm hx (h.trans (by norm_num))
  have bg : Rel (d64 wBig) ((2 : ℝ) ^ 500) 0 := by have := Rel.exact big_ok.1; rwa [big_ok.2] at this
  have m1 : val x * 2 ^ 500 = 0 ∨ (1 / 2 ^ 574 ≤ |val x * 2 ^ 500| ∧ |val x * 2 ^ 500| ≤ 2 ^ 550) := by
    rcases r with r | ⟨r1, r2⟩
    · left; rw [r, zero_mul]
    · right
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 500 by positivity)]
      constructor
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right r1 (by positivity))
        rw [show (1074 : ℕ) = 574 + 500 by norm_num, pow_add]; field_simp
      · refine (mul_le_mul_of_nonneg_right r2 (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have m1' : Rm 574 550 (val x * 2 ^ 500) := m1
  have a := (Rel.exact hx).mul bg le_rfl (by norm_num) (m1'.nml (by norm_num) (by norm_num)) (l := uu)
    (by rw [uu_eq]; norm_num)
  have mp : Rm 0 2 Real.pi := .inr (by
    rw [abs_of_pos Real.pi_pos, pow_zero, div_one]
    exact ⟨by linarith only [Real.pi_gt_three], by linarith only [Real.pi_lt_d2]⟩)
  have b := rel_pi.mul a (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num)
    ((mp.mul m1').nml (by norm_num) (by norm_num)) (l := 2361 / 1000 * uu) (by rw [uu_eq]; norm_num)
  rw [← mul_assoc] at b
  refine ⟨b, fun h0 => ?_⟩
  rcases mp.mul m1' with h | h
  · exfalso
    have := mul_ne_zero Real.pi_ne_zero (mul_ne_zero h0 (by positivity : (2 : ℝ) ^ 500 ≠ 0))
    exact this h
  · rw [mul_assoc]; exact h.1

/-- From a neighbour of the target. -/
private theorem rel_to {w : Binary64} {t s : ℝ} (h : Rel w (t * 2 ^ 500) (2361 / 1000 * uu))
    (hs : |t - s| ≤ 1 / 2 ^ 57 * |s|) : Rel w (s * 2 ^ 500) (245 / 100 * uu) := by
  refine ⟨h.1, ?_⟩
  have P : (0 : ℝ) < 2 ^ 500 := by positivity
  have a := abs_sub_le (val w) (t * 2 ^ 500) (s * 2 ^ 500)
  rw [← sub_mul, abs_mul (t - s), abs_of_pos P] at a
  have b := h.2
  rw [abs_mul, abs_of_pos P] at b ⊢
  have c := abs_sub_abs_le_abs_sub t s
  have d := mul_le_mul_of_nonneg_right hs P.le
  have e := mul_nonneg (abs_nonneg s) P.le
  have f := mul_le_mul_of_nonneg_right c P.le
  generalize (2 : ℝ) ^ 500 = M at *
  rw [uu_eq] at *
  norm_num at b d ⊢
  linarith only [a, b, d, e, f]

/-- The cubic below `2^-28`. -/
private theorem cub {t s : ℝ} (h : |t| ≤ 1 / 2 ^ 28) (h1 : |t - s| ≤ |t| ^ 3 / 4) :
    |t - s| ≤ 1 / 2 ^ 57 * |s| := by
  have t0 := abs_nonneg t
  have a : |t| ^ 3 ≤ 1 / 2 ^ 56 * |t| := by
    have := pow_le_pow_left₀ t0 h 2
    have := mul_le_mul_of_nonneg_right this t0
    calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ ≤ (1 / 2 ^ 28) ^ 2 * |t| := this
      _ = _ := by norm_num
  have b := abs_sub_abs_le_abs_sub t s
  norm_num at a ⊢; linarith only [a, b, h1, t0, abs_nonneg s, abs_nonneg (t - s)]

theorem small_pi {x : ℝ} (h : |x| ≤ 1 / 2 ^ 30) : |Real.pi * x| ≤ 1 / 2 ^ 28 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  have := mul_le_mul Real.pi_lt_d2.le h (abs_nonneg _) (by norm_num)
  norm_num at this ⊢; linarith only [this]

private theorem sinh_cub {t : ℝ} (h : |t| ≤ 1 / 2 ^ 28) : |t - Real.sinh t| ≤ |t| ^ 3 / 4 := by
  have h1 : |t| ≤ 1 := h.trans (by norm_num)
  have a := Real.exp_bound h1 (n := 3) (by norm_num)
  have b := Real.exp_bound (x := -t) (by rwa [abs_neg]) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at a b
  rw [abs_neg] at b
  have t3 := pow_nonneg (abs_nonneg t) 3
  norm_num at a b
  rw [Real.sinh_eq]
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨b1, b2⟩ := abs_le.1 b
  rw [abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, t3]

/-- The two arms of `oddF`. -/
private theorem oddF_cases (f : Binary64 → Binary64) {x : Binary64} (a : Binary64) (hx : Fin64 x) :
    (|val x| ≤ 1 / 2 ^ 30 ∧ oddF f x a = d64 piW * (x * d64 wBig)) ∨
      (1 / 2 ^ 30 ≤ |val x| ∧ oddF f x a = f a * d64 wBig) := by
  obtain ⟨f1, v1⟩ := absF_spec hx
  have key : absF x < d64 wTiny ↔ |val x| < 1 / 2 ^ 30 := (F64.lt_iff f1 tiny_ok.1).trans (by rw [v1, tiny_ok.2])
  unfold oddF
  by_cases h : absF x < d64 wTiny
  · exact .inl ⟨(key.1 h).le, ite_eq_left (decide_eq_true h)⟩
  · exact .inr ⟨not_lt.1 fun k => h (key.2 k), ite_eq_right fun k => h (of_decide_eq_true k)⟩

theorem rel_oddsin {sp : Binary64 → Binary64} (hs : Mathri.Pi.SinPiSpec64 sp none) {x : Binary64}
    (hx : Fin64 x) : Rel (oddF sp x x) (Real.sin (Real.pi * val x) * 2 ^ 500) (245 / 100 * uu) ∧
      Rm 575 500 (Real.sin (Real.pi * val x) * 2 ^ 500) := by
  have P : (0 : ℝ) < 2 ^ 500 := by positivity
  have low : Rm 575 500 (Real.sin (Real.pi * val x) * 2 ^ 500) := by
    have up : |Real.sin (Real.pi * val x) * 2 ^ 500| ≤ 2 ^ 500 := by
      rw [abs_mul, abs_of_pos P]
      exact mul_le_of_le_one_left P.le (Real.abs_sin_le_one _)
    by_cases hi : ∃ n : ℤ, val x = n
    · obtain ⟨n, hn⟩ := hi
      exact .inl (by rw [hn, Mathri.Complex.Pi.sin_pi_int, zero_mul])
    · push Not at hi
      have a := Mathri.Complex.Pi.sin_pi_lower (F64.onGrid_val hx) hi
      have b := val_lower64 hx (fun h => hi 0 (by rw [h, Int.cast_zero]))
      have c : 1 / 2 ^ 1075 ≤ |Real.sin (Real.pi * val x)| := by
        refine le_trans (le_min ?_ ?_) a
        · refine le_trans ?_ (b.trans (by linarith only [abs_nonneg (val x)]))
          rw [zpow_neg, one_div]
          exact inv_anti₀ (by positivity) (by exact_mod_cast pow_le_pow_right₀ (by norm_num) (by norm_num))
        · rw [zpow_neg, one_div]
          exact inv_anti₀ (by positivity) (by exact_mod_cast pow_le_pow_right₀ (by norm_num) (by norm_num))
      refine .inr ⟨?_, up⟩
      rw [abs_mul, abs_of_pos P]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c P.le)
      rw [show (1075 : ℕ) = 575 + 500 by norm_num, pow_add]; field_simp
  refine ⟨?_, low⟩
  rcases oddF_cases sp x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    refine rel_to (lin hx h1).1 (cub (small_pi h1) ?_)
    by_cases h0 : Real.pi * val x = 0
    · rw [h0, Real.sin_zero]; simp
    · exact (sin_tiny h0).2.trans (by
        have := pow_nonneg (abs_nonneg (Real.pi * val x)) 3; linarith only [this])
  · rw [h2]
    have a := Mathri.Complex.Pi.rel_sinpi hs hx (.inr (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1))
    have bg : Rel (d64 wBig) ((2 : ℝ) ^ 500) 0 := by have := Rel.exact big_ok.1; rwa [big_ok.2] at this
    exact a.mul bg (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num) (low.nml (by norm_num) (by norm_num))
      (by rw [uu_eq]; norm_num)

/-! ## The hyperbolic factors -/

/-- `πy`, and the size of the hyperbolic functions there. -/
private theorem arg_pi {y : Binary64} (hy : Fin64 y) (h : |val y| ≤ 12) : Fin64 (d64 piW * y) ∧
    |val (d64 piW * y) - Real.pi * val y| ≤ 137 / 100 * uu * |Real.pi * val y| + halfSub ∧
    |Real.pi * val y| ≤ 377 / 10 ∧ |val (d64 piW * y)| ≤ 38 := by
  obtain ⟨fp, ep, p0⟩ := pi_ok
  have q := mul_le_mul Real.pi_lt_d4.le h (abs_nonneg _) (by norm_num)
  have T : |Real.pi * val y| ≤ 377 / 10 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; exact q.trans (by norm_num)
  have e := mul_rel (by norm_num) (show |val (d64 piW) - Real.pi| ≤ 36 / 100 * (1 / 2 ^ 53) * |Real.pi| by
    rw [abs_of_pos Real.pi_pos]; exact ep) (show |val y - val y| ≤ 0 * |val y| by simp)
  have a := abs_sub_abs_le_abs_sub (val (d64 piW) * val y) (Real.pi * val y)
  have s := half_small.2.1
  have t0 := abs_nonneg (Real.pi * val y)
  have b : |val (d64 piW) * val y| ≤ 3775 / 100 := by
    norm_num [-abs_mul] at e; linarith only [a, e, T]
  have f := F64.mul_fin fp hy (b.trans (le_trans (by norm_num) (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (10 : ℤ) ≤ 1023))))
  have r := rn_err (val (d64 piW) * val y)
  rw [← F64.mul_val f] at r
  have g := abs_sub_le (val (d64 piW * y)) (val (d64 piW) * val y) (Real.pi * val y)
  have d : |val (d64 piW * y) - Real.pi * val y| ≤ 137 / 100 * uu * |Real.pi * val y| + halfSub := by
    rw [uu_eq]; norm_num [-abs_mul] at e r ⊢; linarith only [g, e, r, a, t0]
  refine ⟨f, d, T, ?_⟩
  have k := abs_sub_abs_le_abs_sub (val (d64 piW * y)) (Real.pi * val y)
  rw [uu_eq] at d; norm_num [-abs_mul] at d s; linarith only [k, d, s, T]

private theorem cosh_38 {t : ℝ} (h : |t| ≤ 38) : Real.cosh t ≤ 2 ^ 55 :=
  (cosh_le_exp_abs t).trans (exp_le_two_pow 55 (h.trans (by norm_num)))

private theorem lt_1024 : (2 : ℝ) ^ 55 < 2 ^ 1024 := pow_lt_pow_right₀ (by norm_num) (by norm_num)

/-- `cosh` and `sinh` at `v` for `T`, `|v - T| ≤ d`. -/
private theorem hyp_near {v T d : ℝ} (h : |v - T| ≤ d) (hd : d ≤ 1 / 2 ^ 40) :
    |Real.cosh v - Real.cosh T| ≤ 1001 / 1000 * d * Real.cosh T ∧
      |Real.sinh v - Real.sinh T| ≤ 1001 / 1000 * d * Real.cosh T := by
  have a0 := abs_nonneg (v - T)
  obtain ⟨a, b⟩ := Mathri.Complex.Pi.hyp_add (h := T) (d := v - T) (h.trans (hd.trans (by norm_num)))
  rw [add_sub_cancel] at a b
  have c0 := Real.cosh_pos T
  have q : 2 * (v - T) ^ 2 ≤ 1 / 1000 * d := by
    rw [← sq_abs, pow_two]
    have := mul_le_mul h (h.trans hd) a0 (a0.trans h)
    norm_num at this ⊢; linarith only [this, a0, h]
  have q' := mul_le_mul_of_nonneg_right q c0.le
  have k : ∀ {s : ℝ}, |s| ≤ Real.cosh T → |s * (v - T)| ≤ d * Real.cosh T := fun hs => by
    rw [abs_mul, mul_comm]; exact mul_le_mul h hs (abs_nonneg _) (a0.trans h)
  have s1 := k (s := Real.sinh T) (abs_sinh_le_cosh T)
  have s2 := k (s := Real.cosh T) (by rw [abs_of_pos c0])
  have t1 := abs_sub_le (Real.cosh v) (Real.cosh T + Real.sinh T * (v - T)) (Real.cosh T)
  have t2 := abs_sub_le (Real.sinh v) (Real.sinh T + Real.cosh T * (v - T)) (Real.sinh T)
  rw [add_sub_cancel_left] at t1 t2
  constructor
  · linarith only [t1, b, s1, q']
  · linarith only [t2, a, s2, q']

theorem rel_ch {ch : Binary64 → Binary64} (hc : Mathri.Sinh.CoshSpec64CR ch) {y : Binary64}
    (hy : Fin64 y) (h : |val y| ≤ 12) : Rel (ch (d64 piW * y)) (Real.cosh (Real.pi * val y))
      ((11 / 10 + 432 / 100 * |val y|) * uu) ∧ Rm 0 55 (Real.cosh (Real.pi * val y)) := by
  obtain ⟨f, d, T, v⟩ := arg_pi hy h
  have c0 := Real.cosh_pos (Real.pi * val y)
  have c1 := cosh_38 (T.trans (by norm_num))
  refine ⟨⟨?_, ?_⟩, .inr ?_⟩
  · exact (rel_cosh hc f ((cosh_38 v).trans_lt lt_1024)).1
  · have a := (rel_cosh hc f ((cosh_38 v).trans_lt lt_1024)).2
    have s := half_small.2.1
    have d1 : |val (d64 piW * y) - Real.pi * val y| ≤ (431 / 100 * |val y| + 1 / 100) * uu := by
      rw [abs_mul, abs_of_pos Real.pi_pos] at d
      have p := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (abs_nonneg (val y))
      rw [uu_eq] at d ⊢; norm_num [-abs_mul] at d s p ⊢
      linarith only [d, s, p, abs_nonneg (val y)]
    have n := (hyp_near d1 (by rw [uu_eq]; norm_num; linarith only [h])).1
    rw [abs_of_pos (Real.cosh_pos _)] at a
    rw [abs_of_pos c0]
    have t := abs_sub_le (val (ch (d64 piW * y))) (Real.cosh (val (d64 piW * y))) (Real.cosh (Real.pi * val y))
    have t' := (abs_le.1 n).2
    have yc := mul_nonneg (abs_nonneg (val y)) c0.le
    have yc' := mul_le_mul_of_nonneg_right h c0.le
    rw [uu_eq] at *
    norm_num at a n t' ⊢
    linarith only [a, n, t', t, yc, yc', c0]
  · rw [abs_of_pos c0, pow_zero, div_one]; exact ⟨Real.one_le_cosh _, c1⟩

theorem rel_oddsinh {sh : Binary64 → Binary64} (hs : Mathri.Sinh.SinhSpec64CR sh) {y : Binary64}
    (hy : Fin64 y) (h : |val y| ≤ 12) (h0 : val y ≠ 0) :
    Rel (oddF sh y (d64 piW * y)) (Real.sinh (Real.pi * val y) * 2 ^ 500)
      ((345 / 100 + 432 / 100 * |val y|) * uu) ∧
    1 / 2 ^ 574 ≤ |Real.sinh (Real.pi * val y) * 2 ^ 500| ∧
      |Real.sinh (Real.pi * val y) * 2 ^ 500| ≤ 2 ^ 555 := by
  have P : (0 : ℝ) < 2 ^ 500 := by positivity
  obtain ⟨f, d, T, v⟩ := arg_pi hy h
  have ge := abs_le_abs_sinh (Real.pi * val y)
  have c1 := cosh_38 (T.trans (by norm_num))
  have up : |Real.sinh (Real.pi * val y) * 2 ^ 500| ≤ 2 ^ 555 := by
    rw [abs_mul, abs_of_pos P, show (555 : ℕ) = 55 + 500 by norm_num, pow_add]
    exact mul_le_mul_of_nonneg_right ((abs_sinh_le_cosh _).trans c1) P.le
  have lo : 1 / 2 ^ 574 ≤ |Real.sinh (Real.pi * val y) * 2 ^ 500| := by
    have a := val_lower64 hy h0
    have b : |val y| ≤ |Real.pi * val y| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])
    rw [abs_mul, abs_of_pos P]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((a.trans b).trans ge) P.le)
    rw [zpow_neg, show (1074 : ℤ) = ((574 + 500 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add]; field_simp
  refine ⟨?_, lo, up⟩
  have y0 := abs_nonneg (val y)
  rcases oddF_cases sh (d64 piW * y) hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    refine (rel_to (lin hy h1).1 (cub (small_pi h1) (sinh_cub (small_pi h1)))).mono ?_
    rw [uu_eq]; norm_num; linarith only [y0]
  · rw [h2]
    have s := half_small.2.1
    have a := rel_sinh hs f ((abs_sinh_le_cosh _).trans_lt ((cosh_38 v).trans_lt lt_1024))
    have t1 : 1 / 2 ^ 30 ≤ |Real.pi * val y| := by
      refine h1.trans ?_
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])
    have d1 : |val (d64 piW * y) - Real.pi * val y| ≤ 1371 / 1000 * uu * |Real.pi * val y| := by
      rw [uu_eq] at d ⊢; norm_num [-abs_mul] at d s t1 ⊢
      linarith only [d, s, t1]
    have n := (hyp_near d1 (by rw [uu_eq]; norm_num [-abs_mul]; linarith only [T])).2
    have mc := Mathri.Complex.Pi.mul_cosh_le (Real.pi * val y)
    have s0 := abs_nonneg (Real.sinh (Real.pi * val y))
    have pe : |Real.pi * val y| ≤ 31416 / 10000 * |val y| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_right (Real.pi_lt_d4.le.trans (by norm_num)) y0
    have n' : |Real.sinh (val (d64 piW * y)) - Real.sinh (Real.pi * val y)| ≤
        (1373 / 1000 + 4313 / 1000 * |val y|) * uu * |Real.sinh (Real.pi * val y)| := by
      have := mul_le_mul_of_nonneg_right pe s0
      rw [uu_eq] at n ⊢; norm_num [-abs_mul] at n ⊢
      linarith only [n, mc, this, s0, mul_nonneg y0 s0]
    have r : Rel (sh (d64 piW * y)) (Real.sinh (Real.pi * val y)) ((2374 / 1000 + 4314 / 1000 * |val y|) * uu) := by
      refine ⟨a.1, ?_⟩
      have t := abs_sub_le (val (sh (d64 piW * y))) (Real.sinh (val (d64 piW * y))) (Real.sinh (Real.pi * val y))
      have t' := abs_sub_abs_le_abs_sub (Real.sinh (val (d64 piW * y))) (Real.sinh (Real.pi * val y))
      have a2 := a.2
      have yc := mul_nonneg y0 s0
      have yc' := mul_le_mul_of_nonneg_right h s0
      rw [uu_eq] at *
      norm_num at a2 n' ⊢
      linarith only [a2, n', t', t, yc, yc', s0]
    have bg : Rel (d64 wBig) ((2 : ℝ) ^ 500) 0 := by have := Rel.exact big_ok.1; rwa [big_ok.2] at this
    refine r.mul bg (by rw [uu_eq]; positivity) (by rw [uu_eq]; norm_num; linarith only [h])
      (Rm.nml (.inr ⟨lo, up⟩) (by norm_num) (by norm_num)) (by rw [uu_eq]; norm_num; linarith only [h, y0])

end Mathri.Complex.Tgamma.F64
