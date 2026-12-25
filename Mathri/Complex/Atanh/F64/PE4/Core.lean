/-
The two parts of `mathri_catanh_pe4` off the poles and cuts, each in three regions of the binary64
plane, against the parts of `atanhC`:

- *far*, a part from `2^200` up: `re = ((x / 4) / H) / H` with `H` the length of `(x + iy) / 2`, and
  `im = ±π/2`;
- *near* a pole, `|x| = 1` and `|y| < 2^-300`: `re = ±(log 2 - log |y|) / 2`, `im = ±π/4`;
- elsewhere the terms of `Mathri.Complex.Atanh.Core`.
-/
module

public import Mathri.Complex.Atanh.F64.PE4.Region
import Mathri.Complex.Atanh.Spec
import Mathri.F64.Exact
import Mathri.F64.Result
import Mathri.F64.Ovf
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Complex.Atanh.F64.PE4

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

section
variable {x y : Binary64}

private theorem halves (hx : Fin64 x) {w : ℕ} {r : ℝ} (hw : Fin64 (d64 w) ∧ val (d64 w) = r)
    (hr : |r| ≤ 1) : Fin64 (x * d64 w) ∧ |val (x * d64 w) - val x * r| ≤
      2 ^ (-53 : ℤ) * |val x * r| + 2 ^ (-1074 : ℤ) := by
  have h : |val x * val (d64 w)| ≤ |val x| := by
    rw [hw.2, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hr
  have hf := Mathri.F64.mul_fin_max hx hw.1
    (h.trans (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx))
  have := rn_abs_err ⟨hf, F64.mul_val hf⟩
  rw [hw.2] at this
  exact ⟨hf, this⟩

/-- `H`, the length of `(x + iy) / 2`. -/
private theorem hyp_ok {h : Binary64 → Binary64 → Binary64} (hh : Hypot.HypotSpec64CR h)
    (hx : Fin64 x) (hy : Fin64 y)
    (hf : (2 : ℝ) ^ 200 ≤ |val x| ∨ (2 : ℝ) ^ 200 ≤ |val y|) :
    Rel (h (x * d64 0x3fe0000000000000) (y * d64 0x3fe0000000000000))
      (√(val x ^ 2 + val y ^ 2) / 2) (28 / 10 * 2 ^ (-53 : ℤ)) := by
  obtain ⟨f1, e1⟩ := halves hx half_spec (by norm_num)
  obtain ⟨f2, e2⟩ := halves hy half_spec (by norm_num)
  set X := x * d64 0x3fe0000000000000
  set Y := y * d64 0x3fe0000000000000
  set σ := √(val x ^ 2 + val y ^ 2) with hσ
  have hxσ : |val x| ≤ σ := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hyσ : |val y| ≤ σ := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hσ1 : (2 : ℝ) ^ 200 ≤ σ := hf.elim (·.trans hxσ) (·.trans hyσ)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  -- the triangle inequality in `ℂ`
  have hnorm : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := fun a b => by
    rw [Complex.norm_def, Complex.normSq_mk, pow_two, pow_two]
  have hsum : |val x| + |val y| ≤ 142 / 100 * σ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hσ, Real.sq_sqrt (by positivity)]
    have h1 := two_mul_le_add_sq |val x| |val y|
    rw [sq_abs, sq_abs] at h1
    have e : (|val x| + |val y|) ^ 2 = val x ^ 2 + val y ^ 2 + 2 * |val x| * |val y| := by
      rw [add_sq, sq_abs, sq_abs]; ring
    rw [e]
    have h2 := sq_nonneg (val x)
    have h3 := sq_nonneg (val y)
    norm_num
    linarith only [h1, h2, h3]
  have hN : |Hypot.norm (val X) (val Y) - σ / 2| ≤ 145 / 100 * 2 ^ (-53 : ℤ) * (σ / 2) := by
    have e : σ / 2 = ‖(⟨val x * (1 / 2), val y * (1 / 2)⟩ : ℂ)‖ := by
      rw [hnorm, hσ, mul_pow, mul_pow, ← add_mul, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]; ring
    have h1 := abs_norm_sub_norm_le (⟨val X, val Y⟩ : ℂ) ⟨val x * (1 / 2), val y * (1 / 2)⟩
    have h2 := Complex.norm_le_abs_re_add_abs_im
      ((⟨val X, val Y⟩ : ℂ) - ⟨val x * (1 / 2), val y * (1 / 2)⟩)
    rw [hnorm, ← e] at h1
    have h3 : |val X - val x * (1 / 2)| + |val Y - val y * (1 / 2)| ≤
        145 / 100 * 2 ^ (-53 : ℤ) * (σ / 2) := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at e1 e2
      have h4 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
      have h5 : (2 : ℝ) * 2 ^ (-1074 : ℤ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) * σ := by
        have a1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ (-100 : ℤ) := p_le (by norm_num)
        have a2 : (1 : ℝ) ≤ σ := le_trans (by norm_num) hσ1
        have a3 := mul_le_mul_of_nonneg_left a2
          (show (0 : ℝ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) by positivity)
        have a4 : (2 : ℝ) * 2 ^ (-100 : ℤ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) * 1 := by norm_num
        exact (mul_le_mul_of_nonneg_left a1 zero_le_two).trans (a4.trans a3)
      have h6 : ∀ {p q a b u e s : ℝ}, p ≤ u * (a * (1 / 2)) + e → q ≤ u * (b * (1 / 2)) + e →
          u * (a + b) ≤ u * (142 / 100 * s) → 2 * e ≤ 1 / 100 * u * s →
          p + q ≤ 145 / 100 * u * (s / 2) + (-(5 / 1000) * u * s) := by
        intro p q a b u e s h1 h2 h3 h4; linarith only [h1, h2, h3, h4]
      refine (h6 e1 e2 h4 h5).trans (add_le_of_nonpos_right ?_)
      have := mul_nonneg (show (0 : ℝ) ≤ 5 / 1000 * 2 ^ (-53 : ℤ) by positivity) hσ0.le
      rw [neg_mul, neg_mul]; exact neg_nonpos.2 this
    exact h1.trans (h2.trans h3)
  have hσmax : σ ≤ 142 / 100 * 2 ^ (1024 : ℤ) := by
    have b : ∀ {z : Binary64}, Fin64 z → |val z| ≤ 2 ^ (1024 : ℤ) := fun {z} hz => by
      refine (Formats.BinaryInterchange.Model.abs_toReal_le_posMaxFinite_of_isFinite _ hz).trans
        (le_of_eq_of_le F64.posMax_eq ?_)
      rw [show (2 : ℝ) ^ (1024 : ℤ) = 2 ^ (971 : ℤ) * 2 ^ (53 : ℤ) by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num, mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    rw [hσ]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (b hx) 2
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (b hy) 2
    rw [sq_abs] at h1 h2
    have h3 := sq_nonneg ((2 : ℝ) ^ (1024 : ℤ))
    rw [mul_pow]
    generalize ((2 : ℝ) ^ (1024 : ℤ)) ^ 2 = q at *
    norm_num
    linarith only [h1, h2, h3]
  have hNb := abs_le.1 (hN.trans (mul_le_mul_of_nonneg_right
    (show 145 / 100 * (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 by norm_num) (by positivity)))
  have hlt : Hypot.norm (val X) (val Y) < F64.ovf64 := by
    have e : F64.ovf64 = 2 ^ (1024 : ℤ) - 2 ^ (970 : ℤ) := by rw [F64.ovf64, ← zpow_natCast, ← zpow_natCast]; rfl
    have h3 : (2 : ℝ) ^ (970 : ℤ) * 100 ≤ 2 ^ (1024 : ℤ) := by
      rw [show (1024 : ℤ) = 970 + 54 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    have h4 : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
    rw [e]
    generalize (2 : ℝ) ^ (1024 : ℤ) = q at *
    generalize (2 : ℝ) ^ (970 : ℤ) = r at *
    linarith only [hNb.2, hσmax, h3, h4]
  have hr := hh.1 X Y f1 f2 hlt
  have hN' : |Hypot.norm (val X) (val Y) - σ / 2| ≤ 145 / 100 * 2 ^ (-53 : ℤ) * |σ / 2| := by
    rwa [abs_of_pos (show 0 < σ / 2 by positivity)]
  refine ⟨hr.1, ?_⟩
  rw [hr.2]
  refine (rel_round hN' (.inr ?_)).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have h5 : (1 : ℝ) ≤ Hypot.norm (val X) (val Y) := by
    have : (100 : ℝ) ≤ σ := le_trans (by norm_num) hσ1
    linarith only [hNb.1, this]
  rw [abs_of_pos (by linarith only [h5])]
  refine le_trans ?_ h5
  rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)

private theorem quarter_spec : Fin64 (d64 0x3fd0000000000000) ∧ val (d64 0x3fd0000000000000) = 1 / 4 :=
  spec (q := 1 / 4) (by decide +kernel) (by norm_num)

/-- The real part, far. -/
private theorem farRe_close {h : Binary64 → Binary64 → Binary64} (hh : Hypot.HypotSpec64CR h)
    (hx : Fin64 x) (hy : Fin64 y)
    (hf : (2 : ℝ) ^ 200 ≤ |val x| ∨ (2 : ℝ) ^ 200 ≤ |val y|) :
    Near (farRe h x y) (atanhC ⟨val x, val y⟩).re := by
  have hH := hyp_ok hh hx hy hf
  obtain ⟨fX, eX⟩ := halves hx quarter_spec (by norm_num)
  have hS0 : 0 ≤ val x ^ 2 + val y ^ 2 := by positivity
  set σ := √(val x ^ 2 + val y ^ 2) with hσ
  have hxσ : |val x| ≤ σ := Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hyσ : |val y| ≤ σ := Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hσ1 : (2 : ℝ) ^ 200 ≤ σ := hf.elim (·.trans hxσ) (·.trans hyσ)
  have hσ2 : (400 : ℝ) ≤ σ := le_trans (by norm_num) hσ1
  have hs : (200 : ℝ) ≤ |σ / 2| := by
    rw [abs_of_pos (by linarith only [hσ2])]; linarith only [hσ2]
  have b1 : |val x * (1 / 4) / (σ / 2)| ≤ 1 := by
    rw [abs_div]
    refine div_le_one_of_le₀ ?_ (abs_nonneg _)
    rw [abs_mul, abs_of_pos (show 0 < σ / 2 by linarith only [hσ2]),
      abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)]
    linarith only [hxσ, hσ2]
  have he : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 := by rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
  have he0 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
  obtain ⟨f1, e1⟩ := div_step fX eX hH hs (by positivity) (by norm_num) (by positivity)
    (by norm_num) he0 he b1
  obtain ⟨f2, e2⟩ := div_step (k := 5 * 2 ^ (-53 : ℤ)) (j := 2 * 2 ^ (-1074 : ℤ)) f1
    (e1.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
      (by linarith only [he0]))) hH hs (by positivity) (by norm_num) (by positivity) (by norm_num)
    (by positivity) (by
      rw [show (2 : ℝ) * 2 ^ (-1074 : ℤ) = 2 ^ (-1073 : ℤ) by
        rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (by norm_num), zpow_one],
        ← zpow_zero (2 : ℝ)]
      exact p_le (by norm_num)) (by
      rw [abs_div]; exact div_le_one_of_le₀ (b1.trans (le_trans (by norm_num) hs)) (abs_nonneg _))
  -- the value
  have hσ0 : σ ≠ 0 := by linarith only [hσ2]
  have eq : val x * (1 / 4) / (σ / 2) / (σ / 2) = val x / (val x ^ 2 + val y ^ 2) := by
    rw [← Real.sq_sqrt hS0, ← hσ]; field_simp; ring
  rw [eq] at e2
  have hne : ¬ (|val x| = 1 ∧ val y = 0) := by
    rintro ⟨h1, h2⟩
    rw [h1, h2, abs_zero] at hf
    rcases hf with h | h <;> exact absurd h (by norm_num)
  have hr := far_re (y := val y) (abs_nonneg (val x)) hf
  rw [sq_abs] at hr
  set P := (atanhC ⟨val x, val y⟩).re with hP
  have eP : P = (if val x < 0 then -1 else 1) *
      (Real.log (1 + 4 * |val x| / ((1 - |val x|) ^ 2 + val y ^ 2)) / 4) := by
    rw [hP, atanhC_re hne, reA, qA]
  have eQ : val x / (val x ^ 2 + val y ^ 2) = (if val x < 0 then -1 else 1) *
      (|val x| / (val x ^ 2 + val y ^ 2)) := by
    by_cases h : val x < 0
    · rw [ite_eq_left h, abs_of_neg h]; ring
    · rw [ite_eq_right h, abs_of_nonneg (not_lt.1 h)]; ring
  have hQ : |val x / (val x ^ 2 + val y ^ 2) - P| ≤
      1 / 2 ^ 60 * |val x / (val x ^ 2 + val y ^ 2)| := by
    rw [eP, eQ, ← mul_sub, abs_sgn, abs_sgn, abs_sub_comm,
      abs_of_nonneg (a := |val x| / (val x ^ 2 + val y ^ 2)) (by positivity)]
    exact hr
  set Q := val x / (val x ^ 2 + val y ^ 2)
  have hQP : |Q| ≤ 101 / 100 * |P| := by
    have h1 := abs_sub_abs_le_abs_sub Q P
    have h2 := mul_le_mul_of_nonneg_right (show 1 / (2 : ℝ) ^ 60 ≤ 1 / 1000 by norm_num)
      (abs_nonneg Q)
    linarith only [h1, h2, hQ]
  refine near_of (k := 10) (j := 2) f2 ?_ (by norm_num) zero_le_two (by norm_num)
  have h1 := abs_add_le (val (farRe h x y) - Q) (Q - P)
  rw [sub_add_sub_cancel] at h1
  have h2 : (101 / 100 * (5 * 2 ^ (-53 : ℤ) + 28 / 10 * 2 ^ (-53 : ℤ)) + 11 / 10 * 2 ^ (-53 : ℤ)) *
      |Q| + 1 / 2 ^ 60 * |Q| ≤ 99 / 10 * 2 ^ (-53 : ℤ) * |Q| := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hQP (show (0 : ℝ) ≤ 99 / 10 * 2 ^ (-53 : ℤ) by positivity)
  have h4 := mul_nonneg (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) (abs_nonneg P)
  have e2' : |val (farRe h x y) - Q| ≤ (101 / 100 * (5 * 2 ^ (-53 : ℤ) + 28 / 10 * 2 ^ (-53 : ℤ)) +
      11 / 10 * 2 ^ (-53 : ℤ)) * |Q| + (1 / 50 * (2 * 2 ^ (-1074 : ℤ)) + 2 ^ (-1074 : ℤ)) := e2
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 1 / 2 ^ 60 by positivity) (abs_nonneg Q)
  have h6 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
  generalize 1 / (2 : ℝ) ^ 60 = z at *
  zlin [h1, hQ, h2, h3, h4, h5, h6, e2']

private theorem ln2_spec : Fin64 (d64 0x3fe62e42fefa39ef) ∧
    |val (d64 0x3fe62e42fefa39ef) - Real.log 2| ≤ 2 ^ (-53 : ℤ) := by
  have h := spec (w := 0x3fe62e42fefa39ef) (q := 6243314768165359 / 9007199254740992)
    (by decide +kernel) rfl
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have n1 : (6243314768165359 / 9007199254740992 : ℝ) - (Mathri.Real.ln2Lo : ℚ) ≤
      2 ^ (-53 : ℤ) := by
    unfold Mathri.Real.ln2Lo; push_cast; norm_num
  have n2 : -2 ^ (-53 : ℤ) ≤ (6243314768165359 / 9007199254740992 : ℝ) -
      (Mathri.Real.ln2Hi : ℚ) := by
    unfold Mathri.Real.ln2Hi; push_cast; norm_num
  refine ⟨h.1, ?_⟩
  rw [h.2, abs_le]; push_cast
  constructor <;> linarith only [h1, h2, n1, n2]

/-- `log |y|` near the pole. -/
private theorem log_range (hy : Fin64 y) (h0 : val y ≠ 0) (h : |val y| < 2 ^ (-300 : ℤ)) :
    -(1074 : ℝ) ≤ Real.log |val y| ∧ Real.log |val y| ≤ -200 := by
  have hp := abs_pos.2 h0
  have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ |val y| := by
    obtain ⟨m, e, hm, -, he⟩ := F64.onGrid_val hy
    have hm0 : m ≠ 0 := by rintro rfl; rw [hm] at h0; simp at h0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm0
    rw [hm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    exact (p_le he).trans (le_mul_of_one_le_left (by positivity) h1)
  have h2 := Real.log_le_log (by positivity) h1
  have h3 := Real.log_le_log hp h.le
  rw [Real.log_zpow] at h2 h3
  have h4 := Real.log_two_gt_d9
  have h5 := Real.log_two_lt_d9
  push_cast at h2 h3
  constructor
  · linarith only [h2, h5]
  · linarith only [h3, h4]

/-- The real part, near a pole. -/
private theorem nearRe_close {lg : Binary64 → Binary64} (hl : Log.LogSpec64CR lg) (hx : Fin64 x)
    (hy : Fin64 y) (h0 : val y ≠ 0) (h : |val x| = 1 ∧ |val y| < 2 ^ (-300 : ℤ)) :
    Near (nearRe lg x y) (atanhC ⟨val x, val y⟩).re := by
  obtain ⟨fb, vb⟩ := aF_spec hy
  obtain ⟨r1, r2⟩ := log_range hy h0 h.2
  have hlg := hl.1 _ fb (by rw [vb]; exact abs_pos.2 h0)
  rw [vb] at hlg
  have e1 := rn_abs_err hlg
  obtain ⟨f2, e2⟩ := ln2_spec
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  set L := Real.log |val y| with hL
  set P := Real.log 2 - L with hP
  have hP200 : 200 ≤ P := by rw [hP]; linarith only [r2, l1]
  have hP2k : P ≤ 1100 := by rw [hP]; linarith only [r1, l2]
  have he : (2 : ℝ) ^ (-1074 : ℤ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) :=
    (p_le (by norm_num : (-1074 : ℤ) ≤ -100)).trans (by norm_num)
  have hu : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  have hz : |val (d64 0x3fe62e42fefa39ef) - val (lg (aF y)) - P| ≤
      11 / 10 * 2 ^ (-53 : ℤ) * |P| := by
    have h3 := abs_sub (val (d64 0x3fe62e42fefa39ef) - Real.log 2) (val (lg (aF y)) - L)
    have e : val (d64 0x3fe62e42fefa39ef) - val (lg (aF y)) - P =
        val (d64 0x3fe62e42fefa39ef) - Real.log 2 - (val (lg (aF y)) - L) := by rw [hP]; ring
    rw [e, abs_of_pos (show 0 < P by linarith only [hP200])]
    rw [abs_of_neg (show L < 0 by linarith only [r2])] at e1
    have h4 := mul_le_mul_of_nonneg_left (show -L ≤ P by rw [hP]; linarith only [l1]) hu.le
    have h5 := mul_le_mul_of_nonneg_left hP200 hu.le
    clear_value P L
    generalize (2 : ℝ) ^ (-1074 : ℤ) = w at *
    zlin [h3, h4, h5, e1, e2, he, hu]
  have rP : Rel (d64 0x3fe62e42fefa39ef - lg (aF y)) P (22 / 10 * 2 ^ (-53 : ℤ)) := by
    refine .of_op (by norm_num) hz (.inr ?_)
      (fun h => ⟨F64.sub_fin f2 hlg.1 h, F64.sub_val (F64.sub_fin f2 hlg.1 h)⟩) (by norm_num)
    unfold Nml
    rw [abs_of_pos (show 0 < P by linarith only [hP200])]
    refine ⟨le_trans ?_ (le_trans (by norm_num : (1 : ℝ) ≤ 200) hP200), hP2k.trans ?_⟩
    · rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
    · exact le_trans (by norm_num : (1100 : ℝ) ≤ 2 ^ (20 : ℤ)) (p_le (by norm_num))
  have hs : Fin64 (sgnW 0xbfe0000000000000 0x3fe0000000000000 x) ∧
      val (sgnW 0xbfe0000000000000 0x3fe0000000000000 x) =
        (if val x < 0 then -1 else 1) * (1 / 2) :=
    sgnW_spec hx (spec (q := -1 / 2) (by decide +kernel) (by norm_num))
      (spec (q := 1 / 2) (by decide +kernel) (by norm_num))
  have h3 := scale_ok hs.1 (by rw [hs.2, abs_sgn]; norm_num) (k := 22 / 10 * 2 ^ (-53 : ℤ)) (j := 0)
    (by norm_num) le_rfl ⟨rP.1, by simpa using rP.2⟩
  rw [hs.2] at h3
  -- the value
  have hn := near_re h0 (h.2.le.trans (by
    rw [one_div, ← zpow_natCast, ← zpow_neg]; exact p_le (by norm_num)))
  set V := (atanhC ⟨val x, val y⟩).re with hV
  have eV : V = (if val x < 0 then -1 else 1) *
      (Real.log (1 + 4 * 1 / ((1 - 1) ^ 2 + val y ^ 2)) / 4) := by
    rw [hV, atanhC_re (fun h' => h0 h'.2), reA, qA, h.1]
  have hQ : |P * ((if val x < 0 then -1 else 1) * (1 / 2)) - V| ≤ 1 / 2 ^ 100 := by
    rw [eV, show ∀ s p q : ℝ, p * (s * (1 / 2)) - s * q = s * (p / 2 - q) by intros; ring,
      abs_sgn, abs_sub_comm]
    exact hn
  have hPv : |P * ((if val x < 0 then -1 else 1) * (1 / 2))| = P / 2 := by
    rw [show ∀ s p : ℝ, p * (s * (1 / 2)) = s * (p / 2) by intros; ring, abs_sgn,
      abs_of_pos (by linarith only [hP200])]
  rw [hPv] at h3
  set M := P * ((if val x < 0 then -1 else 1) * (1 / 2))
  have h4 := abs_sub_abs_le_abs_sub M V
  rw [hPv] at h4
  have h5 := abs_add_le (val (nearRe lg x y) - M) (M - V)
  rw [sub_add_sub_cancel] at h5
  have h6 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 100 * 2 ^ (-53 : ℤ) := by norm_num
  have h7 : (1 : ℝ) / 2 ^ 100 ≤ 1 := by norm_num
  have h8 := mul_le_mul_of_nonneg_left (show P / 2 ≤ |V| + 1 by linarith only [h4, h7, hQ]) hu.le
  have h9 := mul_le_mul_of_nonneg_left (show (50 : ℝ) ≤ |V| by linarith only [h4, h7, hQ, hP200])
    hu.le
  have h10 : |val (nearRe lg x y) - M| ≤ (22 / 10 * 2 ^ (-53 : ℤ) + 101 / 100 * 2 ^ (-53 : ℤ)) *
    (P / 2) + (1 + 0) * 2 ^ (-1074 : ℤ) := h3.2
  refine near_of (k := 4) (j := 1) h3.1 ?_ (by norm_num) zero_le_one (by norm_num)
  have h11 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
  generalize 1 / (2 : ℝ) ^ 100 = z at *
  zlin [h5, h6, h8, h9, h10, h11, hQ, hu]

/-- **The real part**, off the poles. -/
theorem re_near {l lg : Binary64 → Binary64} {h : Binary64 → Binary64 → Binary64}
    (hl : Log1p.Log1pSpec64CR l) (hlg : Log.LogSpec64CR lg) (hh : Hypot.HypotSpec64CR h)
    (hx : Fin64 x) (hy : Fin64 y) (h0 : ¬ (|val x| = 1 ∧ val y = 0)) :
    Near (reR l lg h x y) (atanhC ⟨val x, val y⟩).re := by
  unfold reR
  by_cases h1 : far (aF x) (aF y) = true
  · rw [ite_eq_left h1]; exact farRe_close hh hx hy ((far_iff hx hy).1 h1)
  rw [ite_eq_right h1]
  by_cases h2 : near (aF x) (aF y) = true
  · have h3 := (near_iff hx hy).1 h2
    rw [ite_eq_left h2]; exact nearRe_close hlg hx hy (fun h => h0 ⟨h3.1, h⟩) h3
  rw [ite_eq_right h2]
  have hs : Fin64 (sgnW 0xbfd0000000000000 0x3fd0000000000000 x) ∧
      val (sgnW 0xbfd0000000000000 0x3fd0000000000000 x) =
        (if val x < 0 then -1 else 1) * (1 / 4) :=
    sgnW_spec hx (spec (q := -1 / 4) (by decide +kernel) (by norm_num)) quarter_spec
  have := reW_ok hl (dom hx hy h1 h2) hs.1 (aF_spec hx).2.symm (hs.2.trans (by ring))
  exact near_of this.1 this.2 (by norm_num) (by norm_num) (by norm_num)

private theorem const_close {w : Binary64} {s c A : ℝ} (hs : |s| = 1) (hw : Fin64 w)
    {r : ℝ} (hv : val w = s * r) (hr : |r - c| ≤ 2 ^ (-53 : ℤ)) (hA : |A - c| ≤ 2 ^ (-53 : ℤ))
    (hc : 1 / 2 ≤ c) : Near w (s * A) := by
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 100 := by norm_num
  have hA0 : 1 / 4 ≤ A := by linarith only [(abs_le.1 (hA.trans hu)).1, hc]
  refine near_of (k := 8) (j := 0) hw ?_ (by norm_num) le_rfl (by norm_num)
  rw [hv, ← mul_sub, abs_mul, abs_mul, hs, one_mul, one_mul,
    abs_of_nonneg (a := A) (by linarith only [hA0])]
  have h1 := abs_sub (r - c) (A - c)
  rw [sub_sub_sub_cancel_right] at h1
  have h2 := mul_le_mul_of_nonneg_left hA0 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  rw [zero_mul, add_zero]
  zlin [h1, h2, hr, hA]

/-- **The imaginary part**, for `y ≠ 0`. -/
theorem im_near {t : Binary64 → Binary64 → Binary64} (ht : Atan2.Atan2Spec64CR t)
    (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) :
    Near (imR t x y) (atanhC ⟨val x, val y⟩).im := by
  have hpi := Real.pi_gt_d20
  have hpi' := Real.pi_lt_d20
  have eV : (atanhC ⟨val x, val y⟩).im = (if val y < 0 then -1 else 1) *
      (ang ((1 - |val x|) * (1 + |val x|) - val y ^ 2) (2 * |val y|) / 2) := by
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [atanhC_im_neg hn, ite_eq_left hn, abs_of_neg hn]; ring
    · rw [atanhC_im hp, ite_eq_right (not_lt.2 hp.le), abs_of_pos hp]; ring
  have hsg : |(if val y < 0 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> norm_num
  unfold imR
  by_cases h1 : far (aF x) (aF y) = true
  · rw [ite_eq_left h1, eV]
    have hs := sgnW_spec (m := 0xbff921fb54442d18) (p := 0x3ff921fb54442d18)
      (r := 884279719003555 / 562949953421312) hy
      (spec (q := -884279719003555 / 562949953421312) (by decide +kernel) (by norm_num))
      (spec (q := 884279719003555 / 562949953421312) (by decide +kernel) (by norm_num))
    refine const_close (c := Real.pi / 2) hsg hs.1 hs.2 ?_ ?_ (by linarith only [hpi])
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [hpi, hpi']
    · have := far_ang (abs_nonneg (val x)) h0 ((far_iff hx hy).1 h1)
      rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
      exact this.trans (by norm_num)
  rw [ite_eq_right h1]
  by_cases h2 : near (aF x) (aF y) = true
  · obtain ⟨h3, h4⟩ := (near_iff hx hy).1 h2
    rw [ite_eq_left h2, eV, h3]
    have hs := sgnW_spec (m := 0xbfe921fb54442d18) (p := 0x3fe921fb54442d18)
      (r := 884279719003555 / 1125899906842624) hy
      (spec (q := -884279719003555 / 1125899906842624) (by decide +kernel) (by norm_num))
      (spec (q := 884279719003555 / 1125899906842624) (by decide +kernel) (by norm_num))
    refine const_close (c := Real.pi / 4) hsg hs.1 hs.2 ?_ ?_ (by linarith only [hpi])
    · rw [abs_le]; constructor <;> norm_num <;> linarith only [hpi, hpi']
    · have := near_ang h0 (h4.le.trans (by
        rw [one_div, ← zpow_natCast, ← zpow_neg]; exact p_le (by norm_num)))
      rw [show Real.pi / 4 = Real.pi / 2 / 2 by ring, ← sub_div, abs_div,
        abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
      exact this.trans (by norm_num)
  rw [ite_eq_right h2]
  have := imW_ok ht (dom hx hy h1 h2) h0 (aF_spec hx).2.symm
  exact near_of this.1 this.2 (by norm_num) (by norm_num) (by norm_num)

end

theorem re_close {l lg : Binary64 → Binary64} {h : Binary64 → Binary64 → Binary64}
    {x y : Binary64}
    (hl : Log1p.Log1pSpec64CR l) (hlg : Log.LogSpec64CR lg) (hh : Hypot.HypotSpec64CR h)
    (hx : Fin64 x) (hy : Fin64 y) (h0 : ¬ (|val x| = 1 ∧ val y = 0)) :
    F64.Close64 (reR l lg h x y) (atanhC ⟨val x, val y⟩).re 4 := (re_near hl hlg hh hx hy h0).close

theorem im_close {t : Binary64 → Binary64 → Binary64} {x y : Binary64} (ht : Atan2.Atan2Spec64CR t)
    (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) :
    F64.Close64 (imR t x y) (atanhC ⟨val x, val y⟩).im 4 := (im_near ht hx hy h0).close

end Mathri.Complex.Atanh.F64.PE4
