/-
**The kernel near 0 is faithful** (`near_spec`): `nearF` is within one ulp of `log(1 + x) - x` for
`2^-64 ≤ |x| ≤ 1/16`. Below, `(-x/2)·x` is (`Mathri.F64.halfSq_spec`).
-/
module

public import Mathri.Special.Log1pmx.F64.Near
public import Mathri.Special.Log1pmx.Real
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Log1pmx.F64

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem wNH_spec : Fin64 (d64 wNH) ∧ val (d64 wNH) = -1 / 2 := by
  have := of_decodes (w := wNH) (q := -1 / 2) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

/-- `-xh²/2` is exact. -/
private theorem sq_exact {x : Binary64} (fx : Fin64 x) (h1 : 1 / 2 ^ 64 ≤ |val x|) (h2 : |val x| ≤ 1 / 16) :
    Fin64 (d64 wNH * hi x 27 * hi x 27) ∧
      val (d64 wNH * hi x 27 * hi x 27) = -(val (hi x 27) ^ 2 / 2) := by
  obtain ⟨fn, vn⟩ := wNH_spec
  obtain ⟨fh, ⟨M, e, hM, hMb, he⟩, -, hd, hle⟩ := hi_spec fx (.inr (le_trans (by norm_num) h1)) 27
    ⟨by norm_num, by norm_num⟩
  norm_num at hd hMb
  have hb : 1 / 2 ^ 65 ≤ |val (hi x 27)| := by
    have := abs_sub_abs_le_abs_sub (val x) (val (hi x 27))
    linarith only [this, hd, h1]
  have h3 := hle.trans h2
  have he' : -100 ≤ e := by
    by_contra hc
    have k : (2 : ℝ) ^ e ≤ 2 ^ (-100 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [hM, abs_mul, abs_of_pos (two_zpow_pos e)] at hb
    have hMr : |(M : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast (by norm_num; exact hMb.le : |M| ≤ 2 ^ 26)
    have h26 : (2 : ℝ) ^ 26 * 2 ^ (-100 : ℤ) < 1 / 2 ^ 65 := by norm_num
    exact absurd (hb.trans (mul_le_mul hMr k (two_zpow_pos e).le (by norm_num))) (not_le.2 h26)
  have f1 : Fin64 (d64 wNH * hi x 27) := mul_fin fn fh (le_2_1023 (by
    rw [vn, abs_mul]; norm_num; linarith only [h3]))
  have v1 : val (d64 wNH * hi x 27) = -1 / 2 * val (hi x 27) := by
    rw [← vn]
    refine mul_exact f1 ⟨-M, e - 1, ?_, ?_, by omega⟩
    · rw [vn, hM, zpow_sub_one₀ (by norm_num)]; push_cast; ring
    · rw [abs_neg]; exact hMb.trans (by norm_num)
  have hs : |val (d64 wNH * hi x 27) * val (hi x 27)| ≤ 1 := by
    rw [v1, abs_mul, abs_mul]; norm_num
    have := mul_le_mul h3 h3 (abs_nonneg _) (by norm_num); linarith only [this]
  have f2 : Fin64 (d64 wNH * hi x 27 * hi x 27) := mul_fin f1 fh (le_2_1023 (by linarith only [hs]))
  refine ⟨f2, ?_⟩
  rw [mul_exact f2, v1]
  · ring
  · refine ⟨-(M * M), e + e - 1, ?_, ?_, by omega⟩
    · rw [v1, hM, zpow_sub_one₀ (by norm_num), zpow_add₀ (by norm_num)]; push_cast; ring
    · rw [abs_neg, abs_mul]
      have := mul_lt_mul'' hMb hMb (abs_nonneg _) (abs_nonneg _)
      exact this.trans_le (by norm_num)

/-- The coefficients against the series. -/
private theorem coef_err {x : ℝ} (hx : |x| ≤ 1 / 16) (d : Fin 13 → ℝ) (hd : ∀ i, |d i| ≤ 1 / 2 ^ 55) :
    |x ^ 3 * (∑ i, d i * x ^ (i : ℕ))| ≤ x ^ 2 / 2 ^ 58 := by
  have h0 := abs_nonneg x
  have t : ∀ i : Fin 13, |d i * x ^ (i : ℕ)| ≤ 1 / 2 ^ 55 * (1 / 16) ^ (i : ℕ) := fun i => by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hd i) (pow_le_pow_left₀ h0 hx _) (by positivity) (by norm_num)
  have s := (Finset.abs_sum_le_sum_abs (fun i : Fin 13 => d i * x ^ (i : ℕ)) Finset.univ).trans
    (Finset.sum_le_sum fun i _ => t i)
  have s' : |∑ i, d i * x ^ (i : ℕ)| ≤ 2 / 2 ^ 55 := by
    refine s.trans ?_
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num
  rw [abs_mul, abs_pow, show |x| ^ 3 = |x| ^ 2 * |x| by ring, sq_abs, mul_assoc, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul hx s' (abs_nonneg _) (by norm_num)).trans ?_) (sq_nonneg _)
  norm_num

/-- What the kernel stands for, against the series. -/
theorem ideal_err {x xh : ℝ} (hx : |x| ≤ 1 / 16) :
    |-(xh ^ 2 / 2) + nearI x xh (x - xh) - (-(x ^ 2 / 2) + x ^ 3 * tayT x)| ≤ x ^ 2 / 2 ^ 58 := by
  have h := coef_err hx ![val (d64 Data.c0) - 1/3, val (d64 Data.c1) - (-1/4), val (d64 Data.c2) - 1/5,
    val (d64 Data.c3) - (-1/6), val (d64 Data.c4) - 1/7, val (d64 Data.c5) - (-1/8), val (d64 Data.c6) - 1/9,
    val (d64 Data.c7) - (-1/10), val (d64 Data.c8) - 1/11, val (d64 Data.c9) - (-1/12),
    val (d64 Data.c10) - 1/13, val (d64 Data.c11) - (-1/14), val (d64 Data.c12) - 1/15] (by
      intro i
      fin_cases i
      exacts [Data.c0_ok, Data.c1_ok, Data.c2_ok, Data.c3_ok, Data.c4_ok, Data.c5_ok, Data.c6_ok, Data.c7_ok,
        Data.c8_ok, Data.c9_ok, Data.c10_ok, Data.c11_ok, Data.c12_ok])
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  rw [nearI, wNH_spec.2, tayT]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero,
    Fin.val_succ]
  ring

/-- **Near 0**: faithful. -/
theorem near_spec (b : Bool) {x : Binary64} (fx : Fin64 x) (h1 : 1 / 2 ^ 64 ≤ |val x|)
    (h2 : |val x| ≤ 1 / 16) :
    Fin64 (nearF b x) ∧ |val (nearF b x) - log1pmxR (val x)| ≤ ulp (log1pmxR (val x)) := by
  obtain ⟨fh, -, hg, hd, hle⟩ := hi_spec fx (.inr (le_trans (by norm_num) h1)) 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨fl, vl⟩ := sub_ex fx fh hg (by
    refine le_trans hd ?_
    norm_num; linarith only [h2])
  obtain ⟨fp, vp⟩ := sq_exact fx h1 h2
  obtain ⟨fs, m, e⟩ := nearS_spec b fx fh fl h1 h2 hle (by rw [vl]; refine hd.trans (le_of_eq ?_); norm_num)
  rw [vl] at m e
  have i := ideal_err (xh := val (hi x 27)) h2
  have t := tay_near h2
  have g := near_ge h2
  have hu := ulp_ge (log1pmxR (val x))
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hx2 := sq_nonneg (val x)
  have hx2' : val x ^ 2 ≤ 1 / 256 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h2 2).trans (by norm_num)
  have hh2 : val (hi x 27) ^ 2 ≤ val x ^ 2 := sq_le_sq.2 hle
  unfold nearF
  dsimp only
  set S := nearS b x (hi x 27) (x - hi x 27)
  set I := nearI (val x) (val (hi x 27)) (val x - val (hi x 27))
  obtain ⟨m1, m2⟩ := abs_le.1 m
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have fr : Fin64 (d64 wNH * hi x 27 * hi x 27 + S) := add_fin fp fs (le_2_1023 (by
    rw [vp, abs_le]
    constructor <;> linarith only [m1, m2, e1, e2, hx2, hx2', hh2, sq_nonneg (val (hi x 27))]))
  refine ⟨fr, ?_⟩
  rw [add_val fr, vp]
  refine faithful ?_
  have a := abs_add_three (val S - I) (-(val (hi x 27) ^ 2 / 2) + I - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x)))
    (-(log1pmxR (val x) - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))))
  rw [abs_neg, show val S - I + (-(val (hi x 27) ^ 2 / 2) + I - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))) +
    -(log1pmxR (val x) - (-(val x ^ 2 / 2) + val x ^ 3 * tayT (val x))) =
    -(val (hi x 27) ^ 2 / 2) + val S - log1pmxR (val x) by ring] at a
  linarith only [a, e, i, t, g, hu, hx2]

end Mathri.Special.Log1pmx.F64
