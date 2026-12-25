/-
The error of `catanh` in binary64, where nothing overflows: with `d = 1 - |x|`,

  `Re = ¼ log1p (4|x| / (d² + y²))`, `Im = ½ atan2 (2y, d (1 + |x|) - y²)`,

on real operands `a = |x|` and `y` that are binary64 values. The sum `d² + y²` has no cancellation,
and that of `d (1 + |x|) - y²` is harmless for the angle (`ang_rel`).
-/
module

public import Mathri.Complex.Atanh.Real
public import Mathri.Complex.Tanh.Range
public import Mathri.Atan2.Spec
public import Mathri.Log1p.Spec
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Atanh

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)

/-! ## Sums of binary64 values have no absolute error -/

private theorem onGrid_mul {v : ℝ} (h : F64.OnGrid v) : ∃ n : ℤ, v = n * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- A multiple of the least subnormal rounds with a relative error only. -/
theorem rn_rel_grid {v : ℝ} (h : ∃ n : ℤ, v = n * 2 ^ (-1074 : ℤ)) :
    |Model.roundAt F64.fmt v - v| ≤ 2 ^ (-53 : ℤ) * |v| := by
  by_cases hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|
  · exact rn_rel hv
  · obtain ⟨n, rfl⟩ := h
    have hn : |n| < 2 ^ 53 := by
      by_contra hc
      apply hv
      have : (2 : ℝ) ^ (53 : ℕ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast not_lt.1 hc
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-1074 : ℤ)),
        show (-1022 : ℤ) = 52 + -1074 by norm_num, zpow_add₀ (by norm_num)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ this) (by positivity)
      norm_num
    rw [F64.roundAt_int_mul n _ hn le_rfl, sub_self, abs_zero]; positivity

theorem sub_rel_grid {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a - val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 2 ^ (-53 : ℤ) * |val a - val b| := by
  have f := F64.sub_fin ha hb h
  refine ⟨f, ?_⟩
  rw [F64.sub_val f]
  obtain ⟨m, hm⟩ := onGrid_mul (F64.onGrid_val ha)
  obtain ⟨n, hn⟩ := onGrid_mul (F64.onGrid_val hb)
  exact rn_rel_grid ⟨m - n, by rw [hm, hn]; push_cast; ring⟩

/-! ## The terms -/

/-- `d`, `y²`, the denominator, the quotient, the real part without its sign and quarter. -/
def dF (a : Binary64) : Binary64 := d64 0x3ff0000000000000 - a
def denF (a y : Binary64) : Binary64 := dF a * dF a + y * y
def reF (l : Binary64 → Binary64) (a y : Binary64) : Binary64 :=
  l (d64 0x4010000000000000 * a / denF a y)
/-- The cosine side of the angle, and the angle. -/
def nF (a y : Binary64) : Binary64 := dF a * (d64 0x3ff0000000000000 + a) - y * y
def angF (t : Binary64 → Binary64 → Binary64) (a y : Binary64) : Binary64 := t (y + y) (nF a y)

private theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact_mod_cast this

private theorem four_spec : Fin64 (d64 0x4010000000000000) ∧ val (d64 0x4010000000000000) = 4 := by
  have := F64.of_decodes (w := 0x4010000000000000) (q := 4) (by decide +kernel); exact_mod_cast this

/-- What the operands keep to: no overflow, and `y²` is either normal or negligible. -/
structure Dom (a y : Binary64) : Prop where
  fa : Fin64 a
  fy : Fin64 y
  a0 : 0 ≤ val a
  a1 : val a ≤ 2 ^ (200 : ℤ)
  y1 : |val y| ≤ 2 ^ (200 : ℤ)
  gap : val a ≠ 1 ∨ (2 : ℝ) ^ (-300 : ℤ) ≤ |val y|

section
variable {a y : Binary64}

/-- `1 - a`: zero, or at least `2^-54`. -/
private theorem d_low (h : Dom a y) : val a = 1 ∨ (2 : ℝ) ^ (-54 : ℤ) ≤ |1 - val a| := by
  by_cases h1 : val a = 1
  · exact .inl h1
  right
  rcases le_or_gt (val a) (1 / 2) with h2 | h2
  · rw [abs_of_nonneg (by linarith only [h2])]
    exact le_trans (by norm_num : (2 : ℝ) ^ (-54 : ℤ) ≤ 1 / 2) (by linarith only [h2])
  · obtain ⟨n, hn⟩ := F64.exists_int_of_le (F64.onGrid_val h.fa) (-1) (by
      rw [abs_of_nonneg h.a0]; exact le_trans (by norm_num) h2.le)
    rw [show (-1 - 52 : ℤ) = -53 by norm_num] at hn
    have e : 1 - val a = ((2 ^ 53 - n : ℤ) : ℝ) * 2 ^ (-53 : ℤ) := by
      have : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
      push_cast; linear_combination -this - hn
    have hz : (2 ^ 53 - n : ℤ) ≠ 0 := by
      intro h0; rw [h0] at e; apply h1; simp at e; linarith only [e]
    have : (1 : ℝ) ≤ |((2 ^ 53 - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-53 : ℤ))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right this (by positivity))
    norm_num

private theorem d_ok (h : Dom a y) : Rel (dF a) (1 - val a) (2 ^ (-53 : ℤ)) := by
  have hb : |1 - val a| ≤ 2 ^ (201 : ℤ) := by
    have := h.a1; have := h.a0
    rw [abs_le]
    have e : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by norm_num
    have e1 : (1 : ℝ) ≤ 2 ^ (200 : ℤ) := by norm_num
    constructor <;> linarith
  have := sub_rel_grid one_spec.1 h.fa (by
    rw [one_spec.2]; exact hb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  rw [one_spec.2] at this; exact this

private theorem d_mag (h : Dom a y) (h1 : val a ≠ 1) : Mag 54 201 (1 - val a) := by
  refine ⟨(d_low h).resolve_left h1, ?_⟩
  have := h.a1; have := h.a0
  rw [abs_le]
  have e : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by norm_num
  have e1 : (1 : ℝ) ≤ 2 ^ (200 : ℤ) := by norm_num
  constructor <;> linarith

/-- `(1 - a)²`. -/
private theorem dd_ok (h : Dom a y) :
    Rel (dF a * dF a) ((1 - val a) * (1 - val a)) (31 / 10 * 2 ^ (-53 : ℤ)) := by
  have hd := d_ok h
  refine hd.mul hd (by positivity) (by norm_num) ?_ (by norm_num)
  by_cases h1 : val a = 1
  · left; rw [h1]; simp
  · right; exact ((d_mag h h1).mul (d_mag h h1)).nml (by norm_num) (by norm_num)

/-- `y²`, with the absolute error of an underflow. -/
private theorem yy_ok (h : Dom a y) : Fin64 (y * y) ∧
    |val (y * y) - val y * val y| ≤ 2 ^ (-53 : ℤ) * (val y * val y) + 2 ^ (-1074 : ℤ) ∧
    ((2 : ℝ) ^ (-300 : ℤ) ≤ |val y| →
      |val (y * y) - val y * val y| ≤ 2 ^ (-53 : ℤ) * (val y * val y)) := by
  have hb : |val y * val y| ≤ 2 ^ (400 : ℤ) := by
    rw [abs_mul, show (400 : ℤ) = 200 + 200 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul h.y1 h.y1 (abs_nonneg _) (by positivity)
  have f := F64.mul_fin h.fy h.fy (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have e := rn_abs_err ⟨f, F64.mul_val f⟩
  rw [abs_mul_self] at e
  refine ⟨f, e, fun hy => ?_⟩
  have := rn_rel (v := val y * val y) (by
    rw [abs_mul]
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-300 : ℤ) * 2 ^ (-300 : ℤ) := by
          rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := mul_le_mul hy hy (by positivity) (abs_nonneg _))
  rwa [abs_mul_self, ← F64.mul_val f] at this

/-- The underflow of `y²` is negligible in both sums it enters: against `(2^-54)²`. -/
private theorem yy_negl {S : ℝ} (h : Dom a y) (hS : (1 - val a) * (1 - val a) ≤ S) (hS0 : 0 ≤ S) :
    |val (y * y) - val y * val y| ≤ 2 ^ (-53 : ℤ) * (val y * val y) + 2 ^ (-900 : ℤ) * S := by
  obtain ⟨-, h2, h3⟩ := yy_ok h
  by_cases hy : (2 : ℝ) ^ (-300 : ℤ) ≤ |val y|
  · exact (h3 hy).trans (le_add_of_nonneg_right (by positivity))
  · have h1 := (d_low h).resolve_left (h.gap.resolve_right hy)
    refine h2.trans (add_le_add le_rfl ?_)
    have h4 : (2 : ℝ) ^ (-108 : ℤ) ≤ S := by
      refine le_trans ?_ hS
      rw [← abs_mul_abs_self, show (-108 : ℤ) = -54 + -54 by norm_num, zpow_add₀ (by norm_num)]
      exact mul_le_mul h1 h1 (by positivity) (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by positivity))
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem den_mag (h : Dom a y) : Mag 600 403 ((1 - val a) ^ 2 + val y ^ 2) := by
  have h1 : (1 - val a) ^ 2 ≤ 2 ^ (402 : ℤ) := by
    rcases eq_or_ne (val a) 1 with e | e
    · rw [e]; norm_num
    · rw [← sq_abs, show (402 : ℤ) = 201 + 201 by norm_num, zpow_add₀ (by norm_num), sq]
      exact mul_le_mul (d_mag h e).2 (d_mag h e).2 (abs_nonneg _) (by positivity)
  have h2 : val y ^ 2 ≤ 2 ^ (402 : ℤ) := by
    rw [← sq_abs, sq]
    refine (mul_le_mul h.y1 h.y1 (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 := sq_nonneg (1 - val a)
  have h4 := sq_nonneg (val y)
  unfold Mag
  rw [abs_of_nonneg (add_nonneg h3 h4), show (403 : ℤ) = 402 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
  refine ⟨?_, by linarith only [h1, h2]⟩
  rcases h.gap with e | e
  · have := (d_mag h e).1
    refine le_trans ?_ (le_add_of_nonneg_right h4)
    rw [← sq_abs, sq]
    refine le_trans ?_ (mul_le_mul this this (by positivity) (abs_nonneg _))
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  · refine le_trans ?_ (le_add_of_nonneg_left h3)
    rw [← sq_abs, sq]
    refine le_trans ?_ (mul_le_mul e e (by positivity) (abs_nonneg _))
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem den_ok (h : Dom a y) :
    Rel (denF a y) ((1 - val a) ^ 2 + val y ^ 2) (43 / 10 * 2 ^ (-53 : ℤ)) := by
  have h1 := dd_ok h
  have hd0 := mul_self_nonneg (1 - val a)
  have hy0 := mul_self_nonneg (val y)
  have h2 := yy_negl h le_rfl hd0
  have f2 := (yy_ok h).1
  have hm := (den_mag h).nml (by norm_num) (by norm_num)
  have e : (1 - val a) ^ 2 + val y ^ 2 = (1 - val a) * (1 - val a) + val y * val y := by ring
  rw [e] at hm ⊢
  refine Rel.of_op (z := val (dF a * dF a) + val (y * y)) (k := 32 / 10 * 2 ^ (-53 : ℤ))
    (by norm_num) ?_ (.inr hm)
    (fun h => ⟨F64.add_fin h1.1 f2 h, F64.add_val (F64.add_fin h1.1 f2 h)⟩) (by norm_num)
  have h3 := h1.2
  rw [abs_of_nonneg hd0] at h3
  rw [abs_of_nonneg (add_nonneg hd0 hy0)]
  have h4 := abs_add_le (val (dF a * dF a) - (1 - val a) * (1 - val a))
    (val (y * y) - val y * val y)
  rw [show val (dF a * dF a) + val (y * y) - ((1 - val a) * (1 - val a) + val y * val y) =
    val (dF a * dF a) - (1 - val a) * (1 - val a) + (val (y * y) - val y * val y) by ring]
  refine h4.trans ((add_le_add h3 h2).trans ?_)
  have h5 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 10 * 2 ^ (-53 : ℤ) :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -60)).trans (by norm_num)
  have h6 := mul_le_mul_of_nonneg_right h5 hd0
  have h7 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * (val y * val y) := by positivity
  zlin [h6, h7]

/-- `log1p (4a / ((1-a)² + y²))`: before the quarter. -/
theorem re_ok {l : Binary64 → Binary64} (hl : Log1p.Log1pSpec64CR l) (h : Dom a y) :
    Fin64 (reF l a y) ∧ |val (reF l a y) - Real.log (1 + 4 * val a / ((1 - val a) ^ 2 + val y ^ 2))| ≤
      67 / 10 * 2 ^ (-53 : ℤ) * Real.log (1 + 4 * val a / ((1 - val a) ^ 2 + val y ^ 2)) +
        3 * 2 ^ (-1074 : ℤ) := by
  have hD := den_ok h
  have hDm := den_mag h
  have hD0 : 0 < (1 - val a) ^ 2 + val y ^ 2 := lt_of_le_of_ne (by positivity) hDm.ne.symm
  -- `4a` is exact
  have h4 : Fin64 (d64 0x4010000000000000 * a) ∧ val (d64 0x4010000000000000 * a) = 4 * val a := by
    have f := F64.mul_fin four_spec.1 h.fa (by
      rw [four_spec.2, abs_of_nonneg (by have := h.a0; positivity)]
      refine (mul_le_mul_of_nonneg_left h.a1 (by norm_num)).trans ?_
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨f, ?_⟩
    rw [F64.mul_exact f, four_spec.2]
    rw [four_spec.2]
    obtain ⟨m, e, he, hm, hee⟩ := F64.onGrid_val h.fa
    exact ⟨m, e + 2, by rw [he, zpow_add₀ (by norm_num)]; norm_num; ring, hm, by omega⟩
  obtain ⟨f4, v4⟩ := h4
  set q := 4 * val a / ((1 - val a) ^ 2 + val y ^ 2) with hq
  have hq0 : 0 ≤ q := div_nonneg (by have := h.a0; positivity) hD0.le
  have hqb : q ≤ 2 ^ (900 : ℤ) := by
    rw [hq, div_le_iff₀ hD0]
    have h1 := hDm.1
    rw [abs_of_pos hD0] at h1
    calc 4 * val a ≤ 4 * 2 ^ (200 : ℤ) := mul_le_mul_of_nonneg_left h.a1 (by norm_num)
      _ ≤ 2 ^ (900 : ℤ) * 2 ^ (-600 : ℤ) := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num),
            ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨hb0, hz⟩ := div_rel (a := 4 * val a) (x := 4 * val a) (j := 0) hD0.ne'
    (by norm_num) (by simp) hD.2
  have hk : (0 + 43 / 10 * 2 ^ (-53 : ℤ)) / (1 - 43 / 10 * 2 ^ (-53 : ℤ)) ≤
      44 / 10 * (2 : ℝ) ^ (-53 : ℤ) := by norm_num
  replace hz := hz.trans (mul_le_mul_of_nonneg_right hk (abs_nonneg _))
  rw [← hq, abs_of_nonneg hq0] at hz
  have hzb : |4 * val a / val (denF a y)| ≤ 2 ^ (1023 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (4 * val a / val (denF a y)) q
    rw [abs_of_nonneg hq0] at h1
    have h2 : 44 / 10 * (2 : ℝ) ^ (-53 : ℤ) * q ≤ 1 * q :=
      mul_le_mul_of_nonneg_right (by norm_num) hq0
    have h3 : (2 : ℝ) ^ (901 : ℤ) = 2 ^ (900 : ℤ) * 2 := by
      rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (901 : ℤ) ≤ 1023))
    rw [h3]
    zlin [h1, h2, hz, hqb]
  have hbf : Fin64 (d64 0x4010000000000000 * a / denF a y) :=
    F64.div_fin f4 hD.1 hb0 (by rw [v4]; exact hzb)
  have hbv := F64.div_val hD.1 hbf
  rw [v4] at hbv
  have hbe := rn_abs_err ⟨hbf, hbv⟩
  set Q := d64 0x4010000000000000 * a / denF a y with hQ
  -- the rounded quotient, up to the least subnormal
  have hz1 : |4 * val a / val (denF a y)| ≤ q + 44 / 10 * 2 ^ (-53 : ℤ) * q := by
    have h1 := abs_sub_abs_le_abs_sub (4 * val a / val (denF a y)) q
    rw [abs_of_nonneg hq0] at h1; linarith only [h1, hz]
  have hQe : |val Q - q| ≤ 541 / 100 * 2 ^ (-53 : ℤ) * q + 2 ^ (-1074 : ℤ) := by
    have h1 := abs_sub_le (val Q) (4 * val a / val (denF a y)) q
    have h2 := mul_le_mul_of_nonneg_left hz1 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
    have h3 : (2 : ℝ) ^ (-53 : ℤ) * (44 / 10 * 2 ^ (-53 : ℤ) * q) ≤ 1 / 100 * 2 ^ (-53 : ℤ) * q := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hq0
    linarith only [h1, h2, h3, hbe, hz]
  have hdiv0 : 0 ≤ 4 * val a / val (denF a y) := by
    have : 0 < val (denF a y) := by
      have h1 := hD.2
      rw [abs_of_pos hD0] at h1
      have h2 := (abs_le.1 h1).1
      have h3 : 43 / 10 * (2 : ℝ) ^ (-53 : ℤ) * ((1 - val a) ^ 2 + val y ^ 2) ≤
          1 / 2 * ((1 - val a) ^ 2 + val y ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
      linarith only [h2, h3, hD0]
    exact div_nonneg (by have := h.a0; positivity) this.le
  have hQ0 : 0 ≤ val Q := by
    rw [hbv]
    have := Model.roundAt_mono F64.fmt hdiv0
    rwa [F64.roundAt_of_onGrid F64.onGrid_zero] at this
  obtain ⟨fL, vL⟩ := hl.1 Q hbf (by linarith only [hQ0])
  refine ⟨fL, ?_⟩
  have hLe := rn_abs_err ⟨fL, vL⟩
  -- split the error of the quotient: the relative part through `log1p_rel`, the rest through its slope
  set ε : ℝ := 541 / 100 * 2 ^ (-53 : ℤ) with hε
  have hL0 : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith only [hq0])
  have key : |Real.log (1 + val Q) - Real.log (1 + q)| ≤
      55 / 10 * 2 ^ (-53 : ℤ) * Real.log (1 + q) + 2 ^ (-1074 : ℤ) := by
    -- the point of relative error `ε` nearest to `Q`
    obtain ⟨p, hp, hpQ⟩ : ∃ p, |p - q| ≤ ε * q ∧ |val Q - p| ≤ 2 ^ (-1074 : ℤ) := by
      have hη : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
      have hεq : 0 ≤ ε * q := by positivity
      obtain ⟨h1, h2⟩ := abs_le.1 hQe
      by_cases c1 : val Q < q - ε * q
      · exact ⟨q - ε * q, by rw [abs_le]; constructor <;> linarith only [hεq],
          by rw [abs_le]; constructor <;> linarith only [h1, c1, hη]⟩
      by_cases c2 : q + ε * q < val Q
      · exact ⟨q + ε * q, by rw [abs_le]; constructor <;> linarith only [hεq],
          by rw [abs_le]; constructor <;> linarith only [h2, c2, hη]⟩
      · exact ⟨val Q, by rw [abs_le]; constructor <;> linarith only [c1, c2],
          by rw [sub_self, abs_zero]; exact hη.le⟩
    have h1 := log1p_rel hq0 (by positivity) (by rw [hε]; norm_num) hp
    have hp0 : 0 ≤ p := by
      have := (abs_le.1 hp).1
      have h5 : ε * q ≤ 1 * q := mul_le_mul_of_nonneg_right (by rw [hε]; norm_num) hq0
      linarith only [this, h5]
    have h2 : |Real.log (1 + val Q) - Real.log (1 + p)| ≤ |val Q - p| := by
      have aux : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → Real.log (1 + u) - Real.log (1 + v) ≤ |u - v| := by
        intro u v hu hv
        have h1u : 0 < 1 + u := by linarith only [hu]
        have h1v : 0 < 1 + v := by linarith only [hv]
        have hd := Real.log_le_sub_one_of_pos (div_pos h1u h1v)
        rw [Real.log_div h1u.ne' h1v.ne', div_sub_one h1v.ne'] at hd
        refine hd.trans ?_
        rw [div_le_iff₀ h1v]
        have h3 := le_abs_self (u - v)
        have h4 := mul_nonneg (abs_nonneg (u - v)) hv
        linarith only [h3, h4]
      rw [abs_le]
      have h3 := aux hQ0 hp0
      have h4 := aux hp0 hQ0
      rw [abs_sub_comm] at h4
      constructor <;> linarith only [h3, h4]
    have h3 : ε / (1 - ε) ≤ 55 / 10 * 2 ^ (-53 : ℤ) := by rw [hε]; norm_num
    have h4 := mul_le_mul_of_nonneg_right h3 hL0
    have h5 := abs_sub_le (Real.log (1 + val Q)) (Real.log (1 + p)) (Real.log (1 + q))
    linarith only [h1, h2, h4, h5, hpQ]
  have hLb' : |Real.log (1 + val Q)| ≤ (1 + 55 / 10 * 2 ^ (-53 : ℤ)) * Real.log (1 + q) +
      2 ^ (-1074 : ℤ) := by
    have h1 := abs_sub_abs_le_abs_sub (Real.log (1 + val Q)) (Real.log (1 + q))
    rw [abs_of_nonneg hL0] at h1
    linarith only [h1, key]
  have h1 := abs_sub_le (val (l Q)) (Real.log (1 + val Q)) (Real.log (1 + q))
  have h2 := mul_le_mul_of_nonneg_left hLb' (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h3 : (2 : ℝ) ^ (-53 : ℤ) * ((1 + 55 / 10 * 2 ^ (-53 : ℤ)) * Real.log (1 + q)) ≤
      11 / 10 * 2 ^ (-53 : ℤ) * Real.log (1 + q) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hL0
  have h4 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ (-1074 : ℤ) ≤ 1 * 2 ^ (-1074 : ℤ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  change |val (l Q) - _| ≤ _
  have h5 := mul_nonneg (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) hL0
  zlin [h1, h2, h3, h4, h5, key, hLe]

/-! ## The angle -/

/-- `d (1 + a) - y²`, within a small multiple of `|1 - a²| + y²`. -/
theorem n_ok (h : Dom a y) : Fin64 (nF a y) ∧
    |val (nF a y) - ((1 - val a) * (1 + val a) - val y ^ 2)| ≤
      42 / 10 * 2 ^ (-53 : ℤ) * (|(1 - val a) * (1 + val a)| + val y ^ 2) := by
  have hd := d_ok h
  have ha0 := h.a0
  have sm : Mag 0 201 (1 + val a) := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg (by linarith only [ha0])]
    · simpa using ha0
    · have := h.a1
      have e : (2 : ℝ) ^ (201 : ℤ) = 2 * 2 ^ (200 : ℤ) := by norm_num
      have e1 : (1 : ℝ) ≤ 2 ^ (200 : ℤ) := by norm_num
      linarith
  have hs : Rel (d64 0x3ff0000000000000 + a) (1 + val a) (2 ^ (-53 : ℤ)) := by
    refine Rel.of_op (z := 1 + val a) (k := 0) (by norm_num) (by simp)
      (.inr (sm.nml (by norm_num) (by norm_num))) (fun hb => ?_) (by norm_num)
    have f := F64.add_fin one_spec.1 h.fa (by rw [one_spec.2]; exact hb)
    exact ⟨f, by rw [F64.add_val f, one_spec.2]⟩
  set A := (1 - val a) * (1 + val a) with hA
  have hAm : val a ≠ 1 → Mag 54 402 A := fun h1 =>
    ((d_mag h h1).mul sm).mono (by norm_num) (by norm_num)
  have hAb : |A| ≤ 2 ^ (402 : ℤ) := by
    by_cases h1 : val a = 1
    · rw [hA, h1, sub_self, zero_mul, abs_zero]; positivity
    · exact (hAm h1).2
  have hp : Rel (dF a * (d64 0x3ff0000000000000 + a)) A (31 / 10 * 2 ^ (-53 : ℤ)) := by
    refine hd.mul hs (by positivity) (by norm_num) ?_ (by norm_num)
    by_cases h1 : val a = 1
    · left; rw [h1]; simp
    · right; exact (hAm h1).nml (by norm_num) (by norm_num)
  have hy0 := mul_self_nonneg (val y)
  have hM0 : 0 ≤ |A| + val y * val y := by positivity
  obtain ⟨f2, h2, h2'⟩ := yy_ok h
  -- the underflow of `y²`, against `|A| ≥ 2^-54`
  have h3 : |val (y * y) - val y * val y| ≤ 2 ^ (-53 : ℤ) * (val y * val y) + 2 ^ (-900 : ℤ) * |A| := by
    by_cases hy : (2 : ℝ) ^ (-300 : ℤ) ≤ |val y|
    · exact (h2' hy).trans (le_add_of_nonneg_right (by positivity))
    · refine h2.trans (add_le_add le_rfl ?_)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hAm (h.gap.resolve_right hy)).1 (by positivity))
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hyb : val y * val y ≤ 2 ^ (402 : ℤ) := by
    rw [← abs_mul_abs_self]
    refine (mul_le_mul h.y1 h.y1 (abs_nonneg _) (by positivity)).trans ?_
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  set P := val (dF a * (d64 0x3ff0000000000000 + a)) with hP
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 100 * 2 ^ (-53 : ℤ) :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -60)).trans (by norm_num)
  have h900' := mul_le_mul_of_nonneg_right h900 (abs_nonneg A)
  have h53 : (2 : ℝ) ^ (-53 : ℤ) * (val y * val y) ≤ 31 / 10 * 2 ^ (-53 : ℤ) * (val y * val y) :=
    mul_le_mul_of_nonneg_right (by norm_num) hy0
  have h4 : |P - val (y * y) - (A - val y * val y)| ≤
      311 / 100 * 2 ^ (-53 : ℤ) * (|A| + val y * val y) := by
    have e : P - val (y * y) - (A - val y * val y) = (P - A) - (val (y * y) - val y * val y) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add hp.2 h3).trans ?_)
    have h7 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * (val y * val y) := by positivity
    clear_value P A
    generalize (2 : ℝ) ^ (-900 : ℤ) * |A| = t at h900' ⊢
    zlin [h900', h7]
  have h5 : |A - val y * val y| ≤ |A| + val y * val y := by
    refine (abs_sub _ _).trans (by rw [abs_mul_self])
  have h6 : |P - val (y * y)| ≤ (1 + 311 / 100 * 2 ^ (-53 : ℤ)) * (|A| + val y * val y) := by
    have := abs_sub_abs_le_abs_sub (P - val (y * y)) (A - val y * val y)
    linarith only [this, h4, h5]
  obtain ⟨f, hv⟩ := sub_rel_grid hp.1 f2 (by
    refine h6.trans ?_
    have h8 : (1 + 311 / 100 * (2 : ℝ) ^ (-53 : ℤ)) * (|A| + val y * val y) ≤
        2 * (|A| + val y * val y) := mul_le_mul_of_nonneg_right (by norm_num) hM0
    have h9 : (2 : ℝ) ^ (404 : ℤ) = 4 * 2 ^ (402 : ℤ) := by
      rw [show (404 : ℤ) = 2 + 402 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (404 : ℤ) ≤ 1023))
    rw [h9]
    clear_value P A
    generalize (2 : ℝ) ^ (402 : ℤ) = t at hAb hyb ⊢
    linarith only [h8, hAb, hyb])
  refine ⟨f, ?_⟩
  change |val (nF a y) - (P - val (y * y))| ≤ 2 ^ (-53 : ℤ) * |P - val (y * y)| at hv
  have h7 := abs_sub_le (val (nF a y)) (P - val (y * y)) (A - val y * val y)
  have h8 := mul_le_mul_of_nonneg_left h6 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h9 : (2 : ℝ) ^ (-53 : ℤ) * ((1 + 311 / 100 * 2 ^ (-53 : ℤ)) * (|A| + val y * val y)) ≤
      101 / 100 * 2 ^ (-53 : ℤ) * (|A| + val y * val y) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hM0
  rw [sq]
  have h10 : 0 ≤ (2 : ℝ) ^ (-53 : ℤ) * (|A| + val y * val y) := by positivity
  zlin [h7, h8, h9, h4, hv, h10]

/-- The words of `±π/2`: `atan2` at an `x = ±0`. -/
private theorem half_pi_word :
    (Fin64 (d64 0x3ff921fb54442d18) ∧
      |val (d64 0x3ff921fb54442d18) - Real.pi / 2| ≤ 2 ^ (-53 : ℤ)) ∧
    Fin64 (d64 (0x3ff921fb54442d18 + 0x8000000000000000)) ∧
      |val (d64 (0x3ff921fb54442d18 + 0x8000000000000000)) + Real.pi / 2| ≤ 2 ^ (-53 : ℤ) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have a := F64.of_decodes (w := 0x3ff921fb54442d18) (q := 884279719003555 / 562949953421312)
    (by decide +kernel)
  have b := F64.of_decodes (w := 0x3ff921fb54442d18 + 0x8000000000000000)
    (q := -884279719003555 / 562949953421312) (by decide +kernel)
  refine ⟨⟨a.1, ?_⟩, b.1, ?_⟩
  · rw [a.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]
  · rw [b.2, abs_le]; push_cast; constructor <;> norm_num <;> linarith only [h1, h2]

/-- The correctly rounded `atan2` as an angle, `N = 0` included. -/
theorem atan2_ok {t : Binary64 → Binary64 → Binary64} (ht : Atan2.Atan2Spec64CR t)
    {w N : Binary64} (hw : Fin64 w) (hN : Fin64 N) (h0 : val w ≠ 0) :
    Fin64 (t w N) ∧ abs (val (t w N) - (if val w < 0 then -1 else 1) * ang (val N) |val w|) ≤
      2 ^ (-53 : ℤ) * ang (val N) |val w| + 2 ^ (-1074 : ℤ) := by
  have hsg : ∀ v : ℝ, |(if val w < 0 then (-1 : ℝ) else 1) * v| = |v| := by
    intro v; split_ifs <;> simp
  by_cases hN0 : val N = 0
  · have h := ht.2.2.2.1 w N hw h0 hN hN0
    obtain ⟨h1, h2, -, -⟩ := F64.val_word_sign w hw
    have ha : ang (val N) |val w| = Real.pi / 2 := by rw [hN0, ang]; simp
    have h4 := Real.pi_gt_three
    have h5 : (2 : ℝ) ^ (-53 : ℤ) * 1 ≤ 2 ^ (-53 : ℤ) * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h4]) (by positivity)
    have h6 : (0 : ℝ) ≤ 2 ^ (-1074 : ℤ) := by positivity
    obtain ⟨p1, p2⟩ := half_pi_word
    rw [ha]
    by_cases hs : val w < 0
    · have hb : 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits w := by
        by_contra hb; exact absurd (h1 (not_le.1 hb)) (not_le.2 hs)
      have h' : t w N = d64 (0x3ff921fb54442d18 + 0x8000000000000000) :=
        h.trans (congrArg _ (ite_eq_left (decide_eq_true hb)))
      rw [h', ite_eq_left hs]
      refine ⟨p2.1, le_trans (le_of_eq ?_) (p2.2.trans (by linarith only [h5, h6]))⟩
      congr 1; ring
    · have hb : ¬ 0x8000000000000000 ≤ ExecFloat.Binary.toNatBits w := fun hb =>
        hs (lt_of_le_of_ne (h2 hb) h0)
      have h' : t w N = d64 0x3ff921fb54442d18 :=
        h.trans (congrArg _ (ite_eq_right (fun h => hb (of_decide_eq_true h))))
      rw [h', ite_eq_right hs, one_mul]
      exact ⟨p1.1, p1.2.trans (by linarith only [h5, h6])⟩
  · have h := ht.1 w N hw hN h0 hN0
    have e : Mathri.Real.atan2R (val w) (val N) =
        (if val w < 0 then -1 else 1) * ang (val N) |val w| := by
      rcases lt_or_gt_of_ne h0 with hl | hl
      · rw [atan2R_eq_neg_ang hl hN0, ite_eq_left hl, abs_of_neg hl]; ring
      · rw [atan2R_eq_ang hl hN0, ite_eq_right (not_lt.2 hl.le), abs_of_pos hl, one_mul]
    rw [e] at h
    refine ⟨h.1, ?_⟩
    have := rn_abs_err h
    rwa [hsg, abs_of_pos (ang_pos _ _)] at this

/-- **The angle**, before its half. -/
theorem ang_ok {t : Binary64 → Binary64 → Binary64} (ht : Atan2.Atan2Spec64CR t) (h : Dom a y)
    (h0 : val y ≠ 0) :
    Fin64 (angF t a y) ∧ |val (angF t a y) - (if val y < 0 then -1 else 1) *
        ang ((1 - val a) * (1 + val a) - val y ^ 2) (2 * |val y|)| ≤
      55 / 10 * 2 ^ (-53 : ℤ) * ang ((1 - val a) * (1 + val a) - val y ^ 2) (2 * |val y|) +
        2 ^ (-1074 : ℤ) := by
  obtain ⟨fN, hN⟩ := n_ok h
  -- `2y` is exact
  have hw : Fin64 (y + y) ∧ val (y + y) = 2 * val y := by
    have f := F64.add_fin h.fy h.fy (by
      rw [← two_mul, abs_mul, abs_two]
      refine (mul_le_mul_of_nonneg_left h.y1 (by norm_num)).trans ?_
      rw [show (2 : ℝ) * 2 ^ (200 : ℤ) = 2 ^ (201 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    refine ⟨f, ?_⟩
    rw [F64.add_exact f, two_mul]
    obtain ⟨m, e, he, hm, hee⟩ := F64.onGrid_val h.fy
    exact ⟨m, e + 1, by rw [he, zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩
  obtain ⟨fw, vw⟩ := hw
  obtain ⟨f, hv⟩ := atan2_ok ht fw fN (by rw [vw]; simpa using h0)
  refine ⟨f, ?_⟩
  have hs : (val (y + y) < 0) = (val y < 0) := by
    rw [vw]; exact propext ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩
  simp only [hs] at hv
  rw [vw, abs_mul, abs_two] at hv
  set N := (1 - val a) * (1 + val a) - val y ^ 2 with hNd
  have hyp : 0 < 2 * |val y| := by have := abs_pos.2 h0; linarith only [this]
  have hr := ang_rel (N := N) (N' := val (nF a y)) (w := 2 * |val y|)
    (M := |(1 - val a) * (1 + val a)| + val y ^ 2) (ε := 42 / 10 * 2 ^ (-53 : ℤ)) hyp (by positivity)
    (by norm_num) (by
      have := len_ge (a := (1 - val a) * (1 + val a)) (y := |val y|) (by
        have := sq_nonneg (val a)
        have e : (1 - val a) * (1 + val a) = 1 - val a ^ 2 := by ring
        rw [e]; linarith only [this])
      rwa [sq_abs] at this) hN
  have hA0 := (ang_pos N (2 * |val y|)).le
  set A := ang N (2 * |val y|)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right
    (show 42 / 10 * (2 : ℝ) ^ (-53 : ℤ) / (1 - 42 / 10 * 2 ^ (-53 : ℤ)) ^ 2 ≤
      43 / 10 * 2 ^ (-53 : ℤ) by norm_num) hA0)
  set B := ang (val (nF a y)) (2 * |val y|)
  have h1 : |(if val y < 0 then (-1 : ℝ) else 1) * B - (if val y < 0 then -1 else 1) * A| = |B - A| := by
    rw [← mul_sub]; split_ifs
    · rw [neg_one_mul, abs_neg]
    · rw [one_mul]
  have h2 := abs_sub_le (val (angF t a y)) ((if val y < 0 then (-1 : ℝ) else 1) * B)
    ((if val y < 0 then (-1 : ℝ) else 1) * A)
  rw [h1] at h2
  have h3 : B ≤ (1 + 43 / 10 * 2 ^ (-53 : ℤ)) * A := by
    have := (abs_le.1 hr').2; linarith only [this]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h5 : (2 : ℝ) ^ (-53 : ℤ) * ((1 + 43 / 10 * 2 ^ (-53 : ℤ)) * A) ≤ 11 / 10 * 2 ^ (-53 : ℤ) * A := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) hA0
  change |val (angF t a y) - _| ≤ _ at hv
  have h6 := mul_nonneg (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) hA0
  zlin [h2, h4, h5, hv, hr', h6]

end

end Mathri.Complex.Atanh
