/-
The parts of `sinh(π(u + iv))` and `cosh(π(u + iv))` within 16 ulp for `|u| ≤ 222`: the values `S`, `C` of
`sinh` and `cosh` at `πu` (`ap_sinhF`, `rel_coshF`) and their products with the factors of `v`
(`part_small`).
-/
module

public import Mathri.Complex.Pi.F64.Core
import Mathri.F64.Exact
import Mathri.F64.EndsX
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR FloatLib.Floats Mathri.Complex.Sinh
open Mathri.F64 (Fin64 val inf64 ninf64 zero64)

/-- `u` cut to `[-480, 480]`. -/
def cutU (u : Binary64) : Binary64 := clampF c480 cm480 u

theorem cutU_spec {u : Binary64} (hu : Fin64 u) : Fin64 (cutU u) ∧ |val (cutU u)| ≤ 480 ∧
    (val (cutU u) = val u ∨ (|val (cutU u)| = 480 ∧ 480 < |val u| ∧ 0 < val (cutU u) * val u)) :=
  clampF_spec (by norm_num) c480_spec cm480_spec hu

/-- `sinh πa`, `cosh πa` as computed. -/
def sinhF (sh ch : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  if signF a a < c16th then sh (piH * a) else sh (piH * a) + ch (piH * a) * lowF a
def coshF (sh ch : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  ch (piH * a) + sh (piH * a) * lowF a

/-- A value to a relative and an absolute error, the latter in units of `2^-1074`. -/
def Ap (w : Binary64) (v j i : ℝ) : Prop :=
  Fin64 w ∧ |val w - v| ≤ j * |v| + i * 2 ^ (-1074 : ℤ)

theorem Ap.mul {a b : Binary64} {x y j k l i i' : ℝ} (ha : Ap a x j i) (hb : Rel b y k) (hy : |y| ≤ 1)
    (hx : |x| ≤ 2 ^ 1015) (hj : 0 ≤ j) (hj1 : j ≤ 1 / 8) (hk : 0 ≤ k) (hk1 : k ≤ 1 / 8) (hi : 0 ≤ i)
    (hi1 : i ≤ 8) (hl : j + k + j * k + uu * (1 + (j + k + j * k)) ≤ l)
    (hii : i * (1 + k) * (1 + uu) + 1 / 2 ≤ i') : Ap (a * b) (x * y) l i' := by
  set e : ℝ := 2 ^ (-1074 : ℤ) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 8 := by
    rw [he, show (1 : ℝ) / 8 = 2 ^ (-3 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hy0 := abs_nonneg y
  have hx0 := abs_nonneg x
  have hu : (0 : ℝ) < uu := by positivity
  have hb1 : |val b| ≤ 1 + k := by
    have h1 := abs_sub_abs_le_abs_sub (val b) y
    have h2 := mul_le_mul_of_nonneg_left hy hk
    linarith only [h1, h2, hb.2, hy]
  have h1 : |val a * val b - x * y| ≤ (j + k + j * k) * |x * y| + i * (1 + k) * e := by
    have e1 : val a * val b - x * y = (val a - x) * y + (val b - y) * val a := by ring
    have c1 := abs_add_le ((val a - x) * y) ((val b - y) * val a)
    rw [← e1, abs_mul, abs_mul] at c1
    have c2 := mul_le_mul_of_nonneg_right ha.2 hy0
    have c3 : |val a| ≤ (1 + j) * |x| + i * e := by
      have := abs_sub_abs_le_abs_sub (val a) x
      linarith only [this, ha.2]
    have c4 := mul_le_mul hb.2 c3 (abs_nonneg _) (by positivity)
    have c5 := mul_le_mul_of_nonneg_left hy (show 0 ≤ i * e + k * (i * e) by positivity)
    rw [abs_mul]
    linarith only [c1, c2, c4, c5]
  have h2 : |x * y| ≤ 2 ^ 1015 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy hy0 (by positivity)).trans (le_of_eq (mul_one _))
  have hK : j + k + j * k ≤ 1 := by
    have := mul_le_mul hj1 hk1 hk (by norm_num)
    linarith only [this, hj1, hk1]
  have hK0 : 0 ≤ j + k + j * k := by positivity
  have hi2 : i * (1 + k) * e ≤ 2 := by
    have c1 := mul_le_mul hi1 (show 1 + k ≤ 9 / 8 by linarith only [hk1]) (by positivity) (by norm_num)
    have c2 := mul_le_mul c1 he1 he0.le (by norm_num)
    linarith only [c2]
  have h3 : |val a * val b| ≤ (1 + (j + k + j * k)) * |x * y| + i * (1 + k) * e := by
    have := abs_sub_abs_le_abs_sub (val a * val b) (x * y)
    linarith only [this, h1]
  have hf : Fin64 (a * b) := F64.mul_fin ha.1 hb.1 (by
    have c1 := mul_le_mul (show 1 + (j + k + j * k) ≤ 2 by linarith only [hK]) h2 (abs_nonneg _)
      (by norm_num)
    have c2 : (2 : ℝ) ≤ 2 ^ 1015 := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have c3 : (3 : ℝ) * 2 ^ 1015 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = 8 + ((1015 : ℕ) : ℤ) by norm_num, zpow_add₀ (by norm_num), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    refine le_trans ?_ c3
    generalize (2 : ℝ) ^ 1015 = q at c1 c2 ⊢
    linarith only [h3, c1, c2, hi2])
  refine ⟨hf, ?_⟩
  have h4 := F64.roundAt_err (val a * val b)
  rw [← F64.mul_val hf] at h4
  change _ ≤ uu * _ + 2 ^ (-1075 : ℤ) at h4
  have h5 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * e := by
    rw [he, show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [h5] at h4
  have h6 := mul_le_mul_of_nonneg_left h3 hu.le
  have h7 := abs_sub_le (val (a * b)) (val a * val b) (x * y)
  have h8 := mul_le_mul_of_nonneg_right hl (abs_nonneg (x * y))
  have h9 := mul_le_mul_of_nonneg_right hii he0.le
  change _ ≤ l * |x * y| + i' * e
  clear_value e
  generalize uu = w at h4 h6 h8 h9
  linarith only [h1, h4, h6, h7, h8, h9]

/-- One part for `|u| ≤ 222`, without and with the last factor. -/
theorem part_small {X b k : Binary64} {t y q : ℝ} (hX : Ap X t (4 * uu) 1) (ht : |t| ≤ 2 ^ 1015)
    (hb : Rel b y (uu + 2 ^ (-90 : ℤ))) (hy : |y| ≤ 1) (hk : Fin64 k ∧ val k = q) (hq0 : 0 ≤ q)
    (hq : q ≤ 1) :
    F64.Close64 (X * b) (t * y) 4 ∧ F64.Close64 (X * b * k) (t * (y * q)) 4 := by
  have h1 : Ap (X * b) (t * y) (7 * uu) 2 := hX.mul hb hy ht (by positivity) (by norm_num [uu])
    (by positivity) (by norm_num [uu]) (by norm_num) (by norm_num) (by norm_num [uu]) (by norm_num [uu])
  have hty : |t * y| ≤ 2 ^ 1015 := by
    rw [abs_mul]
    exact (mul_le_mul ht hy (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  have h2 : Ap (X * b * k) (t * y * q) (9 * uu) 3 :=
    h1.mul (k := 0) ⟨hk.1, by rw [hk.2]; simp⟩ (by rwa [abs_of_nonneg hq0]) hty (by positivity)
      (by norm_num [uu]) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [uu])
      (by norm_num [uu])
  rw [mul_assoc t y q] at h2
  exact ⟨close64_of_rel h1.1 (by positivity) (by norm_num) h1.2 (by norm_num [uu]),
    close64_of_rel h2.1 (by positivity) (by norm_num) h2.2 (by norm_num [uu])⟩

theorem Ap.of_rel {w : Binary64} {v j l i : ℝ} (h : Rel w v j) (hl : j ≤ l) (hi : 0 ≤ i) : Ap w v l i :=
  ⟨h.1, (h.2.trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))).trans
    (le_add_of_nonneg_right (by positivity))⟩

private theorem eta_small : (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 200 := by
  rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- `πa - p`, bounded. -/
theorem low_le {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ 480) :
    |Real.pi * val a - val (piH * a)| ≤ 1 / 2 ^ 41 := by
  obtain ⟨⟨-, h1, h2⟩, -⟩ := arg_spec ha h
  rw [abs_sub_comm]
  refine h2.trans ((add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) eta_small).trans ?_)
  norm_num [uu]

section

variable {a : Binary64} (ha : Fin64 a) (h : |val a| ≤ 222)
include ha h

/-- `p`, and `cosh` there. -/
private theorem p_facts : Fin64 (piH * a) ∧ |val (piH * a)| ≤ 699 ∧ |Real.pi * val a| ≤ 698 ∧
    Real.cosh (val (piH * a)) ≤ 2 ^ 1010 ∧
    Real.cosh (val (piH * a)) ≤ 1001 / 1000 * Real.cosh (Real.pi * val a) := by
  have h480 : |val a| ≤ 480 := h.trans (by norm_num)
  obtain ⟨⟨f1, -, -⟩, -⟩ := arg_spec ha h480
  have hL := low_le ha h480
  have hT : |Real.pi * val a| ≤ 698 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul Real.pi_lt_d4.le h (abs_nonneg _) (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hp : |val (piH * a)| ≤ 699 := by
    have := abs_sub_abs_le_abs_sub (val (piH * a)) (Real.pi * val a)
    rw [abs_sub_comm] at this
    have h1 : (1 : ℝ) / 2 ^ 41 ≤ 1 := by norm_num
    linarith only [this, hL, hT, h1]
  refine ⟨f1, hp, hT, (cosh_le_exp_abs _).trans (exp_le_two_pow 1010 (hp.trans (by norm_num))), ?_⟩
  set L := Real.pi * val a - val (piH * a) with hLd
  have h2 := (hyp_add (h := Real.pi * val a) (d := -L) (by
    rw [abs_neg]; exact hL.trans (by norm_num))).2
  rw [show Real.pi * val a + -L = val (piH * a) by rw [hLd]; ring] at h2
  have h3 := (abs_le.1 h2).2
  have hc := Real.cosh_pos (Real.pi * val a)
  have h4 : |Real.sinh (Real.pi * val a) * L| ≤ 1 / 2 ^ 41 * Real.cosh (Real.pi * val a) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hL (abs_sinh_le_cosh _) (abs_nonneg _) (by positivity)
  have h5 := (abs_le.1 h4).1
  have h6 : L ^ 2 ≤ 1 / 2 ^ 41 := by
    rw [← sq_abs]
    exact (pow_le_of_le_one (abs_nonneg _) (hL.trans (by norm_num)) (by norm_num)).trans hL
  have h7 := mul_le_mul_of_nonneg_right h6 hc.le
  rw [neg_sq] at h3
  linarith only [h3, h5, h7, hc]

omit ha h in
private theorem lt_1024 {t : ℝ} (h : Real.cosh t ≤ 2 ^ 1010) : Real.cosh t < 2 ^ 1024 :=
  h.trans_lt (pow_lt_pow_right₀ (by norm_num) (by norm_num))

variable {sh ch : Binary64 → Binary64} (hs : Mathri.Sinh.SinhSpec64CR sh)
  (hc : Mathri.Sinh.CoshSpec64CR ch)
include hs hc

/-- **`cosh πa`** within `3·2^-53`. -/
theorem rel_coshF : Rel (coshF sh ch a) (Real.cosh (Real.pi * val a)) (3 * uu) := by
  have h480 : |val a| ≤ 480 := h.trans (by norm_num)
  obtain ⟨f1, -, -, h3, h4⟩ := p_facts ha h
  obtain ⟨-, f2, h5⟩ := arg_spec ha h480
  have hL := low_le ha h480
  have hc0 := Real.cosh_pos (val (piH * a))
  have h6 := (hyp_add (h := val (piH * a)) (d := Real.pi * val a - val (piH * a))
    (hL.trans (by norm_num))).2
  rw [add_sub_cancel] at h6
  refine corr (rel_cosh hc f1 (lt_1024 h3))
    (rel_sinh hs f1 ((abs_sinh_le_cosh _).trans_lt (lt_1024 h3))) (abs_of_pos hc0).le
    (abs_sinh_le_cosh _) f2 h5 (hL.trans (by norm_num)) h6 ?_ ?_
    (h3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  · rw [abs_of_pos (Real.cosh_pos _)]
    linarith only [h4, Real.cosh_pos (Real.pi * val a)]
  · exact le_trans (by norm_num) (Real.one_le_cosh _)

/-- **`sinh πa`** within `4·2^-53`, and half an ulp more where `a` is tiny. -/
theorem ap_sinhF : Ap (sinhF sh ch a) (Real.sinh (Real.pi * val a)) (4 * uu) 1 := by
  have h480 : |val a| ≤ 480 := h.trans (by norm_num)
  obtain ⟨f1, -, -, h3, h4⟩ := p_facts ha h
  obtain ⟨⟨-, -, h2⟩, f2, h5⟩ := arg_spec ha h480
  have hL := low_le ha h480
  have hS := rel_sinh hs f1 ((abs_sinh_le_cosh _).trans_lt (lt_1024 h3))
  obtain ⟨g1, g2⟩ := signF_abs ha
  have hlt := F64.lt_iff g1 c16th_spec.1
  rw [g2, c16th_spec.2] at hlt
  have hT0 := abs_nonneg (Real.pi * val a)
  unfold sinhF
  by_cases hc1 : |val a| < 1 / 16
  · rw [ite_eq_left (hlt.2 hc1)]
    refine ⟨hS.1, ?_⟩
    set T := Real.pi * val a with hTd
    set d := val (piH * a) - T with hd
    have hT : |T| ≤ 1 / 5 := by
      rw [hTd, abs_mul, abs_of_pos Real.pi_pos]
      have := mul_le_mul Real.pi_lt_d2.le hc1.le (abs_nonneg _) (by norm_num)
      norm_num at this ⊢; linarith only [this]
    have hd1 : |d| ≤ 1 / 2 ^ 41 := by rw [hd, abs_sub_comm]; exact hL
    have h6 := (hyp_add (h := T) (d := d) (hd1.trans (by norm_num))).1
    rw [show T + d = val (piH * a) by rw [hd]; ring] at h6
    have h7 : Real.cosh T ≤ 26 / 25 := by
      have h8 := (hyp_small (hT.trans (by norm_num))).2.1
      have h9 := pow_le_pow_left₀ (abs_nonneg _) hT 2
      rw [sq_abs] at h9
      norm_num at h9; linarith only [h8, h9]
    have hc0 := Real.cosh_pos T
    have h8 : |Real.sinh (val (piH * a)) - Real.sinh T| ≤ 53 / 50 * |d| := by
      have c1 := abs_sub_le (Real.sinh (val (piH * a))) (Real.sinh T + Real.cosh T * d) (Real.sinh T)
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hc0] at c1
      have c2 := mul_le_mul_of_nonneg_right h7 (abs_nonneg d)
      have c3 : 2 * d ^ 2 * Real.cosh T ≤ 1 / 100 * |d| := by
        have c4 := mul_le_mul (mul_le_mul_of_nonneg_right hd1 (abs_nonneg d)) h7 hc0.le
          (by positivity)
        have c5 : (1 : ℝ) / 2 ^ 41 ≤ 1 / 1000 := by norm_num
        have c6 := mul_le_mul_of_nonneg_right c5 (abs_nonneg d)
        rw [← sq_abs, sq]; linarith only [c4, c6]
      exact c1.trans ((add_le_add (h6.trans c3) c2).trans (by linarith only [abs_nonneg d]))
    have h9 := abs_le_abs_sinh T
    have h10 := hS.2
    have h11 := abs_sub_abs_le_abs_sub (Real.sinh (val (piH * a))) (Real.sinh T)
    have h12 := abs_sub_le (val (sh (piH * a))) (Real.sinh (val (piH * a))) (Real.sinh T)
    have h13 : (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 * 2 ^ (-1074 : ℤ) := by
      rw [show (-1075 : ℤ) = -1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have he0 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    change |d| ≤ 2 * uu * |T| + 2 ^ (-1075 : ℤ) at h2
    rw [h13] at h2
    generalize (2 : ℝ) ^ (-1074 : ℤ) = e at h2 he0 ⊢
    rw [uu_eq] at h2 h10 ⊢
    linarith only [h2, h8, h9, h10, h11, h12, he0, hT0]
  · rw [ite_eq_right (fun hh => hc1 (hlt.1 hh))]
    have hc0 := Real.cosh_pos (val (piH * a))
    have h6 := (hyp_add (h := val (piH * a)) (d := Real.pi * val a - val (piH * a))
      (hL.trans (by norm_num))).1
    rw [add_sub_cancel] at h6
    refine .of_rel (corr hS (rel_cosh hc f1 (lt_1024 h3)) (abs_sinh_le_cosh _)
      (abs_of_pos hc0).le f2 h5 (hL.trans (by norm_num)) h6 ?_ ?_
      (h3.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))) (by norm_num [uu]) (by norm_num)
    · have h7 := mul_cosh_le (Real.pi * val a)
      have h8 : 3 / 16 ≤ |Real.pi * val a| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have := mul_le_mul Real.pi_gt_three.le (not_lt.1 hc1) (by norm_num) Real.pi_pos.le
        linarith only [this]
      have h9 := Real.cosh_pos (Real.pi * val a)
      have h10 : 3 / 19 * Real.cosh (Real.pi * val a) ≤ |Real.sinh (Real.pi * val a)| := by
        set t := |Real.pi * val a|
        set c := Real.cosh (Real.pi * val a)
        set r := |Real.sinh (Real.pi * val a)|
        have c1 : 0 < 1 + t := by linarith only [h8]
        refine le_of_mul_le_mul_left ?_ c1
        have c2 := mul_le_mul_of_nonneg_right h8 h9.le
        linarith only [h7, c2]
      linarith only [h4, h10, h9]
    · exact le_trans (by norm_num) (Real.one_le_cosh _)

omit hs hc in
theorem hyp_bd : |Real.sinh (Real.pi * val a)| ≤ 2 ^ 1015 ∧ |Real.cosh (Real.pi * val a)| ≤ 2 ^ 1015 := by
  obtain ⟨-, -, h1, -⟩ := p_facts ha h
  have h2 : Real.cosh (Real.pi * val a) ≤ 2 ^ 1015 :=
    (cosh_le_exp_abs _).trans (exp_le_two_pow 1015 (h1.trans (by norm_num)))
  exact ⟨(abs_sinh_le_cosh _).trans h2, by rwa [abs_of_pos (Real.cosh_pos _)]⟩

end

end Mathri.Complex.Pi
