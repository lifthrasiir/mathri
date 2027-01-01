/-
`log2(1 - Y)` of a pair of any sign and size (`lg1m_any`), to about 2^-67 relatively: 0 and subnormal numbers included.
-/
module

public import Mathri.Special.BetaincReg.F64.Log1m
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.F64.DqPr
import Mathri.Real.Log2
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem log_ser {Y : ℝ} (h1 : |Y| ≤ 17 / 16 / 2 ^ 20) : |-(Y + Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))) - Real.log (1 - Y)| ≤ 1 / 2 ^ 79 * |Y| := by
  have h := Real.abs_log_sub_add_sum_range_le (x := Y) (by linarith only [h1]) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  push_cast at h
  rw [show -(Y + Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))) - Real.log (1 - Y) =
    -(0 + Y ^ (0 + 1) / (0 + 1) + Y ^ (1 + 1) / (1 + 1) + Y ^ (2 + 1) / (2 + 1) + Y ^ (3 + 1) / (3 + 1) + Real.log (1 - Y)) by ring, abs_neg]
  refine h.trans ?_
  have y0 := abs_nonneg Y
  rw [div_le_iff₀ (by linarith only [h1])]
  have h2 : |Y| ^ 4 ≤ (17 / 16 / 2 ^ 20) ^ 4 := pow_le_pow_left₀ y0 h1 4
  have h3 := mul_le_mul_of_nonneg_right h2 y0
  have h4 := mul_le_mul_of_nonneg_left h1 y0
  rw [show |Y| ^ (4 + 1) = |Y| ^ 4 * |Y| by ring]
  linarith only [h3, h4, y0]

/-- **`log(1 - Y)`**, of any sign and size. -/
theorem ln1m_any (b : Bool) {p : Pair} {Y : ℝ} (hp : Dw 0 p Y) (h1 : |Y| ≤ 33 / 32 / 2 ^ 20) :
    Da (1 / 2 ^ 68 * |Y| + 1 / 2 ^ 990) (ln1m b p) (Real.log (1 - Y)) := by
  have eY : val p.1 + val p.2 = Y := by
    have := hp.err
    rw [zero_div, zero_mul] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
  obtain ⟨y, hy⟩ : ∃ y, y = val p.1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = val p.2 := ⟨_, rfl⟩
  have n := hp.sh
  rw [← hy, ← hz] at n eY
  have y0 := abs_nonneg y
  have Y0 := abs_nonneg Y
  have a1 : |y| ≤ 1025 / 1024 * |Y| := by
    have := abs_sub_abs_le_abs_sub y Y
    rw [show y - Y = -z by rw [← eY]; ring, abs_neg] at this
    linarith only [this, n, y0, Y0]
  have y1 : |y| ≤ 17 / 16 / 2 ^ 20 := by linarith only [a1, h1]
  obtain ⟨f4, v4⟩ := of_decodes (w := 0x3fd0000000000000) (q := 1 / 4) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := 0x3fd5555555555555) (q := 6004799503160661 / 18014398509481984) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at v4 v3 v2
  have n1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  obtain ⟨g1, e1⟩ := pFm_wide (M := 3 / 8) b hp.fh f4 f3 (by
    rw [v4, ← hy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith only [y1]) (by rw [v3]; norm_num [abs_of_pos]) (by norm_num)
  rw [v4, v3, ← hy] at e1
  set c := pFm b p.1 (d64 0x3fd0000000000000) (d64 0x3fd5555555555555) with hc
  have e1' : |val c - (1 / 3 + y / 4)| ≤ 1 / 2 ^ 51 := by
    have a := abs_le.1 e1
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, n1]
  have yb := abs_le.1 y1
  have c1 : |val c| ≤ 3 / 8 := by
    have a := abs_le.1 e1'
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, yb.1, yb.2]
  have c2 : |y * val c| ≤ 1 / 2 ^ 20 := by
    rw [abs_mul]
    have := mul_le_mul y1 c1 (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨g2, e2⟩ := pFm_wide (M := 1 / 2) b hp.fh g1 f2 (by rw [← hy]; linarith only [c2]) (by rw [v2]; norm_num [abs_of_pos]) (by norm_num)
  rw [v2, ← hy] at e2
  set g := pFm b p.1 c (d64 0x3fe0000000000000) with hg
  obtain ⟨G, hG⟩ : ∃ G, G = 1 / 2 + y * (1 / 3 + y / 4) := ⟨_, rfl⟩
  have e3 : |val g - G| ≤ 9 / 4 / 2 ^ 53 := by
    have a : |y * (val c - (1 / 3 + y / 4))| ≤ 17 / 16 / 2 ^ 20 * (1 / 2 ^ 51) := by
      rw [abs_mul]; exact mul_le_mul y1 e1' (abs_nonneg _) (by norm_num)
    have h := T e2 a
    rw [show val g - (y * val c + 1 / 2) + y * (val c - (1 / 3 + y / 4)) = val g - G by rw [hG]; ring] at h
    linarith only [h, n1]
  have gb : |val g| ≤ 5 / 8 := by
    have a := abs_le.1 e2
    have c2' := abs_le.1 c2
    rw [abs_le]; constructor <;> linarith only [a.1, a.2, c2'.1, c2'.2, n1]
  -- the square, the product and the sum
  have q1 : |y * y| ≤ 17 / 16 / 2 ^ 20 * |y| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right y1 y0
  have big : (1 : ℝ) ≤ 2 ^ 995 ∧ (1 : ℝ) ≤ 2 ^ 1000 := ⟨one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  obtain ⟨g3, -, e4⟩ := op_mul hp.fh hp.fh (by rw [← hy]; linarith only [q1, y1, big.2])
  rw [← hy] at e4
  have t1 : |val (p.1 * p.1)| ≤ 18 / 16 / 2 ^ 20 * |y| + 1 / 2 ^ 1000 := by
    have h := T e4 (le_refl |y * y|)
    rw [sub_add_cancel] at h
    linarith only [h, q1, y0]
  have s1 : |val (p.1 * p.1) * val g| ≤ 3 / 4 / 2 ^ 20 * |y| + 1 / 2 ^ 1000 := by
    rw [abs_mul]
    have := mul_le_mul t1 gb (abs_nonneg _) (by positivity)
    linarith only [this, y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  obtain ⟨g4, -, e5⟩ := op_mul g3 g2 (s1.trans (by linarith only [y1, y0, n1, big.2]))
  have s2 : |val (p.1 * p.1 * g)| ≤ 7 / 8 / 2 ^ 20 * |y| + 3 / 2 ^ 1000 := by
    have h := T e5 s1
    rw [sub_add_cancel] at h
    linarith only [h, s1, y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  have s3 : |val p.2 + val (p.1 * p.1 * g)| ≤ 1 / 2 ^ 20 * |y| + 3 / 2 ^ 1000 := by
    have := T (n.trans_eq' (by rw [hz])) s2
    linarith only [this, y0]
  obtain ⟨g5, -, e6⟩ := op_add hp.fl g4 (s3.trans (by linarith only [y1, y0, n1, big.2]))
  have s4 : |val (p.2 + p.1 * p.1 * g)| ≤ 17 / 16 / 2 ^ 20 * |y| + 5 / 2 ^ 1000 := by
    have h := T e6 s3
    rw [sub_add_cancel] at h
    linarith only [h, s3, y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  obtain ⟨r1, r2, r3, r4⟩ := f2_any hp.fh g5 (by rw [← hy]; linarith only [y1, big.1]) (s4.trans (by linarith only [y1, y0, n1, big.1]))
  rw [← hy] at r4
  have a2 : |val (p.1 * p.1) * val g - y * y * G| ≤ 3 / 2 ^ 72 * |y| + 1 / 2 ^ 1000 := by
    have h2 : |y * y * (val g - G)| ≤ 17 / 16 / 2 ^ 20 * |y| * (9 / 4 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul q1 e3 (abs_nonneg _) (by positivity)
    have h3 : |(val (p.1 * p.1) - y * y) * val g| ≤ (1 / 2 ^ 53 * |y * y| + 1 / 2 ^ 1000) * (5 / 8) := by
      rw [abs_mul]; exact mul_le_mul e4 gb (abs_nonneg _) (by positivity)
    have h := T h2 h3
    rw [show y * y * (val g - G) + (val (p.1 * p.1) - y * y) * val g = val (p.1 * p.1) * val g - y * y * G by ring] at h
    refine h.trans ?_
    linarith only [q1, y0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  have b1 : |y * y * G - Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4))| ≤ 5 / 4 / 2 ^ 70 * |y| := by
    have e : y * y * G - Y * Y * (1 / 2 + Y * (1 / 3 + Y / 4)) =
        -z * ((y + Y) / 2 + (y * y + y * Y + Y * Y) / 3 + (y + Y) * (y * y + Y * Y) / 4) := by rw [hG, ← eY]; ring
    have Y1 := abs_le.1 h1
    have m1 : |y * y| ≤ 1 / 2 ^ 38 := by linarith only [q1, y1]
    have m2 : |y * Y| ≤ 1 / 2 ^ 38 := by rw [abs_mul]; have := mul_le_mul y1 h1 Y0 (by norm_num); linarith only [this]
    have m3 : |Y * Y| ≤ 1 / 2 ^ 38 := by rw [abs_mul]; have := mul_le_mul h1 h1 Y0 (by norm_num); linarith only [this]
    have m4 : |(y + Y) * (y * y + Y * Y)| ≤ 1 * (1 / 2 ^ 37) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith only [yb.1, Y1.1], by linarith only [yb.2, Y1.2]⟩) ((T m1 m3).trans (by norm_num)) (abs_nonneg _) (by norm_num)
    have m1' := abs_le.1 m1
    have m2' := abs_le.1 m2
    have m3' := abs_le.1 m3
    have m4' := abs_le.1 m4
    have w1 : |(y + Y) / 2 + (y * y + y * Y + Y * Y) / 3 + (y + Y) * (y * y + Y * Y) / 4| ≤ 9 / 8 / 2 ^ 20 :=
      abs_le.2 ⟨by linarith only [yb.1, Y1.1, m1'.1, m2'.1, m3'.1, m4'.1], by linarith only [yb.2, Y1.2, m1'.2, m2'.2, m3'.2, m4'.2]⟩
    rw [e, abs_mul, abs_neg]
    have := mul_le_mul n w1 (abs_nonneg _) (by positivity)
    linarith only [this, y0]
  have fin := T (T (T (T r4 e6) e5) (T a2 b1)) ((abs_neg _).trans_le (log_ser (h1.trans (by norm_num))))
  have v1 : val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).1) = -val (pF2 p.1 (p.2 + p.1 * p.1 * g)).1 := val_neg r1
  have v2 : val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).2) = -val (pF2 p.1 (p.2 + p.1 * p.1 * g)).2 := val_neg r2
  refine ⟨neg_fin r1, neg_fin r2, ?_, ?_⟩
  · change |val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).2)| ≤ |val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).1)| / 2 ^ 50
    rw [v1, v2, abs_neg, abs_neg]
    linarith only [r3, abs_nonneg (val (pF2 p.1 (p.2 + p.1 * p.1 * g)).1)]
  · change |val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).1) + val (-(pF2 p.1 (p.2 + p.1 * p.1 * g)).2) - _| ≤ _
    rw [v1, v2, ← abs_neg]
    refine le_trans (le_of_eq ?_) (fin.trans ?_)
    · congr 1; rw [← hz]; linear_combination eY
    · have n2 : (1 : ℝ) / 2 ^ 1000 * 1024 = 1 / 2 ^ 990 := by norm_num
      linarith only [a1, s4, s3, s1, Y0, y0, n2, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]

/-- **`log2(1 - Y)`**, of any sign and size. -/
theorem lg1m_any (b : Bool) {p : Pair} {Y : ℝ} (hp : Dw 0 p Y) (h1 : |Y| ≤ 33 / 32 / 2 ^ 20) :
    Da (1 / 2 ^ 67 * |Y| + 1 / 2 ^ 860) (lg1m b p) (Real.logb 2 (1 - Y)) := by
  have h := ln1m_any b hp h1
  have i := iln2P_ok.1
  have L0 := Mathri.Real.log2_pos
  have L2 := Mathri.Real.log2_gt
  have Y0 := abs_nonneg Y
  have b0 : |1 / Real.log 2| ≤ 3 / 2 := by rw [abs_of_pos (by positivity), div_le_iff₀ L0]; linarith only [L2]
  obtain ⟨X, hX⟩ : ∃ X, X = val (ln1m b p).1 + val (ln1m b p).2 := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = val iln2P.1 + val iln2P.2 := ⟨_, rfl⟩
  have eX := h.err
  have eJ := i.err
  rw [← hX] at eX
  rw [← hJ] at eJ
  have eJ' : |J - 1 / Real.log 2| ≤ 1 / 2 ^ 99 := eJ.trans (by have := mul_le_mul_of_nonneg_left b0 (by norm_num : (0 : ℝ) ≤ 1 / 16 / 2 ^ 100); linarith only [this])
  have n1 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 900 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 60 := by norm_num
  have l : |Real.log (1 - Y)| ≤ 9 / 8 * |Y| := by
    have h1' := abs_le.1 h1
    have p1 : 0 < 1 - Y := by linarith only [h1'.2]
    have l1 := Real.log_le_sub_one_of_pos p1
    have l2 := Real.log_le_sub_one_of_pos (inv_pos.2 p1)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one p1.ne'] at l2
    have l3 : |(1 - (1 - Y)) / (1 - Y)| ≤ 9 / 8 * |Y| := by
      rw [abs_div, abs_of_pos p1, div_le_iff₀ p1, show 1 - (1 - Y) = Y by ring]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) / 9 ≤ 1 - Y by linarith only [h1'.2]) Y0
      linarith only [this]
    exact abs_le.2 ⟨by linarith only [l2, (abs_le.1 l3).2], by linarith only [l1, neg_abs_le Y, Y0]⟩
  have aX : |X| ≤ 10 / 8 * |Y| + 1 / 2 ^ 990 := by
    have := T eX l
    rw [sub_add_cancel] at this
    linarith only [this, Y0]
  have aJ : |J| ≤ 2 := by
    have := T eJ' b0
    rw [sub_add_cancel] at this
    linarith only [this]
  have m := pMul_any b (Da.self h) (Da.self i) (M := 2) (by norm_num) (by norm_num) (by rw [← hX]; linarith only [aX, h1, n1, n2]) (by rw [← hJ]; exact aJ)
  rw [← hX, ← hJ] at m
  refine Da.mono (Da.to m (F := 4 / 3 / 2 ^ 67 * |Y| * (3 / 4) - 1 / 2 ^ 80 * |Y| + 3 / 2 ^ 900) ?_) ?_
  · rw [Real.logb, div_eq_mul_one_div, show X * J - Real.log (1 - Y) * (1 / Real.log 2) = (X - Real.log (1 - Y)) * (1 / Real.log 2) + X * (J - 1 / Real.log 2) by ring]
    have t := abs_add_le ((X - Real.log (1 - Y)) * (1 / Real.log 2)) (X * (J - 1 / Real.log 2))
    rw [abs_mul, abs_mul] at t
    have m1 := mul_le_mul eX b0 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul aX eJ' (abs_nonneg _) (by positivity)
    linarith only [t, m1, m2, Y0, n1, (by positivity : (0 : ℝ) < 1 / 2 ^ 990)]
  · have m2 : |X * J| ≤ (10 / 8 * |Y| + 1 / 2 ^ 990) * 2 := by rw [abs_mul]; exact mul_le_mul aX aJ (abs_nonneg _) (by positivity)
    have n3 : (2 : ℝ) / 2 ^ 870 + 8 / 2 ^ 900 ≤ 1 / 2 ^ 860 := by norm_num
    linarith only [m2, Y0, n1, n3, (by positivity : (0 : ℝ) < 1 / 2 ^ 990)]

end Mathri.Special.BetaincInv.F64
