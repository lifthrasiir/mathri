/-
`S = e^M + e^m - 1` from the series of `e^M - 1` and the double-double `e^m`
(`Mathri.Special.Logaddexp.F32.nearB`), for `-2^-13 ≤ M < 0`: within about `2^-79·|M|` (`nearB_spec`).
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Tail
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem nearB_spec {M : Binary64} (fM : Fin64 M) (g : F32.OnGrid (val M)) (hM : val M < 0)
    (h : -(1 / 2 ^ 13) ≤ val M) (hl : 1 / 2 ^ 149 ≤ -val M)
    {p2 : Binary64 × Binary64} {v2 : ℝ} (h2 : IsDd p2 v2)
    (l2 : -val M / 2 ≤ v2) (l2' : v2 ≤ -val M * (1 + 1 / 2 ^ 12))
    (hS : |Real.exp (val M) + v2 - 1| ≤ -val M / 2 ^ 12) :
    Fin64 (nearB M p2) ∧
      |val (nearB M p2) - (Real.exp (val M) + v2 - 1)| ≤
        |Real.exp (val M) + v2 - 1| / 2 ^ 51 + -val M * (9 / 8) / 2 ^ 79 := by
  obtain ⟨u, hu⟩ : ∃ u, u = -val M := ⟨_, rfl⟩
  have hMu : val M = -u := by rw [hu, neg_neg]
  have ua : |val M| = u := by rw [hMu, abs_neg, abs_of_pos (by linarith only [hu, hM])]
  obtain ⟨fh2, fl2, pos2, low2, err2⟩ := h2
  have hu13 : u ≤ 1 / 2 ^ 13 := by linarith only [hu, h]
  have u0 : 0 < u := by linarith only [hu, hM]
  obtain ⟨fs, vs, fH, vH⟩ := sq_exact fM g (by rw [ua]; exact hu13.trans (by norm_num))
  obtain ⟨q, hq, fq, qa, qe⟩ := tail_spec fM (by rw [ua]; exact hu13) (by rw [ua, hu]; exact hl) fs vs
  rw [show nearB M p2 = (M + p2.1 + M * M * d64 wHalf) + (p2.2 +
    (M * M) * M * (d64 wC3 + M * (d64 wC4 + M * (d64 wC5 + M * d64 wC6)))) from rfl, ← hq]
  rw [← hu] at l2 l2' hS hl ⊢
  rw [ua] at qa qe
  have u3 : u ^ 3 ≤ u / 2 ^ 26 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le hu13 2) u0.le
    have e : u ^ 3 = u * u ^ 2 := by ring
    rw [e]; refine this.trans (le_of_eq ?_); norm_num; ring
  have u30 : 0 < u ^ 3 := by positivity
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ u / 2 ^ 120 := by
    have e : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 149 / 2 ^ 120 := by
      rw [div_div, ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact e.trans (div_le_div_of_nonneg_right hl (by positivity))
  have x2 : val M ^ 2 ≤ u / 2 ^ 13 := by
    have := mul_le_mul_of_nonneg_left hu13 u0.le
    rw [hMu]; linarith only [this]
  have x20 : 0 ≤ val M ^ 2 := sq_nonneg _
  obtain ⟨a3, a4⟩ := abs_le.1 err2
  obtain ⟨b3, b4⟩ := abs_le.1 low2
  have hh2 : val p2.1 ≤ u * (1 + 1 / 2 ^ 11) := by linarith only [a4, b3, l2', l2, pos2, u0]
  have hh3 : u * (49 / 100) ≤ val p2.1 := by linarith only [a3, b4, l2', l2, pos2, u0]
  obtain ⟨fT, vT⟩ := add_sterbenz fM fh2 (by rw [← hu]; linarith only [hh2, u0])
    (by rw [← hu]
        obtain ⟨s1, s2⟩ := abs_le.1 hS
        obtain ⟨q1, q2⟩ := abs_le.1 qe
        obtain ⟨q3, q4⟩ := abs_le.1 qa
        linarith only [s1, q1, q2, q3, q4, u3, u0, u30, x2, x20, a3, a4, b3, b4, hh2, hMu, l2'])
    (by rw [ua]; exact hu13.trans (by norm_num))
    (by rw [abs_of_pos pos2]; linarith only [hh2, hu13, u0])
  set S0 := Real.exp (val M) + v2 - 1 with hS0
  obtain ⟨q1, q2⟩ := abs_le.1 qe
  obtain ⟨q3, q4⟩ := abs_le.1 qa
  obtain ⟨s1, s2⟩ := abs_le.1 (le_refl |S0|)
  have c1 : |val (M + p2.1) + val (M * M * d64 wHalf)| ≤ |S0| + u ^ 3 * (21 / 100) + u / 2 ^ 48 := by
    rw [vT, vH, abs_le]
    constructor <;> linarith only [q1, q2, q3, q4, s1, s2, a3, a4, b3, b4, hS0, hh2, l2', u0, u30]
  obtain ⟨fW, -, hW⟩ := op_add fT fH (big1000 (by linarith only [c1, hS, u3, hu13, u0]))
  have c2 : |val p2.2 + val q| ≤ u ^ 3 / 5 + u / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [q3, q4, b3, b4, hh2, u0]
  obtain ⟨fV, -, hV⟩ := op_add fl2 fq (big1000 (by linarith only [c2, u3, hu13, u0]))
  obtain ⟨w1, w2⟩ := abs_le.1 hW
  obtain ⟨w3, w4⟩ := abs_le.1 hV
  have c3 : |val (M + p2.1 + M * M * d64 wHalf) + val (p2.2 + q) - S0| ≤
      |S0| / 2 ^ 53 + u * (17 / 16) / 2 ^ 79 := by
    rw [vT, vH] at w1 w2 c1
    rw [abs_le]
    constructor <;> linarith only [w1, w2, w3, w4, c1, c2, q1, q2, a3, a4, hS0, u3, u0, tiny, l2']
  have c4 := abs_sub_abs_le_abs_sub (val (M + p2.1 + M * M * d64 wHalf) + val (p2.2 + q)) S0
  have p0 := abs_nonneg S0
  obtain ⟨fr, -, hr⟩ := op_add fW fV (big1000 (by linarith only [c3, c4, hS, hu13, u0]))
  refine ⟨fr, ?_⟩
  have tri := abs_sub_le (val (M + p2.1 + M * M * d64 wHalf + (p2.2 + q)))
    (val (M + p2.1 + M * M * d64 wHalf) + val (p2.2 + q)) S0
  linarith only [tri, hr, c3, c4, p0, u0, tiny]

end Mathri.Special.Logaddexp.F32
