/-
`S = e^M + e^m - 1` from the two double-doubles (`Mathri.Special.Logaddexp.F32.nearA`), within their errors,
about `2^-92` (`nearA_spec`).
-/
module

public import Mathri.Special.Logaddexp.F32.P0.Dd
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Logaddexp.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem big1000 {z : ℝ} (h : |z| ≤ 2 ^ 10) : |z| ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- An exact difference: two values within a factor 2, of opposite signs. -/
theorem add_sterbenz {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h1 : val b ≤ 2 * -val a)
    (h2 : -val a ≤ 2 * val b) (ha : |val a| ≤ 2) (hb : |val b| ≤ 2) :
    Fin64 (a + b) ∧ val (a + b) = val a + val b := by
  have t := abs_add_le (val a) (val b)
  have f := add_fin fa fb (big64 (by
    have : (4 : ℝ) ≤ 2 ^ 64 := by norm_num
    linarith only [t, ha, hb, this]))
  refine ⟨f, ?_⟩
  rw [add_val f, show val a + val b = val b - -val a by ring]
  exact sterbenz (onGrid_val fb) (onGrid_neg (onGrid_val fa)) h1 h2

theorem nearA_spec {p1 p2 : Binary64 × Binary64} {v1 v2 : ℝ} (h1 : IsDd p1 v1) (h2 : IsDd p2 v2)
    (l1 : 1 / 4 ≤ v1) (l1' : v1 ≤ 1) (l2 : 1 / 2 ^ 15 ≤ v2) (l2' : v2 ≤ 3 / 4)
    (hS : |v1 + v2 - 1| ≤ v2 / 2 ^ 10) :
    Fin64 (nearA p1 p2) ∧
      |val (nearA p1 p2) - (v1 + v2 - 1)| ≤ |v1 + v2 - 1| / 2 ^ 52 + (1 + 1 / 2 ^ 5) / 2 ^ 92 := by
  obtain ⟨fh1, fl1, pos1, low1, err1⟩ := h1
  obtain ⟨fh2, fl2, pos2, low2, err2⟩ := h2
  obtain ⟨fm, vm⟩ := of_decodes (w := wm1) (q := -1) (by decide +kernel)
  push_cast at vm
  obtain ⟨a1, a2⟩ := abs_le.1 err1
  obtain ⟨a3, a4⟩ := abs_le.1 err2
  obtain ⟨b1, b2⟩ := abs_le.1 low1
  obtain ⟨b3, b4⟩ := abs_le.1 low2
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hh1 : val p1.1 ≤ 1 + 1 / 2 ^ 40 := by linarith only [a2, b1, l1', l1, pos1]
  have hh2 : val p2.1 ≤ 4 / 5 := by linarith only [a4, b3, l2', l2, pos2]
  obtain ⟨ft, fe, vt, hte⟩ := t2s_spec fh1 fm
    (by rw [abs_of_pos pos1]; exact (by linarith only [hh1] : val p1.1 ≤ 2).trans (by norm_num))
    (by rw [show val (ExecFloat.Binary.ofNatBits wm1 : Binary64) = -1 from vm]; norm_num)
  rw [show val (d64 wm1) = -1 from vm] at vt hte
  have r := rerr (val p1.1 + -1)
  rw [← vt] at r
  unfold nearA
  generalize t2s p1.1 (d64 wm1) = t at *
  have t60 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hz1 : |val p1.1 + -1| ≤ 4 / 5 := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, l1, l1', pos1, hh1]
  have r' : |val t.1 - (val p1.1 + -1)| ≤ 1 / 2 ^ 53 := by linarith only [r, hz1, t60]
  obtain ⟨r1, r2⟩ := abs_le.1 r'
  obtain ⟨fT, vT⟩ := add_sterbenz ft fh2
    (by linarith only [r1, r2, a1, a2, a3, a4, b1, b2, b3, b4, s1, s2, l2, hh1, hh2, pos2])
    (by linarith only [r1, r2, a1, a2, a3, a4, b1, b2, b3, b4, s1, s2, l2, hh1, hh2, pos2])
    (by obtain ⟨z1, z2⟩ := abs_le.1 hz1
        rw [abs_le]; constructor <;> linarith only [r1, r2, z1, z2])
    (by rw [abs_of_pos pos2]; linarith only [hh2])
  have c1 : |val p1.2 + val p2.2| ≤ 2 / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, b3, b4, hh1, hh2]
  obtain ⟨fU, -, hU⟩ := op_add fl1 fl2 (big1000 (c1.trans (by norm_num)))
  have hU' : |val (p1.2 + p2.2) - (val p1.2 + val p2.2)| ≤ 1 / 2 ^ 100 := by
    linarith only [hU, c1, t60]
  obtain ⟨u1, u2⟩ := abs_le.1 hU'
  obtain ⟨d1, d2⟩ := abs_le.1 c1
  have c2 : |val (p1.2 + p2.2) + val t.2| ≤ 3 / 2 ^ 49 := by
    rw [abs_le]; constructor <;> linarith only [u1, u2, d1, d2, hte, r1, r2]
  obtain ⟨fV, -, hV⟩ := op_add fU fe (big1000 (c2.trans (by norm_num)))
  have hV' : |val (p1.2 + p2.2 + t.2) - (val (p1.2 + p2.2) + val t.2)| ≤ 1 / 2 ^ 100 := by
    linarith only [hV, c2, t60]
  obtain ⟨w1, w2⟩ := abs_le.1 hV'
  have hv : |val (t.1 + p2.1) + val (p1.2 + p2.2 + t.2) - (v1 + v2 - 1)| ≤
      (1 + 1 / 2 ^ 6) / 2 ^ 92 := by
    rw [vT, abs_le]
    constructor <;> linarith only [w1, w2, u1, u2, hte, a1, a2, a3, a4, s2, l2']
  obtain ⟨e1, e2⟩ := abs_le.1 hv
  have hz := abs_sub_abs_le_abs_sub (val (t.1 + p2.1) + val (p1.2 + p2.2 + t.2)) (v1 + v2 - 1)
  have hz' : |val (t.1 + p2.1) + val (p1.2 + p2.2 + t.2)| ≤ |v1 + v2 - 1| + 1 / 2 ^ 90 := by
    linarith only [hz, hv]
  obtain ⟨fW, -, hW⟩ := op_add fT fV (big1000 (by linarith only [hz', hS, l2']))
  refine ⟨fW, ?_⟩
  have tri := abs_sub_le (val (t.1 + p2.1 + (p1.2 + p2.2 + t.2)))
    (val (t.1 + p2.1) + val (p1.2 + p2.2 + t.2)) (v1 + v2 - 1)
  have a0 := abs_nonneg (v1 + v2 - 1)
  linarith only [tri, hW, hz', hv, t60, a0]

end Mathri.Special.Logaddexp.F32
