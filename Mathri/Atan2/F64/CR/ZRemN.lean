/-
The remainder `n - z·d` of a quotient `z` near `n/d` without FMA (`Mathri.Atan2.z2Rem`), on split
operands: the product of the two high parts is exact, and the rest is off by about `2^-78·|n|`
(`z2_rem_n`).
-/
module

public import Mathri.Atan2.F64.CR.ZOps
import Mathri.Atan.F64.CR.ZTest
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64 Mathri.Atan FloatLib.Floats
open Mathri.NoFma (hi)

set_option exponentiation.threshold 2000

/-- Zero is split into zeros. -/
private theorem hi_zero {z : Binary64} (fz : Fin64 z) (h : val z = 0) :
    Fin64 (hi z 27) ∧ val (hi z 27) = 0 ∧ Fin64 (z - hi z 27) ∧ val (z - hi z 27) = 0 := by
  obtain ⟨f, -, -, -, h1⟩ := Mathri.NoFma.hi_spec fz (.inl h) 27 ⟨by norm_num, by norm_num⟩
  have h2 : val (hi z 27) = 0 := abs_nonpos_iff.1 (by rwa [h, abs_zero] at h1)
  have h3 : val z - val (hi z 27) = 0 := by rw [h, h2, sub_zero]
  have f' : Fin64 (z - hi z 27) := sub_fin fz f (by rw [h3, abs_zero]; positivity)
  exact ⟨f, h2, f', by rw [sub_exact f' (by rw [h3]; exact onGrid_zero), h3]⟩

set_option maxHeartbeats 1000000 in
/-- **The remainder** `n - z·d` of a quotient `z` near `n/d`, over `b`. -/
theorem z2_rem_n {z n d : Binary64} {b i N D : ℝ} (S : Sc b i) (hb0 : 1 / 2 ^ 600 ≤ b)
    (fz : Fin64 z) (fn : Fin64 n) (fd : Fin64 d) (en : val n * i = N) (ed : val d * i = D)
    (hD1 : 1 ≤ |D|) (hD2 : |D| ≤ 3) (hN : |N| ≤ 2) (hz : N = 0 → val z = 0)
    (hN0 : N = 0 ∨ 1 / 2 ^ 120 ≤ |N|)
    (ez : |val z - N / D| ≤ 3 / 9007199254740992 * |N / D| + 1 / 2 ^ 398) :
    Fin64 (z2Rem z n d) ∧ |val (z2Rem z n d) * i - (N - val z * D)| ≤ |N| / 2 ^ 74 + 1 / 2 ^ 396 := by
  have hD0 : 0 < |D| := by linarith only [hD1]
  have hDn : D ≠ 0 := abs_pos.1 hD0
  obtain ⟨E, sd⟩ := sc_split S hb0 fd (by rw [ed]; exact le_trans (by norm_num) hD1)
    (by rw [ed]; exact hD2.trans (by norm_num))
  obtain ⟨e2, b2⟩ := sc_parts S sd
  obtain ⟨ep, eep⟩ : ∃ ep, val (d - hi d 27) * i = ep := ⟨_, rfl⟩
  rw [eep, ed] at e2
  rw [ed, ← e2] at b2
  have eh : val (hi d 27) * i = D - ep := by linarith only [e2]
  unfold z2Rem
  rcases hN0 with h0 | hN0
  · -- everything is zero
    have hz0 := hz h0
    obtain ⟨g1, v1, g2, v2⟩ := hi_zero fz hz0
    have k : ∀ {x y : Binary64} {Y : ℝ}, Fin64 x → Fin64 y → val y * i = Y → val x = 0 →
        Fin64 (x * y) ∧ val (x * y) * i = 0 := fun {x y Y} fx fy ey h => by
      obtain ⟨f, v⟩ := S.mul_ex fx fy ey (by rw [h, zero_mul, abs_zero]; positivity)
        (by rw [h, zero_mul]; exact onGrid_zero)
      exact ⟨f, by rw [v, h, zero_mul]⟩
    have k' : ∀ {x y : Binary64}, Fin64 x → Fin64 y → val x * i = 0 → val y * i = 0 →
        Fin64 (x - y) ∧ val (x - y) * i = 0 := fun {x y} fx fy ex ey => by
      have h1 := (mul_eq_zero.1 ex).resolve_right S.i0.ne'
      have h2 := (mul_eq_zero.1 ey).resolve_right S.i0.ne'
      obtain ⟨f, v⟩ := S.sub_ex fx fy ex ey (by rw [sub_zero, abs_zero]; positivity)
        (by rw [h1, h2, sub_zero]; exact onGrid_zero)
      exact ⟨f, by rw [v, sub_zero]⟩
    obtain ⟨p1, w1⟩ := k g1 sd.fh rfl v1
    obtain ⟨p2, w2⟩ := k g1 sd.fl rfl v1
    obtain ⟨p3, w3⟩ := k g2 fd rfl v2
    obtain ⟨q1, u1⟩ := k' fn p1 (by rw [en, h0]) w1
    obtain ⟨q2, u2⟩ := k' q1 p2 u1 w2
    obtain ⟨q3, u3⟩ := k' q2 p3 u2 w3
    refine ⟨q3, ?_⟩
    rw [u3, h0, hz0, zero_mul, sub_zero, sub_zero, abs_zero, zero_div, zero_add]; positivity
  have hNp : 0 < |N| := lt_of_lt_of_le (by positivity) hN0
  -- `z·D` near `N`
  have hzD : |N - val z * D| ≤ |N| * (302 / 100 / 2 ^ 53) := by
    have e : N - val z * D = -((val z - N / D) * D) := by field_simp; ring
    have hq : |N / D| * |D| = |N| := by rw [abs_div]; field_simp
    rw [e, abs_neg, abs_mul]
    have k := mul_le_mul_of_nonneg_right ez hD0.le
    linarith only [k, hq, hD2, hN0]
  have hZ : |val z| * |D| ≤ |N| * (101 / 100) := by
    have := abs_sub N (N - val z * D)
    rw [sub_sub_cancel, abs_mul] at this
    linarith only [this, hzD, hNp]
  have hZ' : |N| * (99 / 100) ≤ |val z| * |D| := by
    have := abs_add_le (val z * D) (N - val z * D)
    rw [add_sub_cancel, abs_mul] at this
    linarith only [this, hzD, hNp]
  have za := abs_nonneg (val z)
  have hz3 : |val z| ≤ 3 := by
    have := mul_le_mul_of_nonneg_left hD1 za; linarith only [this, hZ, hN]
  have hzl : 1 / 2 ^ 122 ≤ |val z| := by
    have := mul_le_mul_of_nonneg_left hD2 za; linarith only [this, hZ', hN0]
  obtain ⟨F, sz⟩ := split27 fz (by
      rw [p900]
      exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hzl)
    (hz3.trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 1000))))
  obtain ⟨ze, eze⟩ : ∃ ze, val (z - hi z 27) = ze := ⟨_, rfl⟩
  have ezh : val (hi z 27) = val z - ze := by rw [← eze, sz.vl]; ring
  have bze : |ze| ≤ 1 / 2 ^ 25 * |val z| := by rw [← eze, sz.vl]; exact sz.bl
  have hEF : -1000 ≤ F + E := by
    have k1 : (2 : ℝ) ^ (-123 : ℤ) < 2 ^ (F + 1) := lt_of_lt_of_le (by norm_num) (hzl.trans sz.hi.le)
    have k2 : (2 : ℝ) ^ (-601 : ℤ) < 2 ^ (E + 1) := by
      refine lt_of_lt_of_le ?_ ((of_sc S (show (1 : ℝ) ≤ |val d * i| by rw [ed]; exact hD1)).trans sd.hi.le)
      rw [one_mul]
      refine lt_of_lt_of_le ?_ hb0
      rw [← p600]; exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 k2
    omega
  -- the partial products
  have b12 : |(val z - ze) * ep| ≤ |N| * (102 / 100 / 2 ^ 25) := by
    have k0 := sz.bh
    rw [ezh] at k0
    rw [abs_mul]
    have := mul_le_mul k0 b2 (abs_nonneg _) za
    linarith only [this, hZ, hNp]
  have b13 : |ze * D| ≤ |N| * (102 / 100 / 2 ^ 25) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right bze hD0.le
    linarith only [this, hZ, hNp]
  have e4 : N - (val z - ze) * (D - ep) = (N - val z * D) + (val z - ze) * ep + ze * D := by ring
  have b4 := abs_add_three (N - val z * D) ((val z - ze) * ep) (ze * D)
  obtain ⟨p1, w1⟩ := S.mul_ex sz.fh sd.fh eh (by
    rw [ezh]
    have := abs_sub N (N - (val z - ze) * (D - ep))
    rw [sub_sub_cancel, e4] at this
    linarith only [this, b4, b12, b13, hzD, hN]) (sz.mul_hh sd hEF)
  rw [ezh] at w1
  obtain ⟨p2, w2⟩ := S.mul sz.fh sd.fl eep (by rw [ezh]; linarith only [b12, hN])
  rw [ezh] at w2
  obtain ⟨p3, w3⟩ := S.mul sz.fl fd ed (by rw [eze]; linarith only [b13, hN])
  rw [eze] at w3
  have hg : OnGrid (val n - val (hi z 27 * hi d 27)) := by
    have k' : |val (hi z 27 * hi d 27) - val n| ≤ |val n| / 2 := by
      refine le_of_mul_le_mul_right ?_ S.i0
      have k1 : |val (hi z 27 * hi d 27) - val n| * i = |N - (val z - ze) * (D - ep)| := by
        rw [abs_sub_comm, ← w1, ← en, ← sub_mul, abs_mul, abs_of_pos S.i0]
      have k2 : |val n| / 2 * i = |N| / 2 := by rw [← en, abs_mul, abs_of_pos S.i0]; ring
      rw [k1, k2, e4]; linarith only [b4, b12, b13, hzD, hNp]
    rw [← neg_sub]; exact onGrid_neg (zt_sterb (onGrid_val fn) (onGrid_val p1) k')
  obtain ⟨q1, u1⟩ := S.sub_ex fn p1 en w1 (by rw [e4]; linarith only [b4, b12, b13, hzD, hN]) hg
  rw [e4] at u1
  generalize hi z 27 * hi d 27 = P1 at *
  generalize hi z 27 * (d - hi d 27) = P2 at *
  generalize (z - hi z 27) * d = P3 at *
  obtain ⟨x2, ex2⟩ : ∃ x, val P2 * i = x := ⟨_, rfl⟩
  obtain ⟨x3, ex3⟩ : ∃ x, val P3 * i = x := ⟨_, rfl⟩
  rw [ex2] at w2; rw [ex3] at w3
  set ρ := N - val z * D
  have e5 : ρ + (val z - ze) * ep + ze * D - x2 = ρ + ze * D + -(x2 - (val z - ze) * ep) := by ring
  have b5 := abs_add_three ρ (ze * D) (-(x2 - (val z - ze) * ep))
  rw [abs_neg] at b5
  obtain ⟨q2, u2⟩ := S.sub q1 p2 u1 ex2 (by rw [e5]; linarith only [b5, b12, b13, hzD, w2, hN])
  rw [e5] at u2
  obtain ⟨y, ey⟩ : ∃ y, val (n - P1 - P2) * i = y := ⟨_, rfl⟩
  rw [ey] at u2
  have b6 : |y - x3 - ρ| ≤ |N| * (32 / 10 / 2 ^ 78) + 4 / 2 ^ 400 := by
    rw [show y - x3 - ρ = (y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) -
      (x2 - (val z - ze) * ep) + -(x3 - ze * D) by ring]
    have k1 := abs_add_le ((y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) - (x2 - (val z - ze) * ep))
      (-(x3 - ze * D))
    have k2 := abs_sub (y - (ρ + ze * D + -(x2 - (val z - ze) * ep))) (x2 - (val z - ze) * ep)
    rw [abs_neg] at k1
    linarith only [k1, k2, u2, w2, w3, b5, b12, b13, hzD, hNp]
  have b7 := abs_le_of_sub b6
  obtain ⟨q3, u3⟩ := S.sub q2 p3 ey ex3 (by linarith only [b7, hzD, hN])
  refine ⟨q3, ?_⟩
  have := abs_sub_le (val (n - P1 - P2 - P3) * i) (y - x3) ρ
  linarith only [this, u3, b6, b7, hzD, hNp]

end Mathri.Atan2
