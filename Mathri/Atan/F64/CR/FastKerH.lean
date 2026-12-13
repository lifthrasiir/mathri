/-
The quotient of the table branch of the binary64 `atan` fast-path core as a binary64 program
(`Mathri.Atan.a64K2H`): every step finite and rounded once, then `k2H_q`, `k2H_res` and
`k2H_real` (`a64K2H_spec`): `hh + hl` is `(n + ql)/D` within `2^-70·|n + ql| + 2^-47·|ql|`.
-/
module

import Mathri.Atan.F64.CR.FastKerHR
public import Mathri.Atan.F64.CR.Fast
import Mathri.Atan.F64.CR.FastKerP
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

section

variable {a b : Binary64}

private theorem a64_add_e (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 64) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η := by
  obtain ⟨f, v⟩ := add_ok fa fb h; exact ⟨f, by rw [v]; exact roundAt_err _⟩

private theorem a64_sub_e (fa : Fin64 a) (fb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 64) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η := by
  obtain ⟨f, v⟩ := sub_ok fa fb h; exact ⟨f, by rw [v]; exact roundAt_err _⟩

private theorem a64_mul_e (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ u * |val a * val b| + η := by
  obtain ⟨f, v⟩ := mul_ok fa fb h; exact ⟨f, by rw [v]; exact roundAt_err _⟩

/-- A rounded quotient by `b ∈ [1/2, 4]`: finite, `b·RN(a/b)` within `|a|/2^53 + b/2^200` of `a`. -/
private theorem a64_div_e (fa : Fin64 a) (fb : Fin64 b) (hb0 : 1 / 2 ≤ val b) (ha : |val a| ≤ 16) :
    Fin64 (a / b) ∧ |val b * val (a / b) - val a| ≤ |val a| / 2 ^ 53 + val b / 2 ^ 200 := by
  have hb : 0 < val b := by linarith only [hb0]
  obtain ⟨f, v⟩ := div_ok fa fb hb.ne' (by
    rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]; linarith only [ha, hb0])
  exact ⟨f, by rw [v]; exact div_rn_mul hb⟩

end

private theorem a64_abs1 {v B : ℝ} (h : |v| ≤ B) (hB : B ≤ 1) : |v| ≤ 2 ^ 64 := by
  linarith only [h, hB, show (1 : ℝ) ≤ 2 ^ 64 by norm_num]

set_option maxHeartbeats 400000 in
/-- The quotient on the values of its steps. -/
private theorem a64K2H_core {n ql dh dl N1 hh pp pe b1 b2 b3 b4 b5 hl : Binary64} {x D : ℝ}
    (fn : Fin64 n) (fql : Fin64 ql) (fdh : Fin64 dh) (fdl : Fin64 dl) (hx1 : x ≤ 1)
    (hn : |val n| ≤ x / 2 ^ 7) (hql : |val ql| ≤ x / 2 ^ 50) (hdh0 : 1 - 1 / 2 ^ 20 ≤ val dh)
    (hdh1 : val dh ≤ 3) (hdl : |val dl| ≤ 21 / 2 ^ 54) (hD1 : 1 ≤ D)
    (hD : |val dh + val dl - D| ≤ 1 / 2 ^ 72)
    (gN1 : N1 = n + ql) (ghh : hh = N1 / dh) (gpp : pp = (a64Prod hh dh).1)
    (gpe : pe = (a64Prod hh dh).2) (gb1 : b1 = n - pp) (gb2 : b2 = b1 - pe) (gb3 : b3 = b2 + ql)
    (gb4 : b4 = hh * dl) (gb5 : b5 = b3 - b4) (ghl : hl = b5 / dh) :
    Fin64 hh ∧ Fin64 hl ∧ |val hh| ≤ |val n + val ql| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194 ∧
      |(val n + val ql) / D| ≤ |val n + val ql| ∧
      |val hh - (val n + val ql) / D| ≤ |val n + val ql| * (30 / 2 ^ 54) + 1 / 2 ^ 194 ∧
      |val hh + val hl - (val n + val ql) / D| ≤
        |val n + val ql| / 2 ^ 70 + |val ql| / 2 ^ 47 + 1 / 2 ^ 180 := by
  have hla : |val ql| ≤ 1 / 2 ^ 50 := hql.trans (by linarith only [hx1])
  have hdl' : |val dl| ≤ 1 / 2 ^ 48 := hdl.trans (by norm_num)
  have hN : |val n + val ql| ≤ 1 / 64 :=
    (abs_add_le _ _).trans (by linarith only [hn, hql, hx1])
  -- `N1`, `hh`
  obtain ⟨fN1, eN⟩ := a64_add_e fn fql (a64_abs1 hN (by norm_num))
  rw [← gN1] at fN1 eN
  have hN1 : |val N1| ≤ 1 / 32 := by
    have := abs_le_of_sub (weaken_η eN); linarith only [this, hN]
  obtain ⟨fhh, ehh⟩ := a64_div_e fN1 fdh (by linarith only [hdh0]) (by linarith only [hN1])
  rw [← ghh] at fhh ehh
  obtain ⟨q1, q2, q3⟩ := k2H_q hdh0 eN ehh hdh1
  have hhh : |val hh| ≤ 1 / 32 := by linarith only [q2, hN]
  -- the product
  have hdhp : 0 < val dh := by linarith only [hdh0]
  obtain ⟨fpp, fpe, epp, epe⟩ := a64Prod_any fhh fdh (by linarith only [hhh])
    (by rw [abs_of_pos hdhp]; linarith only [hdh0]) (by rw [abs_of_pos hdhp]; linarith only [hdh1])
  rw [← gpp] at fpp epp epe
  rw [← gpe] at fpe epe
  have hP : |val hh| * |val dh| ≤ 1 / 8 := by
    rw [abs_of_pos hdhp]
    have := mul_le_mul hhh hdh1 hdhp.le (by norm_num); linarith only [this]
  have hpp : |val pp| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val pp) (val hh * val dh)
    rw [abs_sub_comm] at epp
    have h2 : |val hh * val dh| ≤ 1 / 8 := by rw [abs_mul]; exact hP
    linarith only [this, epp, h2, hP]
  have hpe : |val pe| ≤ 1 := by
    have := abs_le_of_sub epe
    have h1 := abs_le_of_sub epp
    have h2 : |val hh * val dh - val pp| ≤ 1 / 2 := by linarith only [epp, hP]
    linarith only [this, h2, hP]
  -- the residual
  have hnpp : |val n - val pp| ≤ 2 := (abs_sub _ _).trans (by linarith only [hn, hpp, hx1])
  obtain ⟨fb1, e1⟩ := a64_sub_e fn fpp (by linarith only [hnpp])
  rw [← gb1] at fb1 e1
  have hb1 : |val b1| ≤ 3 := by have := abs_le_of_sub (weaken_η e1); linarith only [this, hnpp]
  have hb1p : |val b1 - val pe| ≤ 4 := (abs_sub _ _).trans (by linarith only [hb1, hpe])
  obtain ⟨fb2, e2⟩ := a64_sub_e fb1 fpe (by linarith only [hb1p])
  rw [← gb2] at fb2 e2
  have hb2 : |val b2| ≤ 5 := by have := abs_le_of_sub (weaken_η e2); linarith only [this, hb1p]
  have hb2l : |val b2 + val ql| ≤ 6 := (abs_add_le _ _).trans (by linarith only [hb2, hla])
  obtain ⟨fb3, e3⟩ := a64_add_e fb2 fql (by linarith only [hb2l])
  rw [← gb3] at fb3 e3
  have hb3 : |val b3| ≤ 7 := by have := abs_le_of_sub (weaken_η e3); linarith only [this, hb2l]
  have hhdl : |val hh * val dl| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hhh hdl' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fb4, e4⟩ := a64_mul_e fhh fdl (by linarith only [hhdl])
  rw [← gb4] at fb4 e4
  have hb4 : |val b4| ≤ 2 := by have := abs_le_of_sub (weaken_η e4); linarith only [this, hhdl]
  have hb34 : |val b3 - val b4| ≤ 9 := (abs_sub _ _).trans (by linarith only [hb3, hb4])
  obtain ⟨fb5, e5⟩ := a64_sub_e fb3 fb4 (by linarith only [hb34])
  rw [← gb5] at fb5 e5
  -- `b5` is small: the residual bound before dividing
  have hres := k2H_res (n := val n) (l := val ql) (hl := val hl) rfl hdh1 hdl' q1 q2 q3 epp epe e1 e2 e3
    e4 e5
  have hb5 : |val b5| ≤ 16 := by
    have h1 := abs_le_of_sub (weaken_η e5); linarith only [h1, hb34]
  obtain ⟨fhl, e6⟩ := a64_div_e fb5 fdh (by linarith only [hdh0]) hb5
  rw [← ghl] at fhl e6
  have hR := hres e6
  have hDp : 0 < D := by
    linarith only [hD1]
  obtain ⟨r0, r1, r2⟩ := k2H_real (Q := (val n + val ql) / D) (div_mul_cancel₀ _ hDp.ne') hD1 hdh0
    hdl hD q1 hR
  refine ⟨fhh, fhl, q2, r0, r1, r2.trans ?_⟩
  have := abs_nonneg (val n + val ql)
  have := abs_nonneg (val ql)
  linarith

/-- **The quotient** `a64K2H n ql dh dl`. -/
theorem a64K2H_spec {n ql dh dl : Binary64} {x D : ℝ}
    (fn : Fin64 n) (fql : Fin64 ql) (fdh : Fin64 dh) (fdl : Fin64 dl) (hx1 : x ≤ 1)
    (hn : |val n| ≤ x / 2 ^ 7) (hql : |val ql| ≤ x / 2 ^ 50) (hdh0 : 1 - 1 / 2 ^ 20 ≤ val dh)
    (hdh1 : val dh ≤ 3) (hdl : |val dl| ≤ 21 / 2 ^ 54) (hD1 : 1 ≤ D)
    (hD : |val dh + val dl - D| ≤ 1 / 2 ^ 72) :
    Fin64 (a64K2H n ql dh dl).1 ∧ Fin64 (a64K2H n ql dh dl).2 ∧
      |val (a64K2H n ql dh dl).1| ≤ |val n + val ql| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194 ∧
      |(val n + val ql) / D| ≤ |val n + val ql| ∧
      |val (a64K2H n ql dh dl).1 - (val n + val ql) / D| ≤
        |val n + val ql| * (30 / 2 ^ 54) + 1 / 2 ^ 194 ∧
      |val (a64K2H n ql dh dl).1 + val (a64K2H n ql dh dl).2 - (val n + val ql) / D| ≤
        |val n + val ql| / 2 ^ 70 + |val ql| / 2 ^ 47 + 1 / 2 ^ 180 := by
  unfold a64K2H
  dsimp only
  exact a64K2H_core fn fql fdh fdl hx1 hn hql hdh0 hdh1 hdl hD1 hD rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

end Mathri.Atan
