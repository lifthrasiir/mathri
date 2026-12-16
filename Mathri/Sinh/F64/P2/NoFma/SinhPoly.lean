/-
The path of the binary64 `sinh_p2` without FMA on `2^-27 ≤ a < 1/2` (`Mathri.Sinh.h2nShPolyF`) is
within 2 ulp of `sinh a` (`h2nShPoly_spec`).

`y = (a·w)·P + a` with `w = a·a` and `P = S3 + w·(S5 + … + w·S13)` by Horner steps of a product and
a sum (`Mathri.Sinh.h2nHorner`): each costs the FMA step's error and the product's rounding, at most
`2u·|w·p|`, `P` within `0.72·2^-55` of `S3 + s·(…)`, `s = a²`. The rest is the FMA path's
(`Mathri.Sinh.h2ShPoly_spec`): the coefficients against Taylor's, Taylor's polynomial against
`sinh a` (`Mathri.Sinh.h2_sinh_taylor13`); the last product's rounding adds `0.09·2^-53·a`.
`h2nShD` and `h2nShC` are copies of private lemmas of `Mathri.Sinh.F64.P2.SinhPoly`.
-/
module

public import Mathri.Sinh.F64.P2.NoFma.Fn
public import Mathri.Sinh.F64.P2.SinhPoly
import Mathri.Sinh.F64.P2.NoFma.Err
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A nested step of the coefficients' errors, `|d + s·X|` for `s ≤ 1/4`. -/
private theorem h2nShD {d X s : ℝ} (hd : |d| ≤ 1 / 2 ^ 56) (hX : |X| ≤ 4 / 3 / 2 ^ 56)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) : |d + s * X| ≤ 4 / 3 / 2 ^ 56 := by
  have := pm (show |s| ≤ 1 / 4 by rw [abs_of_nonneg hs0]; exact hs) hX
  refine (abs_add_le _ _).trans ?_
  linarith only [this, hd]

/-- A coefficient's value: within `2^-56` of `c`, and bounded. -/
private theorem h2nShC {w : ℕ} {q c : ℚ} {B : ℝ} (hd : decodes w q = true)
    (hq : |q - c| ≤ 1 / 2 ^ 56) (hB : |(c : ℝ)| + 1 / 2 ^ 56 ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - c| ≤ 1 / 2 ^ 56 ∧ |val (d64 w)| ≤ B := by
  obtain ⟨f, v⟩ := of_decodes hd
  have h : |val (d64 w) - c| ≤ 1 / 2 ^ 56 := by
    rw [v]
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hq).1
    have := (Rat.cast_le (K := ℝ)).2 (abs_le.1 hq).2
    push_cast at *
    rw [abs_le]; constructor <;> linarith
  exact ⟨f, h, by have := abs_le_of_sub h; linarith only [this, hB]⟩

set_option maxHeartbeats 1000000 in
/-- The Horner part, `P ≈ S3 + s·(S5 + …)`. -/
private theorem h2nShHorner {W : H2Words} {w : Binary64} {s : ℝ} (gw : Fin64 w)
    (hws : |val w - s| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200) (hwR : |val w| ≤ 2501 / 10000)
    (hsa : |s| ≤ 1 / 4)
    (f3 : Fin64 (d64 W.wS3)) (f5 : Fin64 (d64 W.wS5)) (f7 : Fin64 (d64 W.wS7))
    (f9 : Fin64 (d64 W.wS9)) (f11 : Fin64 (d64 W.wS11)) (f13 : Fin64 (d64 W.wS13))
    (b3 : |val (d64 W.wS3)| ≤ 16668 / 100000) (b5 : |val (d64 W.wS5)| ≤ 834 / 100000)
    (b7 : |val (d64 W.wS7)| ≤ 1985 / 10 ^ 7) (b9 : |val (d64 W.wS9)| ≤ 2756 / 10 ^ 9)
    (b11 : |val (d64 W.wS11)| ≤ 2506 / 10 ^ 11) (b13 : |val (d64 W.wS13)| ≤ 1606 / 10 ^ 13) :
    Fin64 (h2nShP W w) ∧
    |val (h2nShP W w) -
      (val (d64 W.wS3) + s * (val (d64 W.wS5) + s * (val (d64 W.wS7) + s * (val (d64 W.wS9) +
      s * (val (d64 W.wS11) + s * val (d64 W.wS13))))))| ≤ 1 / 2 ^ 55 ∧
    |val (h2nShP W w)| ≤ 17 / 100 := by
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  have z0 : ∀ v : ℝ, |v - v| ≤ 0 := fun v => by simp
  -- p11
  obtain ⟨g11, e11, -⟩ := h2nMadd gw f13 f11 hw1 b13 b11 (by norm_num)
  set p11 := w * d64 W.wS13 + d64 W.wS11
  have e11' : |val p11 - (val w * val (d64 W.wS13) + val (d64 W.wS11))| ≤
      1 / 9007199254740992 * |val w * val (d64 W.wS13) + val (d64 W.wS11)| +
        (1 / 2 ^ 52 * (2501 / 10000 * (1606 / 10 ^ 13)) + 1 / 2 ^ 198) := by
    have := pm hwR b13; linarith only [e11, this]
  have E11 : |val p11 - (val (d64 W.wS11) + s * val (d64 W.wS13))| ≤ 1 / 2 ^ 77 :=
    (h2nHorner hws hwR b13 (z0 _) b11 e11').trans (by norm_num)
  have H11 : |val (d64 W.wS11) + s * val (d64 W.wS13)| ≤ 2547 / 10 ^ 11 :=
    (abs_add_le _ _).trans (by have := pm hsa b13; linarith only [this, b11])
  have a11 : |val p11| ≤ 2548 / 10 ^ 11 := by
    have := abs_le_of_sub E11; linarith only [this, H11]
  -- p9
  obtain ⟨g9, e9, -⟩ := h2nMadd gw g11 f9 hw1 a11 b9 (by norm_num)
  set p9 := w * p11 + d64 W.wS9
  set Q11 := val (d64 W.wS11) + s * val (d64 W.wS13)
  have e9' : |val p9 - (val w * val p11 + val (d64 W.wS9))| ≤
      1 / 9007199254740992 * |val w * val p11 + val (d64 W.wS9)| +
        (1 / 2 ^ 52 * (2501 / 10000 * (2548 / 10 ^ 11)) + 1 / 2 ^ 198) := by
    have := pm hwR a11; linarith only [e9, this]
  have E9 : |val p9 - (val (d64 W.wS9) + s * Q11)| ≤ 1 / 2 ^ 71 :=
    (h2nHorner hws hwR H11 E11 b9 e9').trans (by norm_num)
  have H9 : |val (d64 W.wS9) + s * Q11| ≤ 28 / 10 ^ 7 :=
    (abs_add_le _ _).trans (by have := pm hsa H11; linarith only [this, b9])
  have a9 : |val p9| ≤ 29 / 10 ^ 7 := by have := abs_le_of_sub E9; linarith only [this, H9]
  -- p7
  obtain ⟨g7, e7, -⟩ := h2nMadd gw g9 f7 hw1 a9 b7 (by norm_num)
  set p7 := w * p9 + d64 W.wS7
  set Q9 := val (d64 W.wS9) + s * Q11
  have e7' : |val p7 - (val w * val p9 + val (d64 W.wS7))| ≤
      1 / 9007199254740992 * |val w * val p9 + val (d64 W.wS7)| +
        (1 / 2 ^ 52 * (2501 / 10000 * (29 / 10 ^ 7)) + 1 / 2 ^ 198) := by
    have := pm hwR a9; linarith only [e7, this]
  have E7 : |val p7 - (val (d64 W.wS7) + s * Q9)| ≤ 1 / 2 ^ 65 :=
    (h2nHorner hws hwR H9 E9 b7 e7').trans (by norm_num)
  have H7 : |val (d64 W.wS7) + s * Q9| ≤ 2 / 10 ^ 4 :=
    (abs_add_le _ _).trans (by have := pm hsa H9; linarith only [this, b7])
  have a7 : |val p7| ≤ 21 / 10 ^ 5 := by have := abs_le_of_sub E7; linarith only [this, H7]
  -- p5
  obtain ⟨g5, e5, -⟩ := h2nMadd gw g7 f5 hw1 a7 b5 (by norm_num)
  set p5 := w * p7 + d64 W.wS5
  set Q7 := val (d64 W.wS7) + s * Q9
  have e5' : |val p5 - (val w * val p7 + val (d64 W.wS5))| ≤
      1 / 9007199254740992 * |val w * val p7 + val (d64 W.wS5)| +
        (1 / 2 ^ 52 * (2501 / 10000 * (21 / 10 ^ 5)) + 1 / 2 ^ 198) := by
    have := pm hwR a7; linarith only [e5, this]
  have E5 : |val p5 - (val (d64 W.wS5) + s * Q7)| ≤ 1 / 2 ^ 59 :=
    (h2nHorner hws hwR H7 E7 b5 e5').trans (by norm_num)
  have H5 : |val (d64 W.wS5) + s * Q7| ≤ 84 / 10 ^ 4 :=
    (abs_add_le _ _).trans (by have := pm hsa H7; linarith only [this, b5])
  have a5 : |val p5| ≤ 85 / 10 ^ 4 := by have := abs_le_of_sub E5; linarith only [this, H5]
  -- P
  obtain ⟨g3, e3, -⟩ := h2nMadd gw g5 f3 hw1 a5 b3 (by norm_num)
  set P := w * p5 + d64 W.wS3
  set Q5 := val (d64 W.wS5) + s * Q7
  have e3' : |val P - (val w * val p5 + val (d64 W.wS3))| ≤
      1 / 9007199254740992 * |val w * val p5 + val (d64 W.wS3)| +
        (1 / 2 ^ 52 * (2501 / 10000 * (85 / 10 ^ 4)) + 1 / 2 ^ 198) := by
    have := pm hwR a5; linarith only [e3, this]
  have E3 : |val P - (val (d64 W.wS3) + s * Q5)| ≤ 1 / 2 ^ 55 :=
    (h2nHorner hws hwR H5 E5 b3 e3').trans (by norm_num)
  have H3 : |val (d64 W.wS3) + s * Q5| ≤ 169 / 1000 :=
    (abs_add_le _ _).trans (by have := pm hsa H5; linarith only [this, b3])
  have aP : |val P| ≤ 17 / 100 := by have := abs_le_of_sub E3; linarith only [this, H3]
  exact ⟨g3, E3, aP⟩

set_option maxHeartbeats 2000000 in
/-- **The path** on finite `2^-27 ≤ a < 1/2`: within 2 ulp of `sinh a`. -/
theorem h2nShPoly_spec {W : H2Words} {s3 s5 s7 s9 s11 s13 : ℚ}
    (hS : H2ShInst W s3 s5 s7 s9 s11 s13) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 2) :
    Fin64 (h2nShPolyF W a) ∧
      |val (h2nShPolyF W a) - Real.sinh (val a)| ≤ 2 * ulp (Real.sinh (val a)) := by
  have hdec := hS.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨d3, d5⟩, d7⟩, d9⟩, d11⟩, d13⟩ := hdec
  obtain ⟨f3, c3, b3⟩ := h2nShC (B := 16668 / 100000) d3 hS.c3 (by norm_num)
  obtain ⟨f5, c5, b5⟩ := h2nShC (B := 834 / 100000) d5 hS.c5 (by norm_num)
  obtain ⟨f7, c7, b7⟩ := h2nShC (B := 1985 / 10 ^ 7) d7 hS.c7 (by norm_num)
  obtain ⟨f9, c9, b9⟩ := h2nShC (B := 2756 / 10 ^ 9) d9 hS.c9 (by norm_num)
  obtain ⟨f11, c11, b11⟩ := h2nShC (B := 2506 / 10 ^ 11) d11 hS.c11
    (by norm_num)
  obtain ⟨f13, c13, b13⟩ := h2nShC (B := 1606 / 10 ^ 13) d13 hS.c13
    (by norm_num)
  push_cast at c3 c5 c7 c9 c11 c13
  set A := val a with hAd
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hAa : |A| ≤ 1 / 2 := by rw [abs_of_pos hA0]; exact h1.le
  have hAA : |A| ≤ A := (abs_of_pos hA0).le
  set s := A * A with hsd
  have hs0 : 0 ≤ s := mul_self_nonneg A
  have hs1 : s ≤ 1 / 4 := by
    have := mul_le_mul h1.le h1.le hA0.le (by norm_num); linarith only [this]
  have hsa : |s| ≤ 1 / 4 := by rw [abs_of_nonneg hs0]; exact hs1
  -- w
  obtain ⟨gw, ew, aw⟩ := rn_mul fa fa hAa hAa (by norm_num)
  set w := a * a
  have ew' := weaken_η ew
  rw [← hsd, abs_of_nonneg hs0] at ew'
  have hws : |val w - s| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ew', this]
  have hwR : |val w| ≤ 2501 / 10000 := by
    have := abs_le_of_sub hws; rw [abs_of_nonneg hs0] at this; linarith only [this, hs1]
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  obtain ⟨g3, E3, aP⟩ := h2nShHorner gw hws hwR hsa f3 f5 f7 f9 f11 f13 b3 b5 b7 b9 b11 b13
  set P := h2nShP W w
  set Q3 := (val (d64 W.wS3) + s * (val (d64 W.wS5) + s * (val (d64 W.wS7) + s * (val (d64 W.wS9) +
      s * (val (d64 W.wS11) + s * val (d64 W.wS13))))))
  -- a·w
  have hAw : |A * val w| ≤ 2501 / 10000 * A := by
    have := pm hAA hwR; linarith only [this]
  obtain ⟨gaw, eaw, -⟩ := rn_mul fa gw hAa hw1 (by norm_num)
  set aw := a * w
  have eaw' := weaken_η eaw
  have haw : |val aw - A * val w| ≤ 2501 / 10000 * A / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hAw (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eaw', this]
  have aaw : |val aw| ≤ 2502 / 10000 * A := by
    have k1 := abs_le_of_sub haw
    have k2 : (1 : ℝ) / 2 ^ 200 ≤ A / 2 ^ 100 := by
      have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 100 := by norm_num
      linarith only [this, h0]
    linarith only [k1, k2, hAw, hA0]
  have aaw1 : |val aw| ≤ 1 := by linarith only [aaw, h1]
  obtain ⟨gy, ey, -⟩ := h2nMadd gaw g3 fa aaw1 aP hAa (by norm_num)
  have hy : h2nShPolyF W a = aw * P + a := rfl
  rw [hy]
  refine ⟨gy, ?_⟩
  -- the terms
  have hη : (1 : ℝ) / 2 ^ 200 ≤ A / 2 ^ 170 := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 170 := by norm_num
    linarith only [this, h0]
  have hη2 : (1 : ℝ) / 2 ^ 198 ≤ A / 2 ^ 168 := by
    have : (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 ^ 27 / 2 ^ 168 := by norm_num
    linarith only [this, h0]
  have t1 : |val (aw * P + a) - (val aw * val P + A)| ≤
      11277 / 10000 * A / 2 ^ 53 + 1 / 2 ^ 198 := by
    have hp := pm aaw aP
    have h := (abs_add_le (val aw * val P) A).trans (add_le_add hp hAA)
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ey, this, hp, hA0]
  have t2 : |(val aw - A * val w) * val P| ≤
      (2501 / 10000 * A / 2 ^ 53 + 1 / 2 ^ 200) * (17 / 100) := pm haw aP
  have t3 : |A * (val w - s) * val P| ≤ A * (1 / 2 ^ 55 + 1 / 2 ^ 200) * (17 / 100) :=
    pm (pm hAA hws) aP
  have t4 : |A * s * (val P - Q3)| ≤ A * (1 / 4) * (1 / 2 ^ 55) := pm (pm hAA hsa) E3
  -- the coefficients against Taylor's
  set T := 1 / 6 + s * (1 / 120 + s * (1 / 5040 + s * (1 / 362880 + s * (1 / 39916800 +
    s * (1 / 6227020800))))) with hTd
  have hQT : |Q3 - T| ≤ 4 / 3 / 2 ^ 56 := by
    have e : Q3 - T = (val (d64 W.wS3) - 1 / 6) + s * ((val (d64 W.wS5) - 1 / 120) +
        s * ((val (d64 W.wS7) - 1 / 5040) + s * ((val (d64 W.wS9) - 1 / 362880) +
        s * ((val (d64 W.wS11) - 1 / 39916800) + s * (val (d64 W.wS13) - 1 / 6227020800))))) := by
      simp only [Q3, hTd]; ring
    rw [e]
    have k13 : |val (d64 W.wS13) - 1 / 6227020800| ≤ 4 / 3 / 2 ^ 56 := c13.trans (by norm_num)
    exact h2nShD c3 (h2nShD c5 (h2nShD c7 (h2nShD c9 (h2nShD c11 k13 hs0 hs1) hs0 hs1) hs0 hs1)
      hs0 hs1) hs0 hs1
  have t5 : |A * s * (Q3 - T)| ≤ A * (1 / 4) * (4 / 3 / 2 ^ 56) := pm (pm hAA hsa) hQT
  have t6 := h2_sinh_taylor13 hA0.le (by linarith only [h1])
  have hA14 : A ^ 14 ≤ (1 / 2) ^ 14 := pow_le_pow_left₀ hA0.le h1.le 14
  have hA15 : A ^ 15 ≤ A * (1 / 2) ^ 14 := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hA14 hA0.le
  have eT : A + A ^ 3 * (1 / 6 + A ^ 2 * (1 / 120 + A ^ 2 * (1 / 5040 + A ^ 2 * (1 / 362880 +
      A ^ 2 * (1 / 39916800 + A ^ 2 * (1 / 6227020800)))))) = A + A * s * T := by
    simp only [hTd, hsd]; ring
  rw [eT] at t6
  have e : val (aw * P + a) - Real.sinh A =
      (val (aw * P + a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3) +
      A * s * (Q3 - T) - (Real.sinh A - (A + A * s * T)) := by ring
  rw [e]
  have r1 := abs_sub ((val (aw * P + a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3) +
      A * s * (Q3 - T)) (Real.sinh A - (A + A * s * T))
  have r2 := abs_add_le ((val (aw * P + a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3))
      (A * s * (Q3 - T))
  have r3 := abs_add4 (val (aw * P + a) - (val aw * val P + A))
      ((val aw - A * val w) * val P) (A * (val w - s) * val P) (A * s * (val P - Q3))
  have hsh : A ≤ Real.sinh A := Real.self_le_sinh_iff.2 hA0.le
  have hu := ulp_ge (Real.sinh A)
  rw [abs_of_pos (by linarith only [hsh, hA0])] at hu
  have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [this] at hu
  have hT2 : (1 / 2 : ℝ) ^ 14 / 2 ^ 40 = 1 / 2 ^ 54 := by norm_num
  have t6' : A ^ 15 / 2 ^ 40 ≤ A / 2 ^ 54 := by
    have := div_le_div_of_nonneg_right hA15 (by norm_num : (0 : ℝ) ≤ 2 ^ 40)
    rw [mul_div_assoc, hT2] at this; linarith only [this]
  linarith only [r1, r2, r3, t1, t2, t3, t4, t5, t6, t6', hu, hsh, hη, hη2, hA0]

end Mathri.Sinh
