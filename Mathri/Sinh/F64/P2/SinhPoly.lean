/-
The path of the binary64 `sinh_p2` on `2^-27 ≤ a < 1/2` (`Mathri.Sinh.h2ShPolyF`) is within 2 ulp
of `sinh a` (`h2ShPoly_spec`).

`y = fma(a·w, P, a)` with `w = a·a` and `P = S3 + w·(S5 + … + w·S13)` by FMA Horner steps. Against
`s = a²`: each Horner step costs its rounding and `|w - s|` times the exact partial
(`h2ShP_horner`), `P` is within `0.18·2^-53` of `S3 + s·(…)`; that within `1.4·2^-56` of Taylor's
`1/6 + s/120 + … + s^5/13!`; Taylor's polynomial within `a^15/2^40` of `sinh a` (`h2_sinh_taylor13`).
With `a³ ≤ a/4`, everything but the last rounding is below `0.6·2^-53·a`, and that below
`1.05·2^-53·a`; `a ≤ sinh a`.
-/
module

public import Mathri.Sinh.F64.P2.Fn
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats Finset

set_option exponentiation.threshold 2000

/-- The obligations of `sinh`'s coefficients: their values, within `2^-56` of `1/3!, …, 1/13!`. -/
structure H2ShInst (W : H2Words) (s3 s5 s7 s9 s11 s13 : ℚ) : Prop where
  dec : (decodes W.wS3 s3 && decodes W.wS5 s5 && decodes W.wS7 s7 && decodes W.wS9 s9 &&
    decodes W.wS11 s11 && decodes W.wS13 s13) = true
  c3 : |s3 - 1 / 6| ≤ 1 / 2 ^ 56
  c5 : |s5 - 1 / 120| ≤ 1 / 2 ^ 56
  c7 : |s7 - 1 / 5040| ≤ 1 / 2 ^ 56
  c9 : |s9 - 1 / 362880| ≤ 1 / 2 ^ 56
  c11 : |s11 - 1 / 39916800| ≤ 1 / 2 ^ 56
  c13 : |s13 - 1 / 6227020800| ≤ 1 / 2 ^ 56

/-- Taylor's polynomial of `sinh` to degree 13, on `[0, 1]`. -/
theorem h2_sinh_taylor13 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - (a + a ^ 3 * (1 / 6 + a ^ 2 * (1 / 120 + a ^ 2 * (1 / 5040 + a ^ 2 *
      (1 / 362880 + a ^ 2 * (1 / 39916800 + a ^ 2 * (1 / 6227020800)))))))| ≤ a ^ 15 / 2 ^ 40 := by
  have e1 := Real.exp_bound (x := a) (by rw [abs_of_nonneg h0]; exact h1) (n := 15) (by norm_num)
  have e2 := Real.exp_bound (x := -a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 15)
    (by norm_num)
  have s1 : ∑ i ∈ range 15, a ^ i / (i.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 +
      a ^ 4 / 24 + a ^ 5 / 120 + a ^ 6 / 720 + a ^ 7 / 5040 + a ^ 8 / 40320 + a ^ 9 / 362880 +
      a ^ 10 / 3628800 + a ^ 11 / 39916800 + a ^ 12 / 479001600 + a ^ 13 / 6227020800 +
      a ^ 14 / 87178291200 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  have s2 : ∑ i ∈ range 15, (-a) ^ i / (i.factorial : ℝ) = 1 - a + a ^ 2 / 2 - a ^ 3 / 6 +
      a ^ 4 / 24 - a ^ 5 / 120 + a ^ 6 / 720 - a ^ 7 / 5040 + a ^ 8 / 40320 - a ^ 9 / 362880 +
      a ^ 10 / 3628800 - a ^ 11 / 39916800 + a ^ 12 / 479001600 - a ^ 13 / 6227020800 +
      a ^ 14 / 87178291200 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s1] at e1
  rw [s2, abs_neg] at e2
  rw [abs_of_nonneg h0] at e1 e2
  have hr : a ^ 15 * ((Nat.succ 15 : ℕ) / ((Nat.factorial 15 : ℕ) * (15 : ℕ)) : ℝ) ≤
      a ^ 15 / 2 ^ 40 := by
    have : (0 : ℝ) ≤ a ^ 15 := by positivity
    simp only [Nat.factorial, Nat.succ_eq_add_one]; push_cast
    nlinarith
  rw [Real.sinh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> linarith only [l1, l2, r2, r1]

/-- One Horner step `m ≈ w·p + c` against `c + s·H`, `w` within `δ` of `s`, `p` within `e` of
`H`. -/
theorem h2ShP_horner {w s c p H m e δ Hb cb Rw : ℝ} (hw : |w - s| ≤ δ) (hwR : |w| ≤ Rw)
    (hH : |H| ≤ Hb) (hp : |p - H| ≤ e) (hc : |c| ≤ cb)
    (hm : |m - (w * p + c)| ≤ 1 / 9007199254740992 * |w * p + c| + 1 / 2 ^ 200) :
    |m - (c + s * H)| ≤ Rw * e + 1 / 9007199254740992 * (cb + Rw * Hb +
      Rw * e) + 1 / 2 ^ 200 + δ * Hb := by
  have h1 : |w * p - w * H| ≤ Rw * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hwR hp (abs_nonneg _) ((abs_nonneg w).trans hwR)
  have h2 : |w * H| ≤ Rw * Hb := pm hwR hH
  have h3 : |(w - s) * H| ≤ δ * Hb := pm hw hH
  have h4 : |w * p + c| ≤ cb + Rw * Hb + Rw * e := by
    have e' : w * p + c = c + w * H + (w * p - w * H) := by ring
    rw [e']
    have := abs_add_le (c + w * H) (w * p - w * H)
    have := abs_add_le c (w * H)
    linarith only [this, ‹|c + w * H + (w * p - w * H)| ≤ _›, h1, h2, hc]
  have e' : m - (c + s * H) = (m - (w * p + c)) + (w * p - w * H) + (w - s) * H := by ring
  rw [e']
  have := abs_add_le ((m - (w * p + c)) + (w * p - w * H)) ((w - s) * H)
  have := abs_add_le (m - (w * p + c)) (w * p - w * H)
  have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
  linarith only [this, ‹|m - (w * p + c) + (w * p - w * H) + (w - s) * H| ≤ _›, hm, h1, h3, h5]

/-- A nested step of the coefficients' errors, `|d + s·X|` for `s ≤ 1/4`. -/
private theorem h2ShD {d X s : ℝ} (hd : |d| ≤ 1 / 2 ^ 56) (hX : |X| ≤ 4 / 3 / 2 ^ 56)
    (hs0 : 0 ≤ s) (hs : s ≤ 1 / 4) : |d + s * X| ≤ 4 / 3 / 2 ^ 56 := by
  have := pm (show |s| ≤ 1 / 4 by rw [abs_of_nonneg hs0]; exact hs) hX
  refine (abs_add_le _ _).trans ?_
  linarith only [this, hd]

/-- A coefficient's value: within `2^-56` of `c`, and bounded. -/
private theorem h2ShC {w : ℕ} {q c : ℚ} {B : ℝ} (hd : decodes w q = true)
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

/-- The Horner part, `P ≈ S3 + s·(S5 + …)`. -/
private theorem h2ShHorner {W : H2Words} {w : Binary64} {s : ℝ} (gw : Fin64 w)
    (hws : |val w - s| ≤ 1 / 2 ^ 55 + 1 / 2 ^ 200) (hwR : |val w| ≤ 2501 / 10000)
    (hsa : |s| ≤ 1 / 4)
    (f3 : Fin64 (d64 W.wS3)) (f5 : Fin64 (d64 W.wS5)) (f7 : Fin64 (d64 W.wS7))
    (f9 : Fin64 (d64 W.wS9)) (f11 : Fin64 (d64 W.wS11)) (f13 : Fin64 (d64 W.wS13))
    (b3 : |val (d64 W.wS3)| ≤ 16668 / 100000) (b5 : |val (d64 W.wS5)| ≤ 834 / 100000)
    (b7 : |val (d64 W.wS7)| ≤ 1985 / 10 ^ 7) (b9 : |val (d64 W.wS9)| ≤ 2756 / 10 ^ 9)
    (b11 : |val (d64 W.wS11)| ≤ 2506 / 10 ^ 11) (b13 : |val (d64 W.wS13)| ≤ 1606 / 10 ^ 13) :
    Fin64 (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)) (d64 W.wS9)) (d64 W.wS7)) (d64 W.wS5))
      (d64 W.wS3)) ∧
    |val (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)) (d64 W.wS9)) (d64 W.wS7)) (d64 W.wS5))
      (d64 W.wS3)) -
      (val (d64 W.wS3) + s * (val (d64 W.wS5) + s * (val (d64 W.wS7) + s * (val (d64 W.wS9) +
      s * (val (d64 W.wS11) + s * val (d64 W.wS13))))))| ≤ 1 / 2 ^ 55 ∧
    |val (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)) (d64 W.wS9)) (d64 W.wS7)) (d64 W.wS5))
      (d64 W.wS3))| ≤ 17 / 100 := by
  -- Horner
  have hw1 : |val w| ≤ 1 := hwR.trans (by norm_num)
  obtain ⟨g11, e11, a11⟩ := rn_fma gw f13 f11 hw1 b13 b11 (by norm_num)
  set p11 := ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)
  have E11 : |val p11 - (val (d64 W.wS11) + s * val (d64 W.wS13))| ≤ 1 / 2 ^ 77 :=
    (h2ShP_horner hws hwR b13 (show |val (d64 W.wS13) - val (d64 W.wS13)| ≤ 0 by simp) b11
      (weaken_η e11)).trans (by norm_num)
  have H11 : |val (d64 W.wS11) + s * val (d64 W.wS13)| ≤ 2547 / 10 ^ 11 :=
    (abs_add_le _ _).trans (by have := pm hsa b13; linarith only [this, b11])
  have a11' : |val p11| ≤ 1 := by have := abs_le_of_sub E11; linarith only [this, H11]
  obtain ⟨g9, e9, a9⟩ := rn_fma gw g11 f9 hw1 a11' b9 (by norm_num)
  set p9 := ExecFloat.Binary.fma w p11 (d64 W.wS9)
  set Q11 := val (d64 W.wS11) + s * val (d64 W.wS13)
  have E9 : |val p9 - (val (d64 W.wS9) + s * Q11)| ≤ 1 / 2 ^ 71 :=
    (h2ShP_horner hws hwR H11 E11 b9 (weaken_η e9)).trans (by norm_num)
  have H9 : |val (d64 W.wS9) + s * Q11| ≤ 28 / 10 ^ 7 :=
    (abs_add_le _ _).trans (by have := pm hsa H11; linarith only [this, b9])
  have a9' : |val p9| ≤ 1 := by have := abs_le_of_sub E9; linarith only [this, H9]
  obtain ⟨g7, e7, a7⟩ := rn_fma gw g9 f7 hw1 a9' b7 (by norm_num)
  set p7 := ExecFloat.Binary.fma w p9 (d64 W.wS7)
  set Q9 := val (d64 W.wS9) + s * Q11
  have E7 : |val p7 - (val (d64 W.wS7) + s * Q9)| ≤ 1 / 2 ^ 65 :=
    (h2ShP_horner hws hwR H9 E9 b7 (weaken_η e7)).trans (by norm_num)
  have H7 : |val (d64 W.wS7) + s * Q9| ≤ 2 / 10 ^ 4 :=
    (abs_add_le _ _).trans (by have := pm hsa H9; linarith only [this, b7])
  have a7' : |val p7| ≤ 1 := by have := abs_le_of_sub E7; linarith only [this, H7]
  obtain ⟨g5, e5, a5⟩ := rn_fma gw g7 f5 hw1 a7' b5 (by norm_num)
  set p5 := ExecFloat.Binary.fma w p7 (d64 W.wS5)
  set Q7 := val (d64 W.wS7) + s * Q9
  have E5 : |val p5 - (val (d64 W.wS5) + s * Q7)| ≤ 1 / 2 ^ 59 :=
    (h2ShP_horner hws hwR H7 E7 b5 (weaken_η e5)).trans (by norm_num)
  have H5 : |val (d64 W.wS5) + s * Q7| ≤ 84 / 10 ^ 4 :=
    (abs_add_le _ _).trans (by have := pm hsa H7; linarith only [this, b5])
  have a5' : |val p5| ≤ 1 := by have := abs_le_of_sub E5; linarith only [this, H5]
  obtain ⟨g3, e3, -⟩ := rn_fma gw g5 f3 hw1 a5' b3 (by norm_num)
  set P := ExecFloat.Binary.fma w p5 (d64 W.wS3)
  set Q5 := val (d64 W.wS5) + s * Q7
  have E3 : |val P - (val (d64 W.wS3) + s * Q5)| ≤ 1 / 2 ^ 55 :=
    (h2ShP_horner hws hwR H5 E5 b3 (weaken_η e3)).trans (by norm_num)
  have H3 : |val (d64 W.wS3) + s * Q5| ≤ 169 / 1000 :=
    (abs_add_le _ _).trans (by have := pm hsa H5; linarith only [this, b3])
  set Q3 := val (d64 W.wS3) + s * Q5
  have aP : |val P| ≤ 17 / 100 := by have := abs_le_of_sub E3; linarith only [this, H3]
  exact ⟨g3, E3, aP⟩

set_option maxHeartbeats 2000000 in
/-- **The path** on finite `2^-27 ≤ a < 1/2`: within 2 ulp of `sinh a`. -/
theorem h2ShPoly_spec {W : H2Words} {s3 s5 s7 s9 s11 s13 : ℚ}
    (hS : H2ShInst W s3 s5 s7 s9 s11 s13) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 2) :
    Fin64 (h2ShPolyF W a) ∧
      |val (h2ShPolyF W a) - Real.sinh (val a)| ≤ 2 * ulp (Real.sinh (val a)) := by
  have hdec := hS.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨d3, d5⟩, d7⟩, d9⟩, d11⟩, d13⟩ := hdec
  obtain ⟨f3, c3, b3⟩ := h2ShC (B := 16668 / 100000) d3 hS.c3 (by norm_num)
  obtain ⟨f5, c5, b5⟩ := h2ShC (B := 834 / 100000) d5 hS.c5 (by norm_num)
  obtain ⟨f7, c7, b7⟩ := h2ShC (B := 1985 / 10 ^ 7) d7 hS.c7 (by norm_num)
  obtain ⟨f9, c9, b9⟩ := h2ShC (B := 2756 / 10 ^ 9) d9 hS.c9 (by norm_num)
  obtain ⟨f11, c11, b11⟩ := h2ShC (B := 2506 / 10 ^ 11) d11 hS.c11
    (by norm_num)
  obtain ⟨f13, c13, b13⟩ := h2ShC (B := 1606 / 10 ^ 13) d13 hS.c13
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
  obtain ⟨g3, E3, aP⟩ := h2ShHorner gw hws hwR hsa f3 f5 f7 f9 f11 f13 b3 b5 b7 b9 b11 b13
  set P := ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w
      (ExecFloat.Binary.fma w (d64 W.wS13) (d64 W.wS11)) (d64 W.wS9)) (d64 W.wS7)) (d64 W.wS5))
      (d64 W.wS3)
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
  obtain ⟨gy, ey, -⟩ := rn_fma gaw g3 fa aaw1 aP hAa (by norm_num)
  have hy : h2ShPolyF W a = ExecFloat.Binary.fma aw P a := rfl
  rw [hy]
  refine ⟨gy, ?_⟩
  -- the terms
  have hη : (1 : ℝ) / 2 ^ 200 ≤ A / 2 ^ 170 := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 170 := by norm_num
    linarith only [this, h0]
  have t1 : |val (ExecFloat.Binary.fma aw P a) - (val aw * val P + A)| ≤
      10426 / 10000 * A / 2 ^ 53 + 1 / 2 ^ 200 := by
    have ey' := weaken_η ey
    have h := (abs_add_le (val aw * val P) A).trans (add_le_add (pm aaw aP) hAA)
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ey', this, hA0]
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
    exact h2ShD c3 (h2ShD c5 (h2ShD c7 (h2ShD c9 (h2ShD c11 k13 hs0 hs1) hs0 hs1) hs0 hs1)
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
  have e : val (ExecFloat.Binary.fma aw P a) - Real.sinh A =
      (val (ExecFloat.Binary.fma aw P a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3) +
      A * s * (Q3 - T) - (Real.sinh A - (A + A * s * T)) := by ring
  rw [e]
  have r1 := abs_sub ((val (ExecFloat.Binary.fma aw P a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3) +
      A * s * (Q3 - T)) (Real.sinh A - (A + A * s * T))
  have r2 := abs_add_le ((val (ExecFloat.Binary.fma aw P a) - (val aw * val P + A)) +
      (val aw - A * val w) * val P + A * (val w - s) * val P + A * s * (val P - Q3))
      (A * s * (Q3 - T))
  have r3 := abs_add4 (val (ExecFloat.Binary.fma aw P a) - (val aw * val P + A))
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
  linarith only [r1, r2, r3, t1, t2, t3, t4, t5, t6, t6', hu, hsh, hη, hA0]

end Mathri.Sinh
