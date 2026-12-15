/-
The polynomial's value `q` of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` in any rounding
mode, against `Q = 2^w - 1` for the exact reduced argument `w`, when the computed `r` is within
`2^-52·w + 2^-70` of `w` (`hcpQ_err`):

    |q - Q| ≤ 8·2^-52·Q + 65·2^-65,   and   |q - Q| ≤ 8·2^-52·Q   from r = 2^-12 up.

Horner's scheme adds `2.25·2^-52` (`hcpPolyM_err`), the polynomial `2^-50` or `2^-59`
(`hcpPoly_real`), and the error of `r` about `1.01·2^-52`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Poly

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The coefficients of a program: their words decode to `c1 … c6`, within the bounds of Horner's
scheme (`hcpPolyM_err`). -/
structure HCoeffs (W : HCPWords) (c1 c2 c3 c4 c5 c6 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4 &&
    decodes W.wC5 c5 && decodes W.wC6 c6) = true
  bnd : 1 / 2 ≤ c1 ∧ c1 ≤ 1 ∧ 0 ≤ c2 ∧ c2 ≤ 1 / 4 ∧ 0 ≤ c3 ∧ c3 ≤ 1 / 4 ∧ 0 ≤ c4 ∧ c4 ≤ 1 / 4 ∧
    0 ≤ c5 ∧ c5 ≤ 1 / 4 ∧ 0 < c6 ∧ c6 ≤ 1 / 4

/-- `|2^a - 2^b| ≤ 2^b·(L·|a - b|)·(1 + 2^-30)` for `|a - b| ≤ 2^-40`. -/
private theorem two_rpow_dev {a b : ℝ} (h : |a - b| ≤ 1 / 2 ^ 40) :
    |(2 : ℝ) ^ a - 2 ^ b| ≤ 2 ^ b * (Real.log 2 * |a - b|) * (1 + 1 / 2 ^ 30) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
  set x := (a - b) * Real.log 2
  have hx : |x| = Real.log 2 * |a - b| := by
    simp only [x]; rw [abs_mul, abs_of_pos hL0, mul_comm]
  have hx1 : |x| ≤ 1 / 2 ^ 40 := by
    rw [hx]; nlinarith only [h, hL0, hL1, abs_nonneg (a - b)]
  have he : (2 : ℝ) ^ a = 2 ^ b * Real.exp x := by
    rw [Mathri.Real.two_rpow_eq, Mathri.Real.two_rpow_eq, ← Real.exp_add]; simp only [x]; ring_nf
  have hb : 0 < (2 : ℝ) ^ b := Mathri.Real.two_rpow_pos b
  rw [he, show 2 ^ b * Real.exp x - 2 ^ b = 2 ^ b * (Real.exp x - 1) by ring, abs_mul,
    abs_of_pos hb, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hb.le
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := x) (hx1.trans (by norm_num))
  have h2 : |Real.exp x - 1| ≤ |x| + x ^ 2 := by
    have := abs_sub_abs_le_abs_sub (Real.exp x - 1) x
    linarith only [this, h1]
  have h3 : x ^ 2 ≤ |x| * (1 / 2 ^ 30) := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (hx1.trans (by norm_num)) (abs_nonneg _)
  rw [← hx]
  linarith only [h2, h3]

/-- **`q` against `Q = 2^w - 1`.** -/
theorem hcpQ_err (m : Mode) {W : HCPWords} {c1 c2 c3 c4 c5 c6 : ℚ} (hC : HCoeffs W c1 c2 c3 c4 c5 c6)
    (hP : HPolyOK c1 c2 c3 c4 c5 c6) {r : Binary64} (hr : Fin64 r) (hr44 : 1 / 2 ^ 44 ≤ val r)
    (hr1 : val r ≤ 1 / 64 + 1 / 2 ^ 21) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 64 + 1 / 2 ^ 21)
    (hrw : |val r - w| ≤ 1 / 2 ^ 52 * w + 1 / 2 ^ 70) :
    Fin64 (hcpPolyM m W r) ∧ 0 ≤ (2 : ℝ) ^ w - 1 ∧ (2 : ℝ) ^ w - 1 ≤ 109 / 10000 ∧
      |val (hcpPolyM m W r) - ((2 : ℝ) ^ w - 1)| ≤ 8 / 2 ^ 52 * ((2 : ℝ) ^ w - 1) + 65 / 2 ^ 65 ∧
      (1 / 2 ^ 12 ≤ val r →
        |val (hcpPolyM m W r) - ((2 : ℝ) ^ w - 1)| ≤ 8 / 2 ^ 52 * ((2 : ℝ) ^ w - 1)) := by
  obtain ⟨hdec, hb1, hb1', hb2, hb2', hb3, hb3', hb4, hb4', hb5, hb5', hb6, hb6'⟩ := hC
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  have q1 : (1 / 2 : ℝ) ≤ c1 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb1; push_cast at h; exact h
  have q1' : (c1 : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb1'; push_cast at h; exact h
  have q2 : (0 : ℝ) ≤ c2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb2; push_cast at h; exact h
  have q2' : (c2 : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb2'; push_cast at h; exact h
  have q3 : (0 : ℝ) ≤ c3 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb3; push_cast at h; exact h
  have q3' : (c3 : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb3'; push_cast at h; exact h
  have q4 : (0 : ℝ) ≤ c4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb4; push_cast at h; exact h
  have q4' : (c4 : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb4'; push_cast at h; exact h
  have q5 : (0 : ℝ) ≤ c5 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb5; push_cast at h; exact h
  have q5' : (c5 : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb5'; push_cast at h; exact h
  have q6 : (0 : ℝ) < c6 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hb6; push_cast at h; exact h
  have q6' : (c6 : ℝ) ≤ 1 / 4 := by
    have h := (Rat.cast_le (K := ℝ)).2 hb6'; push_cast at h; exact h
  obtain ⟨fq, eq⟩ := hcpPolyM_err m W hr hr44 (by linarith only [hr1]) f1 f2 f3 f4 f5 f6
    (by rw [v1]; exact q1) (by rw [v1]; exact q1') (by rw [v2]; exact q2) (by rw [v2]; exact q2')
    (by rw [v3]; exact q3) (by rw [v3]; exact q3') (by rw [v4]; exact q4) (by rw [v4]; exact q4')
    (by rw [v5]; exact q5) (by rw [v5]; exact q5') (by rw [v6]; exact q6) (by rw [v6]; exact q6')
  rw [v1, v2, v3, v4, v5, v6] at eq
  refine ⟨fq, ?_⟩
  set R := val r
  set P := hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 R
  set Q := (2 : ℝ) ^ w - 1
  set QR := (2 : ℝ) ^ R - 1
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_mem
  have hLlo : (6931 / 10000 : ℝ) ≤ Real.log 2 := by
    have : (6931 / 10000 : ℝ) ≤ (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
    linarith only [this, hL1]
  have hLhi : Real.log 2 ≤ 6932 / 10000 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 6932 / 10000 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, hL2]
  -- `Q` against `w`
  have hQw : Real.log 2 * w ≤ Q := by
    have := Real.add_one_le_exp (w * Real.log 2)
    simp only [Q]; rw [Mathri.Real.two_rpow_eq]; linarith only [this]
  have h2w : (2 : ℝ) ^ w ≤ 10109 / 10000 := by
    have h1 : (2 : ℝ) ^ w ≤ 2 ^ ((1 : ℝ) / 64 + 1 / 2 ^ 21) := Mathri.Real.two_rpow_le hw1
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 64 + 1 / 2 ^ 21) ≤ 10109 / 10000 := by
      have := Mathri.Real.two_rpow_div_mem (j := 1) (N := 64) (lo := 1) (hi := 101089 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have e : ((1 : ℕ) : ℝ) / ((64 : ℕ) : ℝ) = 1 / 64 := by norm_num
      rw [e] at this
      rw [Mathri.Real.two_rpow_add]
      have h3 : (2 : ℝ) ^ ((1 : ℝ) / 2 ^ 21) ≤ 1 + 1 / 2 ^ 20 := by
        rw [Mathri.Real.two_rpow_eq]
        have := Real.exp_bound' (x := 1 / 2 ^ 21 * Real.log 2) (by positivity)
          (by nlinarith only [hLhi]) (n := 1) (by norm_num)
        simp at this
        nlinarith only [this, hLhi, hLlo]
      have h4 := this.2
      have : (0 : ℝ) ≤ 2 ^ ((1 : ℝ) / 64) := (Mathri.Real.two_rpow_pos _).le
      nlinarith only [h3, h4, this]
    exact h1.trans h2
  have hQ0 : 0 ≤ Q := by
    have : (1 : ℝ) ≤ 2 ^ w := by
      have := Mathri.Real.two_rpow_le hw0; rwa [Real.rpow_zero] at this
    simp only [Q]; linarith only [this]
  have hQ1 : Q ≤ 109 / 10000 := by simp only [Q]; linarith only [h2w]
  refine ⟨hQ0, hQ1, ?_⟩
  -- `2^R` against `2^w`
  have hd : |R - w| ≤ 1 / 2 ^ 40 := by
    refine hrw.trans ?_
    have : 1 / 2 ^ 52 * w ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 21) :=
      mul_le_mul_of_nonneg_left hw1 (by norm_num)
    linarith only [this]
  have hdev := two_rpow_dev hd
  have hRQ : |QR - Q| ≤ 1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70 := by
    have e : QR - Q = (2 : ℝ) ^ R - 2 ^ w := by simp only [QR, Q]; ring
    rw [e]
    refine hdev.trans ?_
    have h1 : Real.log 2 * |R - w| ≤ Real.log 2 * (1 / 2 ^ 52 * w + 1 / 2 ^ 70) :=
      mul_le_mul_of_nonneg_left hrw (by linarith only [hLlo])
    have h2 : (2 : ℝ) ^ w * (Real.log 2 * |R - w|) ≤
        10109 / 10000 * (Real.log 2 * (1 / 2 ^ 52 * w + 1 / 2 ^ 70)) :=
      mul_le_mul h2w h1 (by positivity) (by norm_num)
    have h3 : 0 ≤ (2 : ℝ) ^ w * (Real.log 2 * |R - w|) := by
      have := Mathri.Real.two_rpow_pos w; positivity
    have h4 : Real.log 2 * (1 / 2 ^ 70) ≤ 6932 / 10000 * (1 / 2 ^ 70) :=
      mul_le_mul_of_nonneg_right hLhi (by norm_num)
    nlinarith only [h2, h3, hQw, h4, hLlo]
  -- the polynomial
  have hR0 : 0 ≤ R := le_trans (by norm_num) hr44
  have hpoly := hcpPoly_real hP hR0 (by linarith only [hr1])
  have hP0 : 0 ≤ P := by
    have : 0 ≤ hcpPolyR (c1 : ℝ) c2 c3 c4 c5 c6 R := by
      unfold hcpPolyR
      have := mul_nonneg hR0 q6.le
      have := mul_nonneg hR0 (add_nonneg q5 this)
      have := mul_nonneg hR0 (add_nonneg q4 this)
      have := mul_nonneg hR0 (add_nonneg q3 this)
      have := mul_nonneg hR0 (add_nonneg q2 this)
      exact mul_nonneg hR0 (add_nonneg (by linarith only [q1]) this)
    exact this
  have hdq : |val (hcpPolyM m W r) - Q| ≤
      9 / 4 / 2 ^ 52 * P + |P - QR| + |QR - Q| := by
    have := abs_sub_le (val (hcpPolyM m W r)) P Q
    have := abs_sub_le P QR Q
    linarith only [eq, this, ‹|val (hcpPolyM m W r) - Q| ≤ _›]
  have hQR0 : 0 ≤ QR := by
    have : (1 : ℝ) ≤ 2 ^ R := by
      have := Mathri.Real.two_rpow_le hR0; rwa [Real.rpow_zero] at this
    simp only [QR]; linarith only [this]
  constructor
  · rcases hpoly.2 with hp | hp
    · have hP1 : P ≤ QR + 1 / 2 ^ 59 := by have := abs_le.1 hp; linarith only [this.2]
      have hQR1 : QR ≤ Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70) := by
        have := abs_le.1 hRQ; linarith only [this.2]
      have h1 : 9 / 4 / 2 ^ 52 * P ≤ 9 / 4 / 2 ^ 52 * (Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70)
          + 1 / 2 ^ 59) := mul_le_mul_of_nonneg_left (by linarith only [hP1, hQR1]) (by norm_num)
      linarith only [hdq, hp, hRQ, h1, hQ0]
    · have hp1 := hpoly.1 hp
      have hP1 : P ≤ QR + 1 / 2 ^ 50 * QR := by have := abs_le.1 hp1; linarith only [this.2]
      have hQR1 : QR ≤ Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70) := by
        have := abs_le.1 hRQ; linarith only [this.2]
      have h1 : 9 / 4 / 2 ^ 52 * P ≤ 9 / 4 / 2 ^ 52 * (QR + 1 / 2 ^ 50 * QR) :=
        mul_le_mul_of_nonneg_left hP1 (by norm_num)
      have h2 : 1 / 2 ^ 50 * QR ≤ 1 / 2 ^ 50 * (Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70)) :=
        mul_le_mul_of_nonneg_left hQR1 (by norm_num)
      have h3 : 9 / 4 / 2 ^ 52 * (QR + 1 / 2 ^ 50 * QR) ≤
          9 / 4 / 2 ^ 52 * (1 + 1 / 2 ^ 50) * (Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70)) := by
        have := mul_le_mul_of_nonneg_left hQR1 (by norm_num : (0 : ℝ) ≤ 9 / 4 / 2 ^ 52 * (1 + 1 / 2 ^ 50))
        linarith only [this]
      linarith only [hdq, hp1, hRQ, h1, h2, h3, hQ0]
  · intro hp
    have hp1 := hpoly.1 hp
    have hQR1 : QR ≤ Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70) := by
      have := abs_le.1 hRQ; linarith only [this.2]
    have hP1 : P ≤ QR + 1 / 2 ^ 50 * QR := by have := abs_le.1 hp1; linarith only [this.2]
    -- `Q` is at least `2^-13` here, which absorbs the absolute terms
    have hwlo : 1 / 2 ^ 13 ≤ w := by
      have := abs_le.1 hrw
      linarith only [this.1, this.2, hp, hw1]
    have hQlo : 1 / 2 ^ 14 ≤ Q := by nlinarith only [hQw, hwlo, hLlo]
    have h1 : 9 / 4 / 2 ^ 52 * (QR + 1 / 2 ^ 50 * QR) ≤
        9 / 4 / 2 ^ 52 * (1 + 1 / 2 ^ 50) * (Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70)) := by
      have := mul_le_mul_of_nonneg_left hQR1 (by norm_num : (0 : ℝ) ≤ 9 / 4 / 2 ^ 52 * (1 + 1 / 2 ^ 50))
      linarith only [this]
    have h2 : 9 / 4 / 2 ^ 52 * P ≤ 9 / 4 / 2 ^ 52 * (QR + 1 / 2 ^ 50 * QR) :=
      mul_le_mul_of_nonneg_left hP1 (by norm_num)
    have h3 : 1 / 2 ^ 50 * QR ≤ 1 / 2 ^ 50 * (Q + (1012 / 1000 / 2 ^ 52 * Q + 1 / 2 ^ 70)) :=
      mul_le_mul_of_nonneg_left hQR1 (by norm_num)
    linarith only [hdq, hp1, hRQ, h1, h2, h3, hQlo]

end Mathri.Sinh
