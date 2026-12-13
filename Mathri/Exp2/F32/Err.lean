/-
The error of the binary64 kernel of `exp2`, on real numbers.

With `|r| ≤ 1/127` and the coefficients of `q = r·(C1 + r·(C2 + r·(C3 + r·(C4 + r·C5))))` rounded
at every operation, `q` is within `2^-59` of the exact polynomial (`e2Poly_real`). With the table
entry and its power of two `A = T·2^e` exact, `y = A + A·q` (two more roundings) is within
`A·(1.0224·u + ε)` of `A·(1 + Q)` when `q` is within `ε` of `Q` (`e2Final_real`).

`2^r - 1` is the polynomial plus the Taylor remainder of `exp` at `r·log 2` and the difference of
the coefficients with the Taylor ones, bounded by an obligation (`e2Approx`).
-/
module

public import Mathri.Sin.F32.CR.Kernel
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin

/-- The polynomial the kernel evaluates. -/
noncomputable def e2PolyR (c1 c2 c3 c4 c5 r : ℝ) : ℝ :=
  r * (c1 + r * (c2 + r * (c3 + r * (c4 + r * c5))))

/-- The rounding error of the polynomial: each hypothesis is one operation. -/
theorem e2Poly_real {r c1 c2 c3 c4 c5 m5 a4 m4 a3 m3 a2 m2 a1 q : ℝ}
    (hr : |r| ≤ 1 / 127) (hc1 : |c1| ≤ 7 / 10) (hc2 : |c2| ≤ 1 / 4) (hc3 : |c3| ≤ 1 / 16)
    (hc4 : |c4| ≤ 1 / 64) (hc5 : |c5| ≤ 1 / 512)
    (em5 : |m5 - r * c5| ≤ u * |r * c5| + η) (ea4 : |a4 - (c4 + m5)| ≤ u * |c4 + m5| + η)
    (em4 : |m4 - r * a4| ≤ u * |r * a4| + η) (ea3 : |a3 - (c3 + m4)| ≤ u * |c3 + m4| + η)
    (em3 : |m3 - r * a3| ≤ u * |r * a3| + η) (ea2 : |a2 - (c2 + m3)| ≤ u * |c2 + m3| + η)
    (em2 : |m2 - r * a2| ≤ u * |r * a2| + η) (ea1 : |a1 - (c1 + m2)| ≤ u * |c1 + m2| + η)
    (eq : |q - r * a1| ≤ u * |r * a1| + η) :
    |q - e2PolyR c1 c2 c3 c4 c5 r| ≤ 1 / 2 ^ 59 := by
  replace em5 := weaken_η em5; replace ea4 := weaken_η ea4; replace em4 := weaken_η em4
  replace ea3 := weaken_η ea3; replace em3 := weaken_η em3; replace ea2 := weaken_η ea2
  replace em2 := weaken_η em2; replace ea1 := weaken_η ea1; replace eq := weaken_η eq
  have hr0 := abs_nonneg r
  -- the exact partial polynomials
  set P4 := c4 + r * c5 with hP4
  set P3 := c3 + r * P4 with hP3
  set P2 := c2 + r * P3 with hP2
  set P1 := c1 + r * P2 with hP1
  have hrc5 : |r * c5| ≤ 1 / 127 * (1 / 512) := pm hr hc5
  have hm5 : |m5 - r * c5| ≤ 1 / 2 ^ 68 := by linarith only [em5, hrc5]
  have hm5a : |m5| ≤ 1 / 2 ^ 15 := by have := abs_le_of_sub hm5; linarith only [this, hrc5]
  have h4a : |c4 + m5| ≤ 1 / 64 + 1 / 2 ^ 15 := (abs_add_le _ _).trans (by linarith only [hc4, hm5a])
  have ha4 : |a4 - P4| ≤ 1 / 2 ^ 58 := by
    have e : a4 - P4 = (a4 - (c4 + m5)) + (m5 - r * c5) := by rw [hP4]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ea4, hm5, h4a]
  have ha4a : |a4| ≤ 1 / 63 := by have := abs_le_of_sub ea4; linarith only [this, h4a]
  have hra4 : |r * a4| ≤ 1 / 127 * (1 / 63) := pm hr ha4a
  have hm4 : |m4 - r * P4| ≤ 1 / 2 ^ 64 := by
    have h1 : |r * a4 - r * P4| ≤ 1 / 127 * (1 / 2 ^ 58) := by rw [← mul_sub]; exact pm hr ha4
    have e : m4 - r * P4 = (m4 - r * a4) + (r * a4 - r * P4) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [em4, h1, hra4]
  have hm4a : |m4| ≤ 1 / 2 ^ 12 := by have := abs_le_of_sub em4; linarith only [this, hra4]
  have h3a : |c3 + m4| ≤ 1 / 16 + 1 / 2 ^ 12 := (abs_add_le _ _).trans (by linarith only [hc3, hm4a])
  have ha3 : |a3 - P3| ≤ 1 / 2 ^ 56 := by
    have e : a3 - P3 = (a3 - (c3 + m4)) + (m4 - r * P4) := by rw [hP3]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ea3, hm4, h3a]
  have ha3a : |a3| ≤ 1 / 15 := by have := abs_le_of_sub ea3; linarith only [this, h3a]
  have hra3 : |r * a3| ≤ 1 / 127 * (1 / 15) := pm hr ha3a
  have hm3 : |m3 - r * P3| ≤ 1 / 2 ^ 62 := by
    have h1 : |r * a3 - r * P3| ≤ 1 / 127 * (1 / 2 ^ 56) := by rw [← mul_sub]; exact pm hr ha3
    have e : m3 - r * P3 = (m3 - r * a3) + (r * a3 - r * P3) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [em3, h1, hra3]
  have hm3a : |m3| ≤ 1 / 2 ^ 10 := by have := abs_le_of_sub em3; linarith only [this, hra3]
  have h2a : |c2 + m3| ≤ 1 / 4 + 1 / 2 ^ 10 := (abs_add_le _ _).trans (by linarith only [hc2, hm3a])
  have ha2 : |a2 - P2| ≤ 1 / 2 ^ 54 := by
    have e : a2 - P2 = (a2 - (c2 + m3)) + (m3 - r * P3) := by rw [hP2]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ea2, hm3, h2a]
  have ha2a : |a2| ≤ 1 / 3 := by have := abs_le_of_sub ea2; linarith only [this, h2a]
  have hra2 : |r * a2| ≤ 1 / 127 * (1 / 3) := pm hr ha2a
  have hm2 : |m2 - r * P2| ≤ 1 / 2 ^ 60 := by
    have h1 : |r * a2 - r * P2| ≤ 1 / 127 * (1 / 2 ^ 54) := by rw [← mul_sub]; exact pm hr ha2
    have e : m2 - r * P2 = (m2 - r * a2) + (r * a2 - r * P2) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [em2, h1, hra2]
  have hm2a : |m2| ≤ 1 / 2 ^ 8 := by have := abs_le_of_sub em2; linarith only [this, hra2]
  have h1a : |c1 + m2| ≤ 7 / 10 + 1 / 2 ^ 8 := (abs_add_le _ _).trans (by linarith only [hc1, hm2a])
  have ha1 : |a1 - P1| ≤ 1 / 2 ^ 53 := by
    have e : a1 - P1 = (a1 - (c1 + m2)) + (m2 - r * P2) := by rw [hP1]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ea1, hm2, h1a]
  have ha1a : |a1| ≤ 71 / 100 := by have := abs_le_of_sub ea1; linarith only [this, h1a]
  have hra1 : |r * a1| ≤ 1 / 127 * (71 / 100) := pm hr ha1a
  have h1 : |r * a1 - r * P1| ≤ 1 / 127 * (1 / 2 ^ 53) := by rw [← mul_sub]; exact pm hr ha1
  have e : q - e2PolyR c1 c2 c3 c4 c5 r = (q - r * a1) + (r * a1 - r * P1) := by
    simp only [e2PolyR, hP1, hP2, hP3, hP4]; ring
  rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [eq, h1, hra1]

/-- The last two operations, `tq = A·q` and `y = A + tq`, with `q` within `ε` of `Q`. -/
theorem e2Final_real {A Q q tq y ε : ℝ} (hA : 0 < A) (hη : η ≤ A / 2 ^ 200)
    (hQ : |Q| ≤ 1 / 90) (hq : |q - Q| ≤ ε) (hε : ε ≤ 1 / 2 ^ 53)
    (etq : |tq - A * q| ≤ u * |A * q| + η) (ey : |y - (A + tq)| ≤ u * |A + tq| + η) :
    |y - A * (1 + Q)| ≤ A * (u * (1 + 1 / 40) + ε) := by
  rw [u_eq] at etq ey ⊢
  have hq1 : |q| ≤ 1 / 89 := by have := abs_le_of_sub hq; linarith only [this, hQ, hε]
  have hAq : |A * q| ≤ A * (1 / 89) := by
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq1 hA.le
  have htq : |tq - A * Q| ≤ 1 / 9007199254740992 * (A * (1 / 89)) + η + A * ε := by
    have h1 : |A * q - A * Q| ≤ A * ε := by
      rw [← mul_sub, abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hq hA.le
    have e : tq - A * Q = (tq - A * q) + (A * q - A * Q) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have : 1 / 9007199254740992 * |A * q| ≤ 1 / 9007199254740992 * (A * (1 / 89)) :=
      mul_le_mul_of_nonneg_left hAq (by norm_num)
    linarith only [etq, h1, this]
  have htqa : |tq| ≤ A * (1 / 88) := by
    have h1 : |A * Q| ≤ A * (1 / 90) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left hQ hA.le
    have := abs_le_of_sub htq
    have hη' : η ≤ A / 2 ^ 200 := hη
    have hAε : A * ε ≤ A * (1 / 2 ^ 53) := mul_le_mul_of_nonneg_left hε hA.le
    linarith only [this, h1, hη', hAε, hA]
  have hAt : |A + tq| ≤ A * (1 + 1 / 88) := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA]; linarith only [htqa]
  have e : y - A * (1 + Q) = (y - (A + tq)) + (tq - A * Q) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  have : 1 / 9007199254740992 * |A + tq| ≤ 1 / 9007199254740992 * (A * (1 + 1 / 88)) :=
    mul_le_mul_of_nonneg_left hAt (by norm_num)
  have hη2 : η ≤ A / 2 ^ 200 := hη
  have e2 : A * (1 / 9007199254740992 * (1 + 1 / 40) + ε) =
      1 / 9007199254740992 * (A * (1 + 1 / 88)) + 1 / 9007199254740992 * (A * (1 / 89)) + A * ε +
        A * (1 / 9007199254740992 * (1 + 1 / 40 - 1 - 1 / 88 - 1 / 89)) := by ring
  rw [e2]
  have h3 : 2 * η ≤ A * (1 / 9007199254740992 * (1 + 1 / 40 - 1 - 1 / 88 - 1 / 89)) := by
    have : A / 2 ^ 200 ≤ A * (1 / 9007199254740992 * (1 + 1 / 40 - 1 - 1 / 88 - 1 / 89)) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hA]
    linarith only [this, hη2]
  linarith only [ey, htq, this, h3]

/-- `|2^r - 1| ≤ 1/90` on the reduced range. -/
theorem two_rpow_sub_one_le {r : ℝ} (hr : |r| ≤ 1 / 127) : |(2 : ℝ) ^ r - 1| ≤ 1 / 90 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have hL : Real.log 2 ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ht : |r * Real.log 2| ≤ 7 / 1270 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * Real.log 2 ≤ 1 / 127 * (7 / 10) := mul_le_mul hr hL hL0.le (by norm_num)
      _ = 7 / 1270 := by norm_num
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (ht.trans (by norm_num))
  linarith

/-- **The approximation**: the kernel polynomial against `2^r - 1`, from the obligation `hob` on the
difference of the coefficients with the Taylor ones. -/
theorem e2Approx {c1 c2 c3 c4 c5 εP : ℝ}
    (hob : ∀ r ∈ Set.Icc (-1 / 127 : ℝ) (1 / 127), ∀ L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi,
      |r * (c1 - L) + r ^ 2 * (c2 - L ^ 2 / 2) + r ^ 3 * (c3 - L ^ 3 / 6) +
        r ^ 4 * (c4 - L ^ 4 / 24) + r ^ 5 * (c5 - L ^ 5 / 120)| ≤ εP)
    {r : ℝ} (hr : |r| ≤ 1 / 127) :
    |e2PolyR c1 c2 c3 c4 c5 r - ((2 : ℝ) ^ r - 1)| ≤ εP + 1 / 2 ^ 54 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hob' := hob r ⟨by linarith [(abs_le.1 hr).1], (abs_le.1 hr).2⟩ L ⟨h1, h2⟩
  set t := r * L with ht
  have hta : |t| ≤ 7 / 1270 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |r| * L ≤ 1 / 127 * (7 / 10) := mul_le_mul hr hLh hL0.le (by norm_num)
      _ = 7 / 1270 := by norm_num
  have hT := Mathri.Real.exp_taylor5 (t := t) (hta.trans (by norm_num))
  have hT6 : |t| ^ 6 * (7 / 4320) ≤ 1 / 2 ^ 54 := by
    have : |t| ^ 6 ≤ (7 / 1270) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hta 6
    calc |t| ^ 6 * (7 / 4320) ≤ (7 / 1270) ^ 6 * (7 / 4320) := by gcongr
      _ ≤ 1 / 2 ^ 54 := by norm_num
  rw [Mathri.Real.two_rpow_eq, mul_comm r L] at *
  have e : e2PolyR c1 c2 c3 c4 c5 r - (Real.exp t - 1) =
      (r * (c1 - L) + r ^ 2 * (c2 - L ^ 2 / 2) + r ^ 3 * (c3 - L ^ 3 / 6) +
        r ^ 4 * (c4 - L ^ 4 / 24) + r ^ 5 * (c5 - L ^ 5 / 120)) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    simp only [e2PolyR, ht]; ring
  rw [show L * r = t by rw [ht, mul_comm], e]
  refine (abs_sub _ _).trans ?_
  linarith

end Mathri.Exp2
