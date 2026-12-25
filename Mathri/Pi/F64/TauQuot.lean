/-
The quotient of the binary64 `tanpi` kernel (`Mathri.Pi.F64.TauKernel`), on real numbers. With the
row `S = sin a`, `C = cos a` and `T = tan r`, `|r| ≤ π/256`,

    tan(a + r) = s/c,    s = S + C·T,  c = C - S·T,

and every error is measured against `m = |s|·|c|`, as in `Mathri.Tan.F64.CR.QuickQuot`: the two sides'
errors, weighted by each other (`tt_cell`), the remainder's roundings (`tt_rem`), and the product of the
errors of the two rough sides, `(2.1·10^-13)²` (`tt_main`).
-/
module

public import Mathri.F64.Err
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathri.Tan.F64.CR.QuickReal

@[expose] public section

namespace Mathri.Pi

open Mathri.F64

/-- **The facts of a cell**, for `R = |r|`. -/
theorem tt_cell (k : ℤ) {r S C T s c : ℝ} (hr : |r| ≤ Real.pi / 256) (hS : S = Real.sin (k * Real.pi / 128))
    (hC : C = Real.cos (k * Real.pi / 128)) (hT : T = Real.tan r) (hs : s = S + C * T) (hc : c = C - S * T)
    (h0 : 1 / 2 ^ 61 ≤ |Real.sin (k * Real.pi / 128 + r)|) (h1 : 1 / 2 ^ 61 ≤ |Real.cos (k * Real.pi / 128 + r)|) :
    1 / 2 ^ 62 ≤ |s| * |c| ∧ |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|) ∧
      |r| * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|) ∧ |s| + |c| ≤ 152 / 100 ∧ 1 / 2 ^ 61 ≤ |s| ∧ 1 / 2 ^ 61 ≤ |c| ∧
      s / c = Real.tan (k * Real.pi / 128 + r) := by
  have hpi := Real.pi_lt_d4
  have hr1 : |r| ≤ 12273 / 1000000 := by linarith only [hr, hpi]
  have hR0 := abs_nonneg r
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = Real.cos r := ⟨_, rfl⟩
  have hκ1 : κ ≤ 1 := hκ ▸ Real.cos_le_one r
  have hκ0 : 9999 / 10000 ≤ κ := by
    have h := Real.one_sub_sq_div_two_le_cos (x := r)
    have h2 : r ^ 2 ≤ 1 / 6000 := by
      rw [← sq_abs, sq]
      exact (mul_le_mul hr1 hr1 hR0 (by norm_num)).trans (by norm_num)
    rw [hκ]; linarith only [h, h2]
  have hκp : 0 < κ := by linarith only [hκ0]
  have es : Real.sin (k * Real.pi / 128 + r) = κ * s := by
    rw [Real.sin_add, hs, hT, Real.tan_eq_sin_div_cos, ← hS, ← hC, hκ]
    have : Real.cos r ≠ 0 := by rw [← hκ]; exact hκp.ne'
    field_simp
  have ec : Real.cos (k * Real.pi / 128 + r) = κ * c := by
    rw [Real.cos_add, hc, hT, Real.tan_eq_sin_div_cos, ← hS, ← hC, hκ]
    have : Real.cos r ≠ 0 := by rw [← hκ]; exact hκp.ne'
    field_simp
  obtain ⟨g1, g2, g3, g4, g5⟩ := Mathri.Tan.tq_cell k (X := k * Real.pi / 128 + r) (r := r)
    (hr.trans (by linarith only [Real.pi_pos])) rfl rfl rfl rfl hS hC
  rw [es, ec, abs_mul, abs_mul, abs_of_pos hκp] at g1 g2 g3 g4 g5
  rw [es, abs_mul, abs_of_pos hκp] at h0
  rw [ec, abs_mul, abs_of_pos hκp] at h1
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  have hm0 : 0 ≤ |s| * |c| := mul_nonneg hs0 hc0
  have hκκ : κ * |s| * (κ * |c|) ≤ |s| * |c| := by
    have := mul_le_mul hκ1 hκ1 hκp.le (by norm_num)
    have := mul_le_mul_of_nonneg_right this hm0
    linarith only [this]
  have ks : κ * |s| ≤ |s| := mul_le_of_le_one_left hs0 hκ1
  have kc : κ * |c| ≤ |c| := mul_le_of_le_one_left hc0 hκ1
  have hsum : |s| + |c| ≤ 10002 / 10000 * (κ * |s| + κ * |c|) := by
    have := mul_le_mul_of_nonneg_right hκ0 (add_nonneg hs0 hc0)
    linarith only [this, hs0, hc0]
  refine ⟨?_, ?_, ?_, ?_, h0.trans ks, h1.trans kc, ?_⟩
  · refine le_trans ?_ hκκ
    rcases le_total (κ * |s|) (1 / 2) with h | h
    · have := mul_le_mul h0 (show 1 / 2 ≤ κ * |c| by linarith only [h, g5]) (by norm_num) (h0.trans' (by norm_num))
      exact le_trans (by norm_num) this
    · have := mul_le_mul h h1 (by norm_num) (h.trans' (by norm_num))
      exact le_trans (by norm_num) this
  · have h := mul_le_mul_of_nonneg_right hκ0 (add_nonneg (mul_nonneg (abs_nonneg S) hc0) (mul_nonneg (abs_nonneg C) hs0))
    linarith only [h, g2, hκκ, hm0]
  · have a1 := mul_le_mul_of_nonneg_left hsum hR0
    have a2 := mul_le_mul_of_nonneg_left g3 hR0
    have a3 := mul_le_mul_of_nonneg_right hr1 (mul_nonneg (mul_nonneg hκp.le hs0) (mul_nonneg hκp.le hc0))
    linarith only [a1, a2, a3, g1, hκκ, hm0]
  · linarith only [hsum, g3, g4]
  · rw [Real.tan_eq_sin_div_cos, es, ec, mul_div_mul_left _ _ hκp.ne']

/-- **The rough quotient** `q0 = RN(sA·inv)`, `inv = RN(1/cA)`. -/
theorem tt_q0 {S C R s c sA cA q0 inv : ℝ} (hm : 1 / 2 ^ 62 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|)) (hR : R * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|))
    (h15 : |s| + |c| ≤ 152 / 100) (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|)
    (ha : |sA - s| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |S| + 1 / 2 ^ 133)
    (hb : |cA - c| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |C| + 1 / 2 ^ 133)
    (hi : cA ≠ 0 → |inv - 1 / cA| ≤ 1 / 9007199254740992 * |1 / cA| + 1 / 2 ^ 200)
    (hq : cA ≠ 0 → |q0 - sA * inv| ≤ 1 / 9007199254740992 * |sA * inv| + 1 / 2 ^ 200) :
    1 / 2 * |c| ≤ |cA| ∧ |s - q0 * c| ≤ 210 / 10 ^ 15 * |s| ∧ |inv * c - 1| ≤ 210 / 10 ^ 15 ∧
      |sA| ≤ 2 := by
  have hsp : 0 < |s| := lt_of_lt_of_le (by norm_num) hs0
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  have w : |sA - s| * |c| + |cA - c| * |s| ≤ 206 / 10 ^ 15 * (|s| * |c|) := by
    have k1 := mul_le_mul_of_nonneg_right ha hcp.le
    have k2 := mul_le_mul_of_nonneg_right hb hsp.le
    linarith only [k1, k2, hW, hR, h15, hm]
  have wc : |cA - c| ≤ 206 / 10 ^ 15 * |c| := by
    have k := mul_nonneg (abs_nonneg (sA - s)) hcp.le
    exact le_of_mul_le_mul_right (by linarith only [w, k]) hsp
  have ws : |sA - s| ≤ 206 / 10 ^ 15 * |s| := by
    have k := mul_nonneg (abs_nonneg (cA - c)) hsp.le
    exact le_of_mul_le_mul_right (by linarith only [w, k]) hcp
  have lcA : (1 - 1 / 10 ^ 12) * |c| ≤ |cA| := by
    have := abs_sub_abs_le_abs_sub c cA; rw [abs_sub_comm] at this
    linarith only [this, wc, hcp]
  have hcAp : 0 < |cA| := by linarith only [lcA, hcp]
  have hcA0 : cA ≠ 0 := abs_pos.1 hcAp
  replace hi := hi hcA0
  replace hq := hq hcA0
  obtain ⟨I, hI⟩ : ∃ I, I = 1 / cA := ⟨_, rfl⟩
  have hIc : I * cA = 1 := by rw [hI]; field_simp
  rw [← hI] at hi
  have cancel : ∀ {x M : ℝ}, 0 ≤ M → |x| * |cA| ≤ M * |c| → |x| ≤ (1 + 1 / 10 ^ 11) * M := by
    intro x M hM hx
    have h3 : |x| * ((1 - 1 / 10 ^ 12) * |c|) ≤ M * |c| :=
      (mul_le_mul_of_nonneg_left lcA (abs_nonneg x)).trans hx
    have h4 : |x| * (1 - 1 / 10 ^ 12) ≤ M := le_of_mul_le_mul_right (by linarith only [h3]) hcp
    linarith only [h4, hM, abs_nonneg x]
  -- the exact quotient of the rough sides
  have g1 : |s - sA * I * c| ≤ (1 + 1 / 10 ^ 11) * (206 / 10 ^ 15 * |s|) := by
    refine cancel (by positivity) ?_
    rw [← abs_mul, show (s - sA * I * c) * cA = s * (cA - c) - c * (sA - s) by
      rw [sub_mul, show sA * I * c * cA = sA * c * (I * cA) by ring, hIc]; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]; linarith only [w]
  have g2 : |I * c - 1| ≤ (1 + 1 / 10 ^ 11) * (206 / 10 ^ 15) := by
    refine cancel (by norm_num) ?_
    rw [← abs_mul, show (I * c - 1) * cA = -(cA - c) by
      rw [sub_mul, show I * c * cA = c * (I * cA) by ring, hIc]; ring, abs_neg]
    exact wc
  have gI : |I * c| ≤ 101 / 100 := by
    have := abs_le_of_sub g2; rw [abs_one] at this; linarith only [this]
  have c1 : |c| ≤ 152 / 100 := by linarith only [h15, hsp]
  have s1 : |s| ≤ 152 / 100 := by linarith only [h15, hcp]
  have dI : |(inv - I) * c| ≤ 102 / 100 / 9007199254740992 + 1 / 2 ^ 199 := by
    have k := mul_le_mul_of_nonneg_right hi hcp.le
    rw [← abs_mul, add_mul, mul_assoc, ← abs_mul] at k
    linarith only [k, gI, c1]
  have g3 : |inv * c - 1| ≤ 208 / 10 ^ 15 := by
    rw [show inv * c - 1 = (I * c - 1) + (inv - I) * c by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [g2, dI]
  have bsA : |sA| ≤ 101 / 100 * |s| := by have := abs_le_of_sub ws; linarith only [this, hsp]
  have gic : |inv * c| ≤ 102 / 100 := by
    have := abs_le_of_sub g3; rw [abs_one] at this; linarith only [this]
  refine ⟨by linarith only [lcA, hcp], ?_, g3.trans (by norm_num), by linarith only [bsA, s1]⟩
  have k := mul_le_mul_of_nonneg_right hq hcp.le
  rw [← abs_mul, add_mul, mul_assoc, ← abs_mul] at k
  have k2 := pm bsA gic
  have k3 := pm bsA dI
  rw [show sA * inv * c = sA * (inv * c) by ring] at k
  rw [show s - q0 * c = (s - sA * I * c) - sA * ((inv - I) * c) - (q0 - sA * inv) * c by ring]
  have a1 := abs_sub (s - sA * I * c) (sA * ((inv - I) * c))
  refine (abs_sub _ _).trans ?_
  linarith only [g1, k, k2, k3, a1, hs0, c1]

/-- **The remainder.** The sides `(sh, sl)`, `(ch, cl)` with their errors, and the roundings of
`rr = (sh - q0·ch) + (sl - q0·cl)`. -/
theorem tt_rem {S C R Y s c sh sl ch cl q0 e1 e2 rr : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (hR0 : 0 ≤ R) (hS1 : |S| ≤ 1) (hC1 : |C| ≤ 1) (hm : 1 / 2 ^ 62 ≤ |s| * |c|)
    (hW : |S| * |c| + |C| * |s| ≤ 304 / 100 * (|s| * |c|)) (hR : R * (|s| + |c|) ≤ 103 / 100 * (|s| * |c|))
    (h15 : |s| + |c| ≤ 152 / 100)
    (hs : |sh + sl - s| ≤ 1 / 9007199254740992 * (36 / 10 * (|C| * R * Y)) + 1 / 2 ^ 97 * (|S| + R) + 1 / 2 ^ 132)
    (hc : |ch + cl - c| ≤ 1 / 9007199254740992 * (36 / 10 * (|S| * R * Y)) + 1 / 2 ^ 97 * (|C| + R) + 1 / 2 ^ 132)
    (hsl : |sl| ≤ 3347 / 10000 * (|C| * R * Y) + 1 / 2 ^ 50 * (|S| + R) + 1 / 2 ^ 132)
    (hcl : |cl| ≤ 3347 / 10000 * (|S| * R * Y) + 1 / 2 ^ 50 * (|C| + R) + 1 / 2 ^ 132)
    (hq : |s - q0 * c| ≤ 210 / 10 ^ 15 * |s|)
    (ee1 : |e1 - (sh - q0 * ch)| ≤ 1 / 9007199254740992 * |sh - q0 * ch| + 1 / 2 ^ 200)
    (ee2 : |e2 - (sl - q0 * cl)| ≤ 1 / 9007199254740992 * |sl - q0 * cl| + 1 / 2 ^ 200)
    (er : |rr - (e1 + e2)| ≤ 1 / 9007199254740992 * |e1 + e2| + 1 / 2 ^ 200) :
    |sh + sl - s| * |c| + |ch + cl - c| * |s| ≤ 38 / 2 ^ 69 * (|s| * |c|) ∧
      |rr - (sh + sl - q0 * (ch + cl))| * |c| ≤ 8 / 2 ^ 69 * (|s| * |c|) := by
  have hs0 := abs_nonneg s
  have hc0 := abs_nonneg c
  have hsc := add_nonneg hs0 hc0
  obtain ⟨m, hmd⟩ : ∃ m, m = |s| * |c| := ⟨_, rfl⟩
  have hm00 : 0 ≤ m := by rw [hmd]; positivity
  -- both sides' leading term, weighted
  have hRY0 : 0 ≤ R * Y := mul_nonneg hR0 hY0
  have hRY : R * Y * (|s| + |c|) ≤ 1553 / 10000000 * m := by
    have := mul_le_mul hR hY1 hY0 (by positivity)
    rw [hmd]; linarith only [this, mul_nonneg hs0 hc0]
  have hL : |C| * R * Y * |c| + |S| * R * Y * |s| ≤ 1553 / 10000000 * m := by
    refine le_trans ?_ hRY
    have a1 := mul_le_mul_of_nonneg_right hC1 (mul_nonneg hRY0 hc0)
    have a2 := mul_le_mul_of_nonneg_right hS1 (mul_nonneg hRY0 hs0)
    linarith only [a1, a2]
  have hq0 : |q0| * |c| ≤ (1 + 1 / 10 ^ 12) * |s| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (q0 * c) s; rw [abs_sub_comm] at this
    linarith only [this, hq, hs0]
  rw [← hmd] at hm hW hR ⊢
  have hM1 : |sh + sl - s| * |c| + |ch + cl - c| * |s| ≤ 38 / 2 ^ 69 * m := by
    have k1 := mul_le_mul_of_nonneg_right hs hc0
    have k2 := mul_le_mul_of_nonneg_right hc hs0
    linarith only [k1, k2, hL, hW, hR, h15, hm]
  have hlow : |sl| * |c| + |cl| * |s| ≤ 5201 / 100000000 * m := by
    have k1 := mul_le_mul_of_nonneg_right hsl hc0
    have k2 := mul_le_mul_of_nonneg_right hcl hs0
    linarith only [k1, k2, hL, hW, hR, h15, hm]
  have hsl0 : 0 ≤ |sl| * |c| := by positivity
  have hcl0 : 0 ≤ |cl| * |s| := by positivity
  have hP2 : |sl - q0 * cl| * |c| ≤ 5202 / 100000000 * m := by
    have k1 := mul_le_mul_of_nonneg_right (abs_sub sl (q0 * cl)) hc0
    rw [abs_mul q0 cl] at k1
    have k2 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg cl)
    linarith only [k1, k2, hlow, hsl0, hcl0, hm00]
  have hG : |sh + sl - q0 * (ch + cl)| * |c| ≤ 211 / 10 ^ 15 * m := by
    have k0 : |sh + sl - q0 * (ch + cl)| ≤ |s - q0 * c| + |sh + sl - s| + |q0| * |ch + cl - c| := by
      rw [show sh + sl - q0 * (ch + cl) = (s - q0 * c) + (sh + sl - s) - q0 * (ch + cl - c) by ring]
      refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
      rw [abs_mul]
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    have k2 := mul_le_mul_of_nonneg_right hq hc0
    have k3 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg (ch + cl - c))
    have k4 : 0 ≤ |sh + sl - s| * |c| := by positivity
    have k5 : 0 ≤ |ch + cl - c| * |s| := by positivity
    rw [mul_assoc, ← hmd] at k2
    linarith only [k1, k2, k3, k4, k5, hM1, hm00]
  have hP1 : |sh - q0 * ch| * |c| ≤ 5203 / 100000000 * m := by
    have k0 : |sh - q0 * ch| ≤ |sh + sl - q0 * (ch + cl)| + |sl - q0 * cl| := by
      rw [show sh - q0 * ch = (sh + sl - q0 * (ch + cl)) - (sl - q0 * cl) by ring]
      exact abs_sub _ _
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    linarith only [k1, hG, hP2, hm00]
  have c1 := mul_le_mul_of_nonneg_right ee1 hc0
  have c2 := mul_le_mul_of_nonneg_right ee2 hc0
  have c3 := mul_le_mul_of_nonneg_right er hc0
  have hc1 : |c| ≤ 152 / 100 := by linarith only [h15, hs0]
  have hE : |e1 + e2| * |c| ≤ 212 / 10 ^ 15 * m := by
    have k0 : |e1 + e2| ≤ |sh + sl - q0 * (ch + cl)| + |e1 - (sh - q0 * ch)| +
        |e2 - (sl - q0 * cl)| := by
      rw [show e1 + e2 = (sh + sl - q0 * (ch + cl)) + (e1 - (sh - q0 * ch)) +
        (e2 - (sl - q0 * cl)) by ring]
      exact abs_add_three _ _ _
    have k1 := mul_le_mul_of_nonneg_right k0 hc0
    linarith only [k1, hG, c1, c2, hP1, hP2, hm, hc1]
  refine ⟨hM1, ?_⟩
  have k0 : |rr - (sh + sl - q0 * (ch + cl))| ≤ |rr - (e1 + e2)| + |e1 - (sh - q0 * ch)| +
      |e2 - (sl - q0 * cl)| := by
    rw [show rr - (sh + sl - q0 * (ch + cl)) = (rr - (e1 + e2)) + (e1 - (sh - q0 * ch)) +
      (e2 - (sl - q0 * cl)) by ring]
    exact abs_add_three _ _ _
  have k1 := mul_le_mul_of_nonneg_right k0 hc0
  linarith only [k1, c1, c2, c3, hE, hP1, hP2, hm, hc1]

/-- **The corrected quotient**: within `47·2^-69`. -/
theorem tt_main {s c sH cH q0 inv rr : ℝ} (hc0 : 0 < |c|)
    (hq : |s - q0 * c| ≤ 210 / 10 ^ 15 * |s|) (hi : |inv * c - 1| ≤ 210 / 10 ^ 15)
    (h1 : |sH - s| * |c| + |cH - c| * |s| ≤ 38 / 2 ^ 69 * (|s| * |c|))
    (h2 : |rr - (sH - q0 * cH)| * |c| ≤ 8 / 2 ^ 69 * (|s| * |c|)) :
    |q0 + rr * inv - s / c| ≤ 47 / 2 ^ 69 * |s / c| ∧ |rr * inv| ≤ 1 / 2 ^ 42 * |s / c| := by
  have hs0 := abs_nonneg s
  have hcne : c ≠ 0 := abs_pos.1 hc0
  have hm0 : 0 ≤ |s| * |c| := mul_nonneg hs0 hc0.le
  obtain ⟨w, hw⟩ : ∃ w, w = (sH - s) - q0 * (cH - c) + (rr - (sH - q0 * cH)) := ⟨_, rfl⟩
  have hq0 : |q0| * |c| ≤ (1 + 1 / 10 ^ 12) * |s| := by
    rw [← abs_mul]
    have := abs_sub_abs_le_abs_sub (q0 * c) s; rw [abs_sub_comm] at this
    linarith only [this, hq, hs0]
  have hwb : |w| * |c| ≤ 461 / 10 / 2 ^ 69 * (|s| * |c|) := by
    have k1 : |w| ≤ |sH - s| + |q0| * |cH - c| + |rr - (sH - q0 * cH)| := by
      rw [hw]
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) le_rfl)
      rw [abs_mul]
    have k2 := mul_le_mul_of_nonneg_right k1 hc0.le
    have k3 := mul_le_mul_of_nonneg_right hq0 (abs_nonneg (cH - c))
    have k4 : 0 ≤ |sH - s| * |c| := mul_nonneg (abs_nonneg _) hc0.le
    linarith only [k2, k3, k4, h1, h2, hm0]
  have er : rr = (s - q0 * c) + w := by rw [hw]; ring
  have hinv : |inv * c| ≤ 1 + 1 / 10 ^ 12 := by
    have := abs_le_of_sub hi; rw [abs_one] at this; linarith only [this]
  have hdiv : ∀ {x M : ℝ}, |x * c| * |c| ≤ M * (|s| * |c|) → |x| ≤ M * |s / c| := by
    intro x M h
    have h3 : |x * c| ≤ M * |s| := le_of_mul_le_mul_right (by linarith only [h]) hc0
    rw [abs_div, ← mul_div_assoc, le_div_iff₀ hc0, ← abs_mul]; exact h3
  have a1 : |inv * c - 1| * |s - q0 * c| ≤ 210 / 10 ^ 15 * (210 / 10 ^ 15 * |s|) :=
    mul_le_mul hi hq (abs_nonneg _) (by norm_num)
  have a1' := mul_le_mul_of_nonneg_right a1 hc0.le
  have a2 : |inv * c| * (|w| * |c|) ≤ (1 + 1 / 10 ^ 12) * (461 / 10 / 2 ^ 69 * (|s| * |c|)) :=
    mul_le_mul hinv hwb (mul_nonneg (abs_nonneg _) hc0.le) (by norm_num)
  constructor
  · refine hdiv ?_
    have e : (q0 + rr * inv - s / c) * c = (inv * c - 1) * (s - q0 * c) + inv * c * w := by
      rw [er]; field_simp; ring
    rw [e]
    have k := mul_le_mul_of_nonneg_right (abs_add_le ((inv * c - 1) * (s - q0 * c)) (inv * c * w)) hc0.le
    rw [abs_mul (inv * c - 1), abs_mul (inv * c) w] at k
    linarith only [k, a1', a2, hm0]
  · refine hdiv ?_
    have e : rr * inv * c = inv * c * (s - q0 * c) + inv * c * w := by rw [er]; ring
    rw [e]
    have k := mul_le_mul_of_nonneg_right (abs_add_le (inv * c * (s - q0 * c)) (inv * c * w)) hc0.le
    rw [abs_mul (inv * c), abs_mul (inv * c) w] at k
    have a3 : |inv * c| * |s - q0 * c| ≤ (1 + 1 / 10 ^ 12) * (210 / 10 ^ 15 * |s|) :=
      mul_le_mul hinv hq (abs_nonneg _) (by norm_num)
    have a3' := mul_le_mul_of_nonneg_right a3 hc0.le
    linarith only [k, a3', a2, hm0]

end Mathri.Pi
