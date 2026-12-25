/-
Between the kernel and the quotient of the binary64 `softmax2`: the denominator `1 + E` as a
double-double, from `(Rh + Rl)·2^K ≈ E` (`fin_spec`).
-/
module

public import Mathri.Special.Softmax2.F64.P0.Fn
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Softmax2.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A value with an exact product by `2^k` in the normal range. -/
theorem mul_pow_exact {a c : Binary64} {k : ℤ} (fa : Fin64 a) (fc : Fin64 c)
    (hc : val c = 2 ^ k) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a * 2 ^ k|) (h3 : |val a * 2 ^ k| ≤ 2 ^ 64) :
    Fin64 (a * c) ∧ val (a * c) = val a * 2 ^ k := by
  have f := mul_fin fa fc (by rw [hc]; exact big64 h3)
  refine ⟨f, ?_⟩
  rw [mul_val f, hc, roundAt_mul_two_zpow k h1 h2, roundAt_of_onGrid (onGrid_val fa)]

/-- `G/S` against `σ = g/(1 + E)`. -/
theorem quo_near {G S g E : ℝ} (hG : |G - g| ≤ 1 / 2 ^ 61) (hg : 0 ≤ g) (hg2 : g ≤ 21 / 10)
    (hS : |S - (1 + E)| ≤ 1 / 2 ^ 62) (hE : 0 ≤ E) : |G / S - g / (1 + E)| ≤ 1 / 2 ^ 59 := by
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have S0 : 1 / 2 ≤ S := by linarith only [s1, hE]
  have E0 : 1 ≤ 1 + E := by linarith only [hE]
  have Sp : 0 < S := by linarith only [S0]
  have Ep : 0 < 1 + E := by linarith only [E0]
  have hpos : 0 < S * (1 + E) := mul_pos Sp Ep
  have e : G / S - g / (1 + E) = ((G - g) * (1 + E) - g * (S - (1 + E))) / (S * (1 + E)) := by
    field_simp; ring
  have S1 : 99 / 100 ≤ S := by linarith only [s1, E0]
  have k1 := abs_sub_le ((G - g) * (1 + E)) 0 (g * (S - (1 + E)))
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul, abs_of_nonneg hg, abs_of_pos Ep] at k1
  have k2 := mul_le_mul_of_nonneg_right hG Ep.le
  have k3 := mul_le_mul hg2 hS (abs_nonneg _) (by norm_num)
  have k4 := mul_le_mul_of_nonneg_right S1 Ep.le
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith only [k1, k2, k3, k4, E0]

/-- The denominator `1 + E` and the result from the kernel's values. -/
theorem fin_spec {Rh Rl sc : Binary64} {K : ℤ} {E : ℝ} {sh : Bool} (fR : Fin64 Rh)
    (fr : Fin64 Rl) (fs : Fin64 sc) (hsc : val sc = 2 ^ K) (h1 : 1 / 2 ≤ val Rh)
    (hr : |val Rl| ≤ val Rh / 2 ^ 50) (hK : (2 : ℝ) ^ (-1010 : ℤ) ≤ 2 ^ K)
    (E0 : 0 ≤ E) (E1 : E ≤ 1) (hsf : sh = false → |(val Rh + val Rl) * 2 ^ K - E| ≤ 1 / 2 ^ 64)
    (hst : sh = true → E ≤ 1 / 2 ^ 64) :
    ∃ s sl : Binary64, Fin64 s ∧ Fin64 sl ∧ 1 ≤ val s ∧ val s ≤ 21 / 10 ∧ |val sl| ≤ 1 / 2 ^ 46 ∧
      |val s + val sl - (1 + E)| ≤ 1 / 2 ^ 62 ∧ ∀ sw : Bool, fin Rh Rl sc sh sw =
        if sw then (quo Rh Rl s sl * sc) * (if sh then d64 wP128 else d64 wOne64)
        else quo (d64 wOne64) (d64 0) s sl := by
  obtain ⟨fo, vo⟩ := wOne64_spec
  obtain ⟨z0, zv⟩ := zero64_spec
  have z0' : Fin64 (d64 0) := z0
  have zv' : val (d64 0) = 0 := zv
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 10 → |z| ≤ 2 ^ 1000 := fun h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have p := two_zpow_pos K
  have Rp : 0 < val Rh := by linarith only [h1]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  -- `h` and `l`
  have key : ∃ g : Binary64, g = (if sh then d64 0 else sc) ∧ Fin64 (Rh * g) ∧ Fin64 (Rl * g) ∧
      0 ≤ val (Rh * g) ∧ val (Rh * g) ≤ 1 + 1 / 2 ^ 40 ∧ |val (Rl * g)| ≤ 1 / 2 ^ 48 ∧
      |val (Rh * g) + val (Rl * g) - E| ≤ 1 / 2 ^ 63 := by
    refine ⟨_, rfl, ?_⟩
    cases sh
    · have a1 := hsf rfl
      obtain ⟨a2, a3⟩ := abs_le.1 a1
      have b0 : val Rh * 2 ^ K * (99 / 100) ≤ (val Rh + val Rl) * 2 ^ K := by
        have := mul_le_mul_of_nonneg_right (by linarith only [r1, Rp] :
          val Rh * (99 / 100) ≤ val Rh + val Rl) p.le
        linarith only [this]
      have b1 : val Rh * 2 ^ K ≤ 2 := by linarith only [b0, a3, E1]
      have n1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 := by
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have n2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1010 : ℤ) / 2 := by
        rw [show (2 : ℝ) ^ (-1010 : ℤ) / 2 = 2 ^ (-1011 : ℤ) by
          rw [show (-1010 : ℤ) = -1011 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have hp := mul_pos Rp p
      have n3 : (2 : ℝ) ^ (-1010 : ℤ) / 2 ≤ val Rh * 2 ^ K := by
        have := mul_le_mul_of_nonneg_right h1 p.le
        generalize (2 : ℝ) ^ (-1010 : ℤ) = B at hK ⊢
        linarith only [this, hK]
      obtain ⟨fh, vh⟩ := mul_pow_exact fR fs hsc (by rw [abs_of_pos Rp]; exact n1.trans h1)
        (by rw [abs_of_pos hp]; exact n2.trans n3)
        (by rw [abs_of_pos hp]; exact b1.trans (by norm_num))
      have hl : |val Rl * val sc| ≤ 2 / 2 ^ 50 := by
        rw [hsc, abs_mul, abs_of_pos p]
        have := mul_le_mul_of_nonneg_right hr p.le
        linarith only [this, b1]
      obtain ⟨fl, -, el⟩ := op_mul fr fs (big (hl.trans (by norm_num)))
      obtain ⟨c1, c2⟩ := abs_le.1 el
      obtain ⟨c3, c4⟩ := abs_le.1 hl
      have hle : val Rh * 2 ^ K ≤ 1 + 1 / 2 ^ 40 := by
        rw [hsc] at c3
        linarith only [c3, a3, E1]
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨fh, fl, by rw [vh]; exact hp.le, by rw [vh]; exact hle, ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4, hl, t]
      · rw [vh, abs_le]
        rw [hsc] at c1 c2 hl
        constructor <;> linarith only [c1, c2, hl, a2, a3, t]
    · have a := hst rfl
      simp only [ite_true]
      have e1 : ∀ x : Binary64, Fin64 x → Fin64 (x * d64 0) ∧ val (x * d64 0) = 0 := fun x fx => by
        have f := mul_fin fx z0' (by rw [zv', mul_zero, abs_zero]; exact (two_zpow_pos _).le)
        refine ⟨f, ?_⟩
        rw [mul_exact f (by rw [zv', mul_zero, ← zv']; exact onGrid_val z0'), zv', mul_zero]
      obtain ⟨g1, g2⟩ := e1 _ fR
      obtain ⟨g3, g4⟩ := e1 _ fr
      refine ⟨g1, g3, by rw [g2], by rw [g2]; positivity, by rw [g4, abs_zero]; positivity, ?_⟩
      rw [g2, g4, add_zero, zero_sub, abs_neg, abs_of_nonneg E0]
      linarith only [a, (by positivity : (0 : ℝ) < 1 / 2 ^ 64)]
  obtain ⟨g, hg, fh, fl, p1, p2, p3, p4⟩ := key
  have h9 : (2 : ℝ) ^ 1 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  rw [pow_one] at h9
  obtain ⟨f1, f2, v1, v2⟩ := t2s_spec fo fh
    (by rw [vo, abs_one]; exact one_le_pow₀ (by norm_num))
    (by rw [abs_of_nonneg p1]
        exact p2.trans (le_trans (by norm_num) h9))
  have e := rerr (val (d64 wOne64) + val (Rh * g))
  rw [← v1, vo] at e
  have e0 : |1 + val (Rh * g)| ≤ 21 / 10 := by
    rw [abs_of_nonneg (by linarith only [p1])]; linarith only [p2]
  rw [vo] at v1 v2
  obtain ⟨e1, e2⟩ := abs_le.1 e
  have s1 : 1 ≤ val (t2s (d64 wOne64) (Rh * g)).1 := by
    rw [v1]; exact rn_ge onGrid_one (by linarith only [p1])
  have hun : ∀ sw : Bool, fin Rh Rl sc sh sw =
      if sw then (quo Rh Rl (t2s (d64 wOne64) (Rh * g)).1 ((t2s (d64 wOne64) (Rh * g)).2 + Rl * g) * sc) *
        (if sh then d64 wP128 else d64 wOne64)
      else quo (d64 wOne64) (d64 0) (t2s (d64 wOne64) (Rh * g)).1
        ((t2s (d64 wOne64) (Rh * g)).2 + Rl * g) := by
    intro sw
    rw [hg]
    unfold fin
    cases sw <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  generalize t2s (d64 wOne64) (Rh * g) = u at *
  obtain ⟨p5, p6⟩ := abs_le.1 p3
  have hs : |val u.2 + val (Rl * g)| ≤ 2 / 2 ^ 48 := by
    rw [abs_le]; constructor <;> linarith only [v2, e1, e2, e0, p5, p6, t]
  obtain ⟨fsl, -, esl⟩ := op_add f2 fl (big (hs.trans (by norm_num)))
  obtain ⟨c1, c2⟩ := abs_le.1 esl
  obtain ⟨c3, c4⟩ := abs_le.1 hs
  obtain ⟨c5, c6⟩ := abs_le.1 p4
  refine ⟨u.1, u.2 + Rl * g, f1, fsl, s1, by linarith only [e2, e0, p2, t], ?_, ?_, hun⟩
  · rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4, hs, t]
  · rw [abs_le]; constructor <;> linarith only [c1, c2, hs, c5, c6, v2, t]

end Mathri.Special.Softmax2.F64
