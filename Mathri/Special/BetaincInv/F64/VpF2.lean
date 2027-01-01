/-
The program's pairs for `v ∏_{i<8} (1 + a/(b+i)) - 1` (`vp_ok`), from the parts in `VPF`.
-/
module

public import Mathri.Special.BetaincInv.F64.VPF
import Mathri.Special.BetaincReg.F64.DWAny
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- A binding of four results. -/
theorem qd_bd {β : Type} {G : β → Prop} {F : Binary64 → Binary64 → Binary64 → Binary64 → β} {p : Binary64 × Binary64 × Binary64 × Binary64 × Unit}
    (h : ∀ x y z w, p = (x, y, z, w, ()) → G (F x y z w)) :
    G (bnd p.1 fun x => bnd p.2.1 fun y => bnd p.2.2.1 fun z => bnd p.2.2.2.1 fun w => F x y z w) := h _ _ _ _ rfl

/-- The error of `H`, in real numbers. -/
private theorem vp_real {a b v e P X κ E H M : ℝ} (a0 : 1 / 2 ^ 330 ≤ a) (a1 : a ≤ 1) (b0 : 1 / 2 ^ 330 ≤ b) (v0 : 0 < v) (v1 : v ≤ 1) (ab : 1 / 2 ^ 422 ≤ a * b)
    (he : e = (a * v - b * (1 - v)) / b) (P0 : 0 ≤ P) (P1 : P ≤ 7 * a) (hX : X = (1 + e) * (1 + P)) (hκ : κ = 1 / (a + b))
    (hM : M ≤ (1 + 1 / 2 ^ 52) * (a * v + b * (1 - v)))
    (hE : |E - e| ≤ 1 / 2 ^ 96 * |e| + 101 / 100 / 2 ^ 155 * (M / b) + 1 / 2 ^ 489 / b)
    (hH : |H - (E + P * (1 + E))| ≤ 1 / 2 ^ 93 * ((1 + |E|) * P + |E|) + 1 / 2 ^ 510) :
    |H - (X - 1)| ≤ 1 / 2 ^ 60 * (1 + |X - 1|) ∧
      (12 / 25 ≤ X → |H - (X - 1)| ≤ a * X * (1 / 2 ^ 153 * κ + 1 / 2 ^ 60 + 1 / 2 ^ 84 * (|Real.log X| / a))) := by
  have A0 : 0 < a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < b := lt_of_lt_of_le (by positivity) b0
  have w0 : 0 ≤ 1 - v := by linarith only [v1]
  have e0 := abs_nonneg e
  obtain ⟨m, hm⟩ : ∃ m, m = (a * v + b * (1 - v)) / b := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have Mm : M / b ≤ (1 + 1 / 2 ^ 52) * m := by rw [hm, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hM B0.le
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / 2 ^ 489 / b := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t2 : 1 / 2 ^ 488 / b = 2 * t := by rw [ht]; ring
  obtain ⟨d, hd⟩ : ∃ d, d = |E - e| := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; positivity
  rw [← hd, ← ht] at hE
  have E1 : |E| ≤ |e| + d := by have := abs_sub_abs_le_abs_sub E e; linarith only [this, hd]
  have Pd := mul_nonneg P0 d0
  have Pe := mul_nonneg P0 e0
  have tot : |H - (X - 1)| ≤ (1 + P) * ((1 + 1 / 2 ^ 90) * d) + 1 / 2 ^ 92 * ((1 + |e|) * P + |e|) + 1 / 2 ^ 500 := by
    have h1 := abs_add_le (H - (E + P * (1 + E))) ((1 + P) * (E - e))
    rw [show H - (E + P * (1 + E)) + (1 + P) * (E - e) = H - (X - 1) by rw [hX]; ring, abs_mul, abs_of_nonneg (by linarith only [P0] : 0 ≤ 1 + P), ← hd] at h1
    have h2 := mul_le_mul_of_nonneg_right E1 P0
    linarith only [h1, h2, hH, E1, Pd, Pe, P0, d0, e0, show (1 : ℝ) / 2 ^ 510 ≤ 1 / 2 ^ 500 by norm_num]
  have hε : (1 + 1 / 2 ^ 90) * d ≤ 1 / 2 ^ 95 * |e| + 11 / 10 / 2 ^ 155 * m + 1 / 2 ^ 488 / b := by rw [t2]; linarith only [hE, Mm, m0, e0, t0]
  refine ⟨?_, fun X0 => eta_le a0 a1 b0 v0 v1 ab he P0 P1 hX X0 hκ (hm ▸ hε) tot⟩
  have em : m ≤ |e| + 2 := by
    have : m = e + 2 * (1 - v) := by rw [hm, he]; field_simp; ring
    rw [this]; linarith only [le_abs_self e, v0]
  have s0 : 0 < 1 + e := by have : 1 + e = v * (a + b) / b := by { rw [he]; field_simp; ring }
                            rw [this]; positivity
  have eX : |e| ≤ 2 + |X - 1| := by
    have h1 := mul_nonneg s0.le P0
    have h2 := le_abs_self (X - 1)
    have h3 := abs_nonneg (X - 1)
    rcases abs_cases e with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith only [h1, h2, h3, hX, s0]
  have tb : t ≤ 1 / 2 ^ 150 := by
    rw [ht, div_le_iff₀ B0]; have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 150); refine le_trans (by norm_num) this
  have P7 : P ≤ 7 := by linarith only [P1, a1]
  have ε1 : (1 + 1 / 2 ^ 90) * d ≤ 1 / 2 ^ 94 * (|e| + 1) := by rw [t2] at hε; linarith only [hε, em, e0, tb]
  have k1 := mul_le_mul (show 1 + P ≤ 8 by linarith only [P7]) ε1 (by positivity) (by norm_num)
  have k2 := mul_le_mul_of_nonneg_left P7 (by linarith only [e0] : 0 ≤ 1 + |e|)
  linarith only [tot, k1, k2, eX, e0, abs_nonneg (X - 1), show (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 90 by norm_num]

/-- **The pairs.** -/
theorem vp_ok (f : Bool) {a b ph pl qh ql : Binary64} {P : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 1) (b0 : 1 / 2 ^ 330 ≤ val b)
    (b8 : val b ≤ 8) (ab : 1 / 2 ^ 422 ≤ val a * val b) (mx : 1 / 2 ^ 100 ≤ val a ∨ 1 / 2 ^ 100 ≤ val b) (h : PQ P ph pl qh ql) {tb : Bool}
    (htb : tb = decide (ph < d64 0x1430000000000000)) {sc : Binary64} (hsc : sc = if tb = true then d64 0x52b0000000000000 else d64 0x3ff0000000000000) :
    VpOk (val a) (1 / (val a + val b)) (P * prS (val a) (val b) 8) (s300 tb) (vPT f a b (ph * sc) (pl * sc) ph pl qh ql) := by
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) h.p0
  have P1 : P ≤ 1 := by have := lt_of_lt_of_le (by positivity) h.q0; linarith only [this]
  obtain ⟨p1, p2, q1, q2, n1, n2, z, hp, hq⟩ := h.heads
  have b91 : (8 : ℝ) ≤ 2 ^ 91 ∧ (1 : ℝ) ≤ 2 ^ 91 := by refine ⟨?_, ?_⟩ <;> norm_num
  obtain ⟨N, dN, hN⟩ := diff_ok f fa fb a0 (a1.trans b91.2) b0 (b8.trans b91.1) h.hd.fv h.fl h.hd.fw h.gl p1 p2 q1 q2 n1 n2 z
  rw [h.ep, h.eq] at hN
  have S := sc_ok h htb hsc
  obtain ⟨p7n, p7d⟩ := prod7_ok f fa fb (le_trans (by norm_num) a0) a1 (le_trans (by norm_num) b0) b8
  have Pp := PosP.div f p7n p7d (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [pr7_eq A0 B0] at Pp
  obtain ⟨r0, r7⟩ := pr7_le A0 a1 B0
  obtain ⟨o1, o2⟩ := one_d
  obtain ⟨z1, z2⟩ := zero_d
  unfold vPT
  refine tr_bd fun n0 n1 hn => pr_bd fun e0 e1 he => qd_bd fun N0 N1 D0 D1 h7 => pr_bd fun P0' P1' hP => pr_bd fun o0 o1' ho => pr_bd fun m0 m1 hm => pr_bd fun h0 h1 hh =>
    pr_bd fun r0' r1 hr => pr_bd fun t0 t1 ht => pr_bd fun u0 u1 hu => pr_bd fun q0 q1' hq' => pr_bd fun T0 T1 hT => ?_
  rw [h7] at Pp
  simp only at Pp
  rw [hP] at Pp
  rw [hn] at dN
  have T := tt_ok f fa fb A0.le a1 b0 b8 mx S (Pp.mono (by norm_num) (by norm_num) (by norm_num)) hr ht hu hq' hT
  have M0 : 0 ≤ val a * val ph + val b * val qh := by positivity
  have M1 : val a * val ph + val b * val qh ≤ 9 := by
    have h1 := mul_le_mul a1 p2 p1 (by norm_num); have h2 := mul_le_mul b8 q2 q1 (by norm_num); linarith only [h1, h2]
  have D1 : |val a * P - val b * (1 - P)| ≤ 16 := by
    have h1 := mul_le_mul a1 P1 P0.le (by norm_num); have h2 := mul_le_mul b8 (show 1 - P ≤ 1 by linarith only [P0]) (by linarith only [P1]) (by norm_num)
    have h3 := mul_pos A0 P0; have h4 := mul_nonneg B0.le (show 0 ≤ 1 - P by linarith only [P1])
    exact abs_le.2 ⟨by linarith only [h1, h2, h3, h4], by linarith only [h1, h2, h3, h4]⟩
  obtain ⟨E, dE, hE⟩ := ee_ok f fb z1 z2 b0 b8 dN hN D1 M0 (by linarith only [M1]) he
  have ib : 1 / val b ≤ 2 ^ 330 := by rw [div_le_iff₀ B0]; have := mul_le_mul_of_nonneg_left b0 (by positivity : (0 : ℝ) ≤ 2 ^ 330); refine le_trans (by norm_num) this
  have Eb : |E| ≤ 2 ^ 340 := by
    have h1 := abs_sub_abs_le_abs_sub E ((val a * P - val b * (1 - P)) / val b)
    have h2 : |(val a * P - val b * (1 - P)) / val b| ≤ 16 * 2 ^ 330 := by
      rw [abs_div, abs_of_pos B0, div_eq_mul_one_div]; exact mul_le_mul D1 ib (by positivity) (by norm_num)
    have h3 : (val a * val ph + val b * val qh) / val b ≤ 9 * 2 ^ 330 := by rw [div_eq_mul_one_div]; exact mul_le_mul M1 ib (by positivity) (by norm_num)
    have h4 : 1 / 2 ^ 489 / val b ≤ 1 * 2 ^ 330 := by rw [div_eq_mul_one_div]; exact mul_le_mul (by norm_num) ib (by positivity) (by norm_num)
    linarith only [h1, h2, h3, h4, hE, show (2 : ℝ) ^ 340 = 1024 * 2 ^ 330 by norm_num, show (0 : ℝ) < 2 ^ 330 by positivity]
  obtain ⟨H, dH, hH⟩ := hh_ok f (P := pr7 (val a) (val b)) o1 o2 z1 z2 r0 (by unfold pr7; linarith only [r7, a1]) (Pp.dw.mono (by norm_num)) dE Eb ho hm hh
  have eX : P * prS (val a) (val b) 8 = (1 + (val a * P - val b * (1 - P)) / val b) * (1 + pr7 (val a) (val b)) := by
    have : (1 + (val a * P - val b * (1 - P)) / val b) * (1 + pr7 (val a) (val b)) = P * (1 + val a / val b) * ((1 + val a / val b)⁻¹ * prS (val a) (val b) 8) := by
      unfold pr7; field_simp; ring
    rw [this, mul_assoc P, ← mul_assoc (1 + val a / val b), mul_inv_cancel₀ (by positivity), one_mul]
  have R := vp_real (M := val a * val ph + val b * val qh) a0 a1 b0 P0 P1 ab rfl r0 r7 eX rfl (by
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hp).2 A0.le; have h2 := mul_le_mul_of_nonneg_left (abs_le.1 hq).2 B0.le; linarith only [h1, h2]) hE hH
  have eT : P * s300 tb * (val a + val b) / val b * (1 + pr7 (val a) (val b)) = P * prS (val a) (val b) 8 * s300 tb := by rw [eX]; field_simp; ring
  rw [eT] at T
  exact ⟨⟨H, dH, R⟩, T.dw.mono (by norm_num), T.nm, mul_pos P0 (prS_pos A0 B0 8),
    (le_mul_of_one_le_right (mul_pos P0 (prS_pos A0 B0 8)).le (s300_one tb)).trans (T.hi.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))), T.rg (by norm_num) (by norm_num)⟩

end Mathri.Special.BetaincInv.F64
