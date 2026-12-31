/-
The last step's polynomial in doubles (`stepT_poly`): `em` for `e^t - 1`, `t` the value of `Mathri.Special.GammaIncInv.invS` at the computed `u`.
-/
module

public import Mathri.Special.GammaIncInv.Series
public import Mathri.Special.GammaIncInv.F64.Wt
public import Mathri.Special.GammaIncInv.F64.IrB
import Mathri.F64.Interval

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats
open Mathri.Special.GammaInc.F64 (bnd)

private theorem c2 : Fin64 (d64 4611686018427387904) ∧ val (d64 4611686018427387904) = 2 := by
  have := of_decodes (w := 4611686018427387904) (q := 2) (by decide +kernel); push_cast at this; exact this
private theorem c5 : Fin64 (d64 4617315517961601024) ∧ val (d64 4617315517961601024) = 5 := by
  have := of_decodes (w := 4617315517961601024) (q := 5) (by decide +kernel); push_cast at this; exact this
private theorem c1 : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem ch : Fin64 (d64 4602678819172646912) ∧ val (d64 4602678819172646912) = 1 / 2 := by
  have := of_decodes (w := 4602678819172646912) (q := 1 / 2) (by decide +kernel); push_cast at this; exact this
private theorem c6 : Fin64 (d64 4595172819793696085) ∧ |val (d64 4595172819793696085) - 1 / 6| ≤ 1 / 2 ^ 55 := by
  have := of_decodes (w := 4595172819793696085) (q := 6004799503160661 / 36028797018963968) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2]; norm_num [abs_le]
private theorem c24 : Fin64 (d64 4586165620538955093) ∧ |val (d64 4586165620538955093) - 1 / 24| ≤ 1 / 2 ^ 57 := by
  have := of_decodes (w := 4586165620538955093) (q := 6004799503160661 / 144115188075855872) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2]; norm_num [abs_le]

variable {a x g u : Binary64} {G S : ℝ}

private theorem wS {S : ℝ} (S1 : 1 ≤ S) (S2 : S ≤ 2 ^ 100) {j : ℕ} (hj : j ≤ 4) : Wok (S ^ j) :=
  ⟨le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) (one_le_pow₀ S1), by
    calc S ^ j ≤ (2 ^ 100) ^ j := pow_le_pow_left₀ (by linarith only [S1]) S2 j
      _ ≤ 2 ^ 480 := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)⟩

/-- The coefficients. -/
theorem coefs (S1 : 1 ≤ S) (S2 : S ≤ 2 ^ 100) (fa : Fin64 a) (fx : Fin64 x) (fg : Fin64 g) (hG : |G| ≤ S) (hH : |val a - val x - G| ≤ S) (x0 : 0 ≤ val x)
    (hX : val x + 1 ≤ S ^ 2) (eg : |val g - G| ≤ 1 / 2 ^ 46 * S) :
    let h := (a - x) - g
    let q := (-x) - g * h
    let r3 := h * h + q
    let H := val a - val x - G
    let Q := -val x - G * H
    Wt S 1 (1 / 2 ^ 45) h H ∧ Wt (S ^ 2) 3 (1 / 2 ^ 41) r3 (H * H + Q) ∧
      Wt (S ^ 3) 11 (1 / 2 ^ 38) (((d64 4611686018427387904 * h) * q - x) + (h * r3 - g * r3)) (H * 2 * Q - val x + (H * (H * H + Q) - G * (H * H + Q))) := by
  intro h q r3 H Q
  have w1 := wS S1 S2 (j := 1) (by norm_num)
  have w2 := wS S1 S2 (j := 2) (by norm_num)
  have w3 := wS S1 S2 (j := 3) (by norm_num)
  rw [pow_one] at w1
  have S0 := w1.pos
  have e2 : S * S = S ^ 2 := by ring
  have e3 : S * S ^ 2 = S ^ 3 := by ring
  have S23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ S1 (by norm_num)
  have ax : |val a - val x| ≤ 2 * S := by
    rw [show val a - val x = (val a - val x - G) + G by ring]; exact (abs_add_le _ _).trans (by linarith only [hG, hH])
  have wax : Wt S 2 (1 / 2 ^ 51) (a - x) (val a - val x) := by
    obtain ⟨F, E⟩ := subN fa fx (ex := 0) (ey := 0) (by simp) (by simp) ax (by
      have : (2 : ℝ) * 2 ^ 100 ≤ 2 ^ 1000 := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [this, S2])
    refine ⟨F, ax, E.trans ?_⟩
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * S := by
      calc (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        _ ≤ _ := by linarith only [S1]
    linarith only [this, S0]
  have wg : Wt S 1 (1 / 2 ^ 46) g G := ⟨fg, by rwa [one_mul], eg⟩
  have wh : Wt S 1 (1 / 2 ^ 45) h H := by
    have := wax.sub wg w1 (m' := 3) (e' := 1 / 2 ^ 45) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨this.fin, by rwa [one_mul], this.err⟩
  have wx : Wt (S ^ 2) 1 0 x (val x) := .of fx (by rw [abs_of_nonneg x0]; linarith only [hX])
  have wq : Wt (S ^ 2) 2 (1 / 2 ^ 43) q Q := by
    have p := wg.mul wh S0 S0 (e2 ▸ w2) (m' := 1) (e' := 1 / 2 ^ 44) (by norm_num) (by norm_num) (by norm_num)
    rw [e2] at p
    exact wx.neg.sub p w2 (by norm_num) (by norm_num) (by norm_num)
  have w3' : Wt (S ^ 2) 3 (1 / 2 ^ 41) r3 (H * H + Q) := by
    have p := wh.mul wh S0 S0 (e2 ▸ w2) (m' := 1) (e' := 1 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)
    rw [e2] at p
    exact p.add wq w2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨wh, w3', ?_⟩
  have p1 : Wt S 2 (1 / 2 ^ 43) (d64 4611686018427387904 * h) (H * 2) := by
    have := (⟨c2.1, by norm_num, by rw [c2.2]; norm_num⟩ : Wt 1 2 0 (d64 4611686018427387904) 2).mul wh one_pos S0 (by rwa [one_mul]) (m' := 2) (e' := 1 / 2 ^ 43)
      (by norm_num) (by norm_num) (by norm_num)
    rwa [one_mul, mul_comm (2 : ℝ)] at this
  have p2 := p1.mul wq S0 w2.pos (e3 ▸ w3) (m' := 4) (e' := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
  rw [e3] at p2
  have p3 := p2.sub (wx.wt w2.pos S23) w3 (m' := 5) (e' := 1 / 2 ^ 39) (by norm_num) (by norm_num) (by norm_num)
  have p4 := wh.mul w3' S0 w2.pos (e3 ▸ w3) (m' := 3) (e' := 5 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)
  have p5 := wg.mul w3' S0 w2.pos (e3 ▸ w3) (m' := 3) (e' := 5 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)
  rw [e3] at p4 p5
  exact p3.add (p4.sub p5 w3 (m' := 6) (e' := 11 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)) w3 (by norm_num) (by norm_num) (by norm_num)

/-- The program's polynomial is `invS`. -/
theorem invS_eq (G H X U : ℝ) : invS G H X U = U * (1 - U * (H * (1 / 2) - U * (2 * (H * (1 / 2) * (H * (1 / 2))) - (H * H + (-X - G * H)) * (1 / 6) -
    U * (5 * (H * (1 / 2)) * (H * (1 / 2) * (H * (1 / 2)) - (H * H + (-X - G * H)) * (1 / 6)) +
      (H * 2 * (-X - G * H) - X + (H * (H * H + (-X - G * H)) - G * (H * H + (-X - G * H)))) * (1 / 24))))) := by
  unfold invS P3 P4; ring

/-- `t`, the value of the polynomial. -/
noncomputable def polT (u h r3 r4 : Binary64) : Binary64 :=
  let a2 := h * d64 4602678819172646912
  let a3 := r3 * d64 4595172819793696085
  let a4 := r4 * d64 4586165620538955093
  let b2 := a2 * a2
  u * (d64 4607182418800017408 - u * (a2 - u * ((d64 4611686018427387904 * b2 - a3) - u * ((d64 4617315517961601024 * a2) * (b2 - a3) + a4))))

theorem polT_near {h r3 r4 : Binary64} {H R3 R4 T : ℝ} (S1 : 1 ≤ S) (S2 : S ≤ 2 ^ 100) (fu : Fin64 u) (hu : |val u| * S ≤ 1 / 4000)
    (wh : Wt S 1 (1 / 2 ^ 45) h H) (w3 : Wt (S ^ 2) 3 (1 / 2 ^ 41) r3 R3) (w4 : Wt (S ^ 3) 11 (1 / 2 ^ 38) r4 R4)
    (hT : T = val u * (1 - val u * (H * (1 / 2) - val u * (2 * (H * (1 / 2) * (H * (1 / 2))) - R3 * (1 / 6) - val u * (5 * (H * (1 / 2)) * (H * (1 / 2) * (H * (1 / 2)) - R3 * (1 / 6)) +
      R4 * (1 / 24)))))) : Wt (|val u| + 1 / 2 ^ 900) (1001 / 1000) (3 / 2 ^ 53) (polT u h r3 r4) T := by
  have w1' := wS S1 S2 (j := 1) (by norm_num)
  rw [pow_one] at w1'
  have w2' := wS S1 S2 (j := 2) (by norm_num)
  have w3' := wS S1 S2 (j := 3) (by norm_num)
  have S0 := w1'.pos
  have wi : Wok (1 / S) := ⟨by
      have := one_div_le_one_div_of_le S0 S2
      exact le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) this,
    le_trans (by rw [div_le_one S0]; exact S1) (one_le_pow₀ (by norm_num))⟩
  have o1 : Wok (1 : ℝ) := ⟨by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  have wu : Wt (1 / S) (1 / 4000) 0 u (val u) := .of fu (by rw [mul_one_div, le_div_iff₀ S0]; exact hu)
  have e2 : S * S = S ^ 2 := by ring
  have e3 : S * S ^ 2 = S ^ 3 := by ring
  have i3 : 1 / S * S ^ 3 = S ^ 2 := by field_simp
  have i2 : 1 / S * S ^ 2 = S := by field_simp
  have i1 : 1 / S * S = 1 := by field_simp
  have a2 := wh.cmul (n := 1 / 2) (f := 0) (C := 1 / 2) ch.1 (by norm_num) (by rw [ch.2]; norm_num) w1' (m' := 1 / 2) (e' := 1 / 2 ^ 45) (by norm_num) (by norm_num) (by norm_num)
  have a3 := w3.cmul (n := 1 / 6) (f := 1 / 2 ^ 55) (C := 1 / 6) c6.1 (by norm_num) c6.2 w2' (m' := 1 / 2) (e' := 1 / 2 ^ 43) (by norm_num) (by norm_num) (by norm_num)
  have a4 := w4.cmul (n := 1 / 24) (f := 1 / 2 ^ 57) (C := 1 / 24) c24.1 (by norm_num) c24.2 w3' (m' := 1 / 2) (e' := 1 / 2 ^ 42) (by norm_num) (by norm_num) (by norm_num)
  have b2 := a2.mul a2 S0 S0 (e2 ▸ w2') (m' := 1 / 4) (e' := 1 / 2 ^ 44) (by norm_num) (by norm_num) (by norm_num)
  rw [e2] at b2
  have k5 : Wt 1 5 0 (d64 4617315517961601024) 5 := ⟨c5.1, by norm_num, by rw [c5.2]; norm_num⟩
  have k2 : Wt 1 2 0 (d64 4611686018427387904) 2 := ⟨c2.1, by norm_num, by rw [c2.2]; norm_num⟩
  have k1 : Wt 1 1 0 (d64 4607182418800017408) 1 := ⟨c1.1, by norm_num, by rw [c1.2]; norm_num⟩
  have p1 := k5.mul a2 one_pos S0 (by rwa [one_mul]) (m' := 5 / 2) (e' := 1 / 2 ^ 42) (by norm_num) (by norm_num) (by norm_num)
  rw [one_mul] at p1
  have p2 := b2.sub a3 w2' (m' := 3 / 4) (e' := 1 / 2 ^ 42) (by norm_num) (by norm_num) (by norm_num)
  have p3 := p1.mul p2 S0 w2'.pos (e3 ▸ w3') (m' := 2) (e' := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
  rw [e3] at p3
  have p4 := p3.add a4 w3' (m' := 5 / 2) (e' := 1 / 2 ^ 39) (by norm_num) (by norm_num) (by norm_num)
  have p5 := wu.mul p4 wi.pos w3'.pos (by rw [i3]; exact w2') (m' := 1 / 1000) (e' := 1 / 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)
  rw [i3] at p5
  have p6 := k2.mul b2 one_pos w2'.pos (by rwa [one_mul]) (m' := 1 / 2) (e' := 1 / 2 ^ 42) (by norm_num) (by norm_num) (by norm_num)
  rw [one_mul] at p6
  have p7 := (p6.sub a3 w2' (m' := 1) (e' := 1 / 2 ^ 41) (by norm_num) (by norm_num) (by norm_num)).sub p5 w2' (m' := 2) (e' := 1 / 2 ^ 40) (by norm_num) (by norm_num) (by norm_num)
  have p8 := wu.mul p7 wi.pos w2'.pos (by rw [i2]; exact w1') (m' := 1 / 2000) (e' := 1 / 2 ^ 48) (by norm_num) (by norm_num) (by norm_num)
  rw [i2] at p8
  have p9 := a2.sub p8 w1' (m' := 501 / 1000) (e' := 1 / 2 ^ 44) (by norm_num) (by norm_num) (by norm_num)
  have q1 := wu.mul p9 wi.pos S0 (by rw [i1]; exact o1) (m' := 1 / 7000) (e' := 1 / 2 ^ 55) (by norm_num) (by norm_num) (by norm_num)
  rw [i1] at q1
  have q2 := k1.sub q1 o1 (m' := 10002 / 10000) (e' := 13 / 10 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have pe : (0 : ℝ) < 1 / 2 ^ 900 := by positivity
  have u0 := abs_nonneg (val u)
  have u1 : |val u| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left S1 u0; linarith only [this, hu]
  have wv : Wok (|val u| + 1 / 2 ^ 900) := by
    constructor
    · refine le_trans ?_ (le_add_of_nonneg_left u0)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    · have h1 : (1 : ℝ) / 2 ^ 900 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have h2 : (2 : ℝ) ^ 1 ≤ 2 ^ 480 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      linarith only [h1, h2, u1]
  have wu' : Wt (|val u| + 1 / 2 ^ 900) 1 0 u (val u) := .of fu (by rw [one_mul]; exact le_add_of_nonneg_right pe.le)
  have := wu'.mul q2 wv.pos one_pos (by rwa [mul_one]) (m' := 1001 / 1000) (e' := 3 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_one, ← hT] at this
  exact this

/-- `e^t - 1` by its Taylor polynomial. -/
theorem exp_tay {t : ℝ} (h : |t| ≤ 1 / 3990) : |t + t ^ 2 * (1 / 2 + t * (1 / 6 + t * (1 / 24))) - (Real.exp t - 1)| ≤ 1 / 2 ^ 54 * |t| := by
  have b := Real.exp_bound (x := t) (by linarith only [h]) (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at b
  rw [abs_sub_comm] at b
  rw [show t + t ^ 2 * (1 / 2 + t * (1 / 6 + t * (1 / 24))) - (Real.exp t - 1) = 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 - Real.exp t by ring]
  refine b.trans ?_
  have t0 := abs_nonneg t
  have : |t| ^ 5 ≤ (1 / 3990) ^ 4 * |t| := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ t0 h 4) t0
  have n : ((1 : ℝ) / 3990) ^ 4 ≤ 1 / 2 ^ 47 := by norm_num
  have := mul_le_mul_of_nonneg_right n t0
  linarith only [this, ‹|t| ^ 5 ≤ _›, t0]

/-- `em`. -/
noncomputable def emT (t : Binary64) : Binary64 :=
  t + (t * t) * (d64 4602678819172646912 + t * (d64 4595172819793696085 + t * d64 4586165620538955093))

theorem emT_near {t : Binary64} {T V : ℝ} (hV : Wok V) (V1 : V ≤ 1 / 4000 + 1 / 2 ^ 50) (h : Wt V (1001 / 1000) (3 / 2 ^ 53) t T) :
    Wt V (1002 / 1000) (5 / 2 ^ 53) (emT t) (Real.exp T - 1) := by
  have V0 := hV.pos
  have o1 : Wok (1 : ℝ) := ⟨by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num), one_le_pow₀ (by norm_num)⟩
  have h1 : Wt 1 (1 / 3990) (1 / 2 ^ 60) t T := ⟨h.fin, h.sz.trans (by linarith only [V1]), h.err.trans (by linarith only [V1])⟩
  have k6 : Wt 1 (1 / 6) (1 / 2 ^ 55) (d64 4595172819793696085) (1 / 6) := ⟨c6.1, by norm_num, by rw [mul_one]; exact c6.2⟩
  have kh : Wt 1 (1 / 2) 0 (d64 4602678819172646912) (1 / 2) := ⟨ch.1, by norm_num, by rw [ch.2]; norm_num⟩
  have q1 := h1.cmul (n := 1 / 24) (f := 1 / 2 ^ 57) (C := 1 / 24) c24.1 (by norm_num) c24.2 o1 (m' := 1 / 90000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num) (by norm_num)
  have q2 := k6.add q1 o1 (m' := 1 / 5) (e' := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have q3 := h1.mul q2 one_pos one_pos (by rw [mul_one]; exact o1) (m' := 1 / 15000) (e' := 1 / 2 ^ 60) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_one] at q3
  have q4 := kh.add q3 o1 (m' := 6 / 10) (e' := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have q5 := h.mul h1 V0 one_pos (by rwa [mul_one]) (m' := 1 / 3980) (e' := 1 / 2 ^ 59) (by norm_num) (by norm_num) (by norm_num)
  have q6 := q5.mul q4 (by rwa [mul_one]) one_pos (by rwa [mul_one, mul_one]) (m' := 1 / 5000) (e' := 1 / 2 ^ 59) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_one, mul_one] at q6
  have q7 := h.add q6 hV (m' := 1002 / 1000) (e' := 42 / 10 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  have Tb := h1.sz; rw [mul_one] at Tb
  have x := exp_tay Tb
  rw [show T + T ^ 2 * (1 / 2 + T * (1 / 6 + T * (1 / 24))) = T + T * T * (1 / 2 + T * (1 / 6 + T * (1 / 24))) by ring] at x
  refine ⟨q7.fin, ?_, ?_⟩
  · have e := Real.abs_exp_sub_one_sub_id_le (x := T) (by linarith only [Tb])
    have s : T ^ 2 ≤ 1 / 3990 * |T| := by rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right Tb (abs_nonneg T)
    have a := abs_add_le (Real.exp T - 1 - T) T
    rw [sub_add_cancel] at a
    linarith only [a, e, s, h.sz, V0]
  · have a := abs_add_le (val (emT t) - (T + T * T * (1 / 2 + T * (1 / 6 + T * (1 / 24))))) (T + T * T * (1 / 2 + T * (1 / 6 + T * (1 / 24))) - (Real.exp T - 1))
    rw [sub_add_sub_cancel] at a
    refine a.trans ((add_le_add q7.err x).trans ?_)
    linarith only [h.sz, V0]

end Mathri.Special.GammaIncInv.F64
