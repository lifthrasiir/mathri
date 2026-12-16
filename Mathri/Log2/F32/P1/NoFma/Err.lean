/-
The error of the FMA-free binary32 `p1` kernel of `log2f` and `logf`
(`Mathri.Log2.F32.P1.NoFma.Fn`) on real numbers, with `u = 2^-24`: every product and every sum
rounded on its own.

* `lqn_q_real`: `q` by Horner's scheme, within `u` of `Q(w) = C1 + C2·w + C3·w²`.
* `lqn_tail_real`: the tail `t = RN(A + RN(B' + m))`, `A ≈ w·C0h`, `B' = RN(w·C0l)`,
  `m = RN(RN(w2·q) + lo)`, against `w·P(w) + lo`, `P(w) = C0h + C0l + w·Q(w)`. In base `e`,
  `A = w`, `C0h = 1`, `B' = C0l = 0`.
* `lqn_gen_real`: with `|w|/L` and `|w*|/L` at most `0.2002·|y|`, `w` within `2.001u·|w*|` of
  `w*`, the sum `s + t` is within `0.99u·|y|` of `y` (`Mathri.Log2.p1_sumE`).
* `lqn_one_real`: near `1` with `k = 0`, the result is `t`, within `2u·|y|`.
-/
module

public import Mathri.Log2.P1.Err

@[expose] public section

namespace Mathri.Log2

set_option exponentiation.threshold 2000

/-- **Horner's scheme** without FMA: `q = RN(RN(w·a) + C1)`, `a = RN(RN(w·C3) + C2)`. -/
theorem lqn_q_real {u η w c1 c2 c3 a' a q' q : ℝ} (hu : u = 1 / 2 ^ 24)
    (hη : η ≤ 1 / 2 ^ 140) (hw : |w| ≤ 5 / 256) (hc1 : |c1| ≤ 3 / 4) (hc2 : |c2| ≤ 1 / 2)
    (hc3 : |c3| ≤ 3 / 8) (ha' : |a' - w * c3| ≤ u * |w * c3| + η)
    (ha : |a - (a' + c2)| ≤ u * |a' + c2| + η) (hq' : |q' - w * a| ≤ u * |w * a| + η)
    (hq : |q - (q' + c1)| ≤ u * |q' + c1| + η) :
    |q - (c1 + w * (c2 + w * c3))| ≤ 1 / 2 ^ 24 ∧ |c1 + w * (c2 + w * c3)| ≤ 1 := by
  subst hu
  have hw0 := abs_nonneg w
  have hwc3 : |w * c3| ≤ 1 / 128 := by
    rw [abs_mul]; have := mul_le_mul hw hc3 (abs_nonneg _) (by norm_num); linarith only [this]
  have ea' := rnd_abs (by norm_num) ha' hwc3
  have hb' : |a' + c2| ≤ 52 / 100 := by
    have h1 := abs_add_le a' c2
    have h2 := abs_sub_abs_le_abs_sub a' (w * c3)
    linarith only [h1, h2, ea', hwc3, hc2, hη]
  have ea := rnd_abs (by norm_num) ha hb'
  -- `a` against `w·C3 + C2`
  have eA : |a - (w * c3 + c2)| ≤ 1 / 2 ^ 24 * (53 / 100) + 2 * η := by
    have := abs_sub_le a (a' + c2) (w * c3 + c2)
    rw [show a' + c2 - (w * c3 + c2) = a' - w * c3 by ring] at this
    linarith only [this, ea, ea']
  have hA : |w * c3 + c2| ≤ 51 / 100 := by
    have := abs_add_le (w * c3) c2; linarith only [this, hwc3, hc2]
  have ha1 : |a| ≤ 52 / 100 := by
    have := abs_sub_abs_le_abs_sub a (w * c3 + c2); linarith only [this, eA, hA, hη]
  have hwa : |w * a| ≤ 1 / 90 := by
    rw [abs_mul]; have := mul_le_mul hw ha1 (abs_nonneg _) (by norm_num); linarith only [this]
  have eq' := rnd_abs (by norm_num) hq' hwa
  set Q := c1 + w * (c2 + w * c3) with hQd
  -- `q' + C1` against `Q`
  have e1 : |q' + c1 - Q| ≤ 1 / 2 ^ 24 * (1 / 90) + η + 5 / 256 * (1 / 2 ^ 24 * (53 / 100) + 2 * η) := by
    have e : q' + c1 - Q = (q' - w * a) + w * (a - (w * c3 + c2)) := by rw [hQd]; ring
    rw [e]
    have := abs_add_le (q' - w * a) (w * (a - (w * c3 + c2)))
    rw [abs_mul] at this
    have h2 := mul_le_mul hw eA (abs_nonneg _) (by norm_num)
    linarith only [this, h2, eq']
  have hQ : |Q| ≤ 76 / 100 := by
    have := abs_add_le c1 (w * (c2 + w * c3))
    rw [abs_mul] at this
    have h2 : |c2 + w * c3| ≤ 51 / 100 := by rw [add_comm]; exact hA
    have := mul_le_mul hw h2 (abs_nonneg _) (by norm_num)
    linarith only [this, hc1, abs_add_le c1 (w * (c2 + w * c3)), abs_mul w (c2 + w * c3)]
  have hX : |q' + c1| ≤ 77 / 100 := by
    have := abs_sub_abs_le_abs_sub (q' + c1) Q
    linarith only [this, e1, hQ, hη]
  have eq := rnd_abs (by norm_num) hq hX
  refine ⟨?_, by linarith only [hQ]⟩
  have := abs_sub_le q (q' + c1) Q
  linarith only [this, eq, e1, hη]

/-- **The tail** without FMA: `t = RN(A + B)`, `B = RN(B' + m)`, `B' = RN(w·C0l)`,
`m = RN(p + lo)`, `p = RN(w2·q)`, `w2 = RN(w·w)`, with `A` within `εA` of `w·C0h`. -/
theorem lqn_tail_real {u η w C0h C0l Q q w2 p lo m B' B A t εA : ℝ} (hu : u = 1 / 2 ^ 24)
    (hη0 : 0 ≤ η) (hw : |w| ≤ 5 / 256) (hQ : |Q| ≤ 1) (hq : |q - Q| ≤ 1 / 2 ^ 24) (hC0l : |C0l| ≤ 1 / 2 ^ 7) (hεA0 : 0 ≤ εA)
    (h2 : |w2 - w * w| ≤ u * |w * w| + η) (hp : |p - w2 * q| ≤ u * |w2 * q| + η)
    (hm : |m - (p + lo)| ≤ u * |p + lo| + η) (hB' : |B' - w * C0l| ≤ u * |w * C0l| + η)
    (hB : |B - (B' + m)| ≤ u * |B' + m| + η) (hA : |A - w * C0h| ≤ εA)
    (ht : |t - (A + B)| ≤ u * |A + B| + η) :
    |t - (w * (C0h + C0l + w * Q) + lo)| ≤
      u * |w * (C0h + C0l + w * Q) + lo| + 1001 / 1000 * εA + 6 * u * (w * w) + u / 32 * |w| +
        3 * u * |lo| + 10 * η := by
  subst hu
  have hww : 0 ≤ w * w := mul_self_nonneg w
  have hw0 := abs_nonneg w
  have hlo0 := abs_nonneg lo
  rw [abs_of_nonneg hww] at h2
  have hw2 : w * w ≤ 1 / 2 ^ 11 := by
    rw [← abs_mul_abs_self w]; have := mul_le_mul hw hw hw0 (by norm_num); linarith only [this]
  have hq1 : |q| ≤ 1 + 1 / 2 ^ 24 := by
    have := abs_sub_abs_le_abs_sub q Q; linarith only [this, hq, hQ]
  -- `w2·q` against `w²·Q`
  have bw2 : |w2| ≤ (1 + 1 / 2 ^ 24) * (w * w) + η := by
    have := abs_sub_abs_le_abs_sub w2 (w * w); rw [abs_of_nonneg hww] at this
    linarith only [this, h2]
  have bw2q : |w2 * q| ≤ ((1 + 1 / 2 ^ 24) * (w * w) + η) * (1 + 1 / 2 ^ 24) := by
    rw [abs_mul]; exact mul_le_mul bw2 hq1 (abs_nonneg _) (by positivity)
  have e3 : |w2 * q - w * w * Q| ≤ (1 / 2 ^ 24 * (w * w) + η) * (1 + 1 / 2 ^ 24) +
      w * w * (1 / 2 ^ 24) := by
    have e : w2 * q - w * w * Q = (w2 - w * w) * q + w * w * (q - Q) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hww]
    have a1 := mul_le_mul h2 hq1 (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul_of_nonneg_left hq hww
    linarith only [a1, a2]
  -- `p`, `m`, `B'`, `B`
  have ep : |p - w2 * q| ≤ 1 / 2 ^ 24 * (((1 + 1 / 2 ^ 24) * (w * w) + η) * (1 + 1 / 2 ^ 24)) + η :=
    rnd_abs (by norm_num) hp bw2q
  have bp : |p| ≤ |w2 * q| + |p - w2 * q| := by
    have := abs_sub_abs_le_abs_sub p (w2 * q); linarith only [this]
  have em : |m - (p + lo)| ≤ 1 / 2 ^ 24 * (|p| + |lo|) + η :=
    rnd_abs (by norm_num) hm (abs_add_le p lo)
  have bm : |m| ≤ |p| + |lo| + |m - (p + lo)| := by
    have := abs_sub_abs_le_abs_sub m (p + lo); have := abs_add_le p lo; linarith only [this, ‹|m| - |p + lo| ≤ _›]
  have hwl : |w * C0l| ≤ |w| / 2 ^ 7 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hC0l hw0; linarith only [this]
  have eB' : |B' - w * C0l| ≤ 1 / 2 ^ 24 * (|w| / 2 ^ 7) + η := rnd_abs (by norm_num) hB' hwl
  have bB' : |B'| ≤ |w| / 2 ^ 7 + |B' - w * C0l| := by
    have := abs_sub_abs_le_abs_sub B' (w * C0l); linarith only [this, hwl]
  have eB : |B - (B' + m)| ≤ 1 / 2 ^ 24 * (|B'| + |m|) + η :=
    rnd_abs (by norm_num) hB (abs_add_le B' m)
  -- `A + B` against `V`
  set V := w * (C0h + C0l + w * Q) + lo with hVd
  have eD : A + B - V = (A - w * C0h) + (B - (B' + m)) + (B' - w * C0l) + (m - (p + lo)) +
      (p - w2 * q) + (w2 * q - w * w * Q) := by rw [hVd]; ring
  have hD : |A + B - V| ≤ εA + |B - (B' + m)| + |B' - w * C0l| + |m - (p + lo)| +
      |p - w2 * q| + |w2 * q - w * w * Q| := by
    rw [eD]
    have a1 := abs_add_le ((A - w * C0h) + (B - (B' + m)) + (B' - w * C0l) + (m - (p + lo)) +
      (p - w2 * q)) (w2 * q - w * w * Q)
    have a2 := abs_add_le ((A - w * C0h) + (B - (B' + m)) + (B' - w * C0l) + (m - (p + lo)))
      (p - w2 * q)
    have a3 := abs_add_le ((A - w * C0h) + (B - (B' + m)) + (B' - w * C0l)) (m - (p + lo))
    have a4 := abs_add_le ((A - w * C0h) + (B - (B' + m))) (B' - w * C0l)
    have a5 := abs_add_le (A - w * C0h) (B - (B' + m))
    linarith only [a1, a2, a3, a4, a5, hA]
  -- the bound of `D` alone, linear in `w²`, `|w|`, `|lo|`, `η`, `εA`
  have hD' : |A + B - V| ≤ εA + (5 + 1 / 2 ^ 10) * (1 / 2 ^ 24) * (w * w) +
      (2 + 1 / 2 ^ 10) * (1 / 2 ^ 24) * (|w| / 2 ^ 7) + (2 + 1 / 2 ^ 10) * (1 / 2 ^ 24) * |lo| +
      7 * η := by
    linarith only [hD, e3, ep, bp, em, bm, eB', bB', eB, bw2q, hww, hw0, hlo0, hη0, hw2]
  have hAB : |A + B| ≤ |V| + |A + B - V| := by
    have := abs_sub_abs_le_abs_sub (A + B) V; linarith only [this]
  have et := ht.trans (by
    have := mul_le_mul_of_nonneg_left hAB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this] : 1 / 2 ^ 24 * |A + B| + η ≤ 1 / 2 ^ 24 * (|V| + |A + B - V|) + η)
  have := abs_sub_le t (A + B) V
  have hw32 : |w| / 2 ^ 7 * (2 + 1 / 2 ^ 10) ≤ |w| / 32 := by linarith only [hw0]
  linarith only [this, et, hD', hεA0, hww, hw0, hlo0, hη0, hw2, hw]

/-- **The general case**: with `|w|/L` and `|w*|/L` at most `0.2002·|y|`, the sum is within
`0.99u·|y|` of `y`, its error terms and the last rounding's `η` included. `εA ≤ κu·|w| + η` with
`κ·L ≤ 1` is the rounding of `w·C0h` in base `2` (`κ = 23/16`), `0` in base `e`. -/
theorem lqn_gen_real {u η L Y w ws lo P0 φ εC εT Elo εA κ : ℝ} (hu : u = 1 / 2 ^ 24)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2 ^ 140) (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hY : 1 / 58 ≤ |Y|)
    (hw : |w| / L ≤ 2002 / 10000 * |Y|) (hws : |ws| / L ≤ 2002 / 10000 * |Y|)
    (hwW : |w| ≤ 5 / 256) (hlo : |lo| ≤ |Y| / 2 ^ 8) (hElo : Elo ≤ u * |Y| / 2 ^ 7)
    (hC : εC ≤ |Y| / 2 ^ 36) (hT : εT ≤ |Y| / 2 ^ 30) (hφ : φ ≤ 1 / 2 ^ 25)
    (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : |Real.log (1 + w)| ≤ |w| / (1 - 5 / 256)) (hκ : κ * L ≤ 1)
    (hεA : εA ≤ κ * u * |w| + η) :
    εC + εT + Elo + (u * |w * P0 + lo| + 1001 / 1000 * εA + 6 * u * (w * w) + u / 32 * |w| +
      3 * u * |lo| + 10 * η) + φ * |w| + (2001 / 1000 * u * |ws| + η) / (1 - 5 / 256) / L + η ≤
        99 / 100 * u * |Y| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  have hY0 := abs_nonneg Y
  have hw0 := abs_nonneg w
  have hwL : |w| ≤ |w| / L := by rw [le_div_iff₀ hL0]; nlinarith only [hw0, hL1]
  have hlogL : |Real.log (1 + w) / L| ≤ 256 / 251 * (|w| / L) := by
    rw [abs_div, abs_of_pos hL0]
    have : |Real.log (1 + w)| / L ≤ |w| / (1 - 5 / 256) / L := div_le_div_of_nonneg_right hlw hL0.le
    have e : |w| / (1 - 5 / 256) / L = 256 / 251 * (|w| / L) := by field_simp; ring
    linarith only [this, e]
  have hwP : |w * P0 + lo| ≤ 256 / 251 * (|w| / L) + φ * |w| + |lo| := by
    have := abs_add_le (w * P0) lo
    have h2 := abs_sub_abs_le_abs_sub (w * P0) (Real.log (1 + w) / L)
    linarith only [this, h2, hP, hlogL]
  have hφw : φ * |w| ≤ 1 / 2 ^ 25 * (2002 / 10000 * |Y|) :=
    mul_le_mul hφ (hwL.trans hw) hw0 (by norm_num)
  have hww : w * w ≤ 5 / 256 * (2002 / 10000 * |Y|) := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul hwW (hwL.trans hw) hw0 (by norm_num)
  have hwsL : (2001 / 1000 * (1 / 2 ^ 24) * |ws| + η) / (1 - 5 / 256) / L =
      256 / 251 * (2001 / 1000 * (1 / 2 ^ 24) * (|ws| / L)) + 256 / 251 * (η / L) := by
    field_simp; ring
  have hηL : η / L ≤ η * (100 / 69) := by
    rw [div_le_iff₀ hL0]; nlinarith only [hη0, hL]
  have hηY : η ≤ |Y| / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 58 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hY]
  -- `κ·|w| ≤ 0.2002·|y|`
  have hκw : κ * |w| ≤ 2002 / 10000 * |Y| := by
    have e : κ * |w| = (κ * L) * (|w| / L) := by field_simp
    rw [e]
    have := mul_le_mul hκ hw (div_nonneg hw0 hL0.le) (by norm_num)
    linarith only [this]
  have hεA' : εA ≤ 1 / 2 ^ 24 * (2002 / 10000 * |Y|) + η := by
    have : κ * (1 / 2 ^ 24) * |w| = 1 / 2 ^ 24 * (κ * |w|) := by ring
    linarith only [hεA, this, hκw]
  rw [hwsL]
  have hlo0 := abs_nonneg lo
  linarith only [hwP, hφw, hww, hws, hw, hwL, hlo, hElo, hC, hT, hηL, hηY, hη0, hY0, hεA',
    mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)]

/-- **Near `1` with `k = 0`**: `s = lo = 0`, `w = w*`, `A = w·C0h`, and the result is `t`, within
`2u·|y|` of `y = log(1 + w)/L`. -/
theorem lqn_one_real {u η L w t P0 φ : ℝ} (hu : u = 1 / 2 ^ 24) (hη : η ≤ 1 / 2 ^ 140)
    (hL : 69 / 100 ≤ L) (hL1 : L ≤ 1) (hwW : |w| ≤ 5 / 256) (hw24 : 1 / 2 ^ 24 ≤ |w|)
    (hφ : φ ≤ 1 / 2 ^ 25) (hP : |w * P0 - Real.log (1 + w) / L| ≤ φ * |w|)
    (hlw : 98 / 100 * |w| ≤ |Real.log (1 + w)|)
    (ht : |t - (w * P0 + 0)| ≤ u * |w * P0 + 0| + 1001 / 1000 * 0 + 6 * u * (w * w) +
      u / 32 * |w| + 3 * u * |(0 : ℝ)| + 10 * η) :
    |t - Real.log (1 + w) / L| ≤ 2 * u * |Real.log (1 + w) / L| := by
  subst hu
  have hL0 : 0 < L := by linarith only [hL]
  set Y := Real.log (1 + w) / L with hYd
  have hw0 := abs_nonneg w
  have hYw : 98 / 100 * |w| ≤ |Y| := by
    rw [hYd, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
    have : 98 / 100 * |w| * L ≤ 98 / 100 * |w| := by nlinarith only [hw0, hL1]
    linarith only [this, hlw]
  simp only [add_zero, abs_zero, mul_zero] at ht
  have hwP : |w * P0| ≤ |Y| + φ * |w| := by
    have := abs_sub_abs_le_abs_sub (w * P0) Y; linarith only [this, hP]
  have hφw : φ * |w| ≤ 1 / 2 ^ 25 * |w| := mul_le_mul_of_nonneg_right hφ hw0
  have hww : w * w ≤ 5 / 256 * |w| := by
    rw [← abs_mul_abs_self w]; exact mul_le_mul_of_nonneg_right hwW hw0
  have hηw : η ≤ |w| / 2 ^ 100 := by
    have : (1 : ℝ) / 2 ^ 140 ≤ 1 / 2 ^ 24 / 2 ^ 100 := by norm_num
    linarith only [hη, this, hw24]
  have := abs_sub_le t (w * P0) Y
  have h1 := mul_le_mul_of_nonneg_left hwP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  linarith only [this, ht, hP, h1, hww, hφw, hηw, hYw, hw0]

end Mathri.Log2
