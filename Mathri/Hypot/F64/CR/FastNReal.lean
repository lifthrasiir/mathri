/-
The fast path of `mathri_hypot_cr` with FMA on reals (`CR/FastN.lean`):

* `d_err`: `d`, the rounded `S - T²`, is within `2^-100·S` of it, through the roundings of the
  squares, of their errors and of the residual of the root;
* `pick_near`: with `h = T + D/V`, `V = T + h`, a slope `y0` just below `1/V`, a slope `y1` just
  above it and `d` close to `D`, the sums `T + d·y0` and `T + d·y1` are on the two sides of `h`;
* `newton_near`: one step `v(3 - v²)/2` from `v` near `1`, within `0.0018`
  below `1`, and `slope_near` the two slopes with their roundings.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 (pm)

/-- **The computed `S - T²`.** `A`, `B` the squares, `x2`, `y2` rounded, `R` their rounded sum. -/
theorem d_err {A B x2 y2 R dx dy g e s T ρ d η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη0 : 0 ≤ η)
    (hη : η ≤ (A + B) / 2 ^ 160) (hs0 : 0 ≤ s) (hs : s * s = R) (hηs : η * s ≤ (A + B) / 2 ^ 160)
    (hη1 : η ≤ 1)
    (h1 : |x2 - A| ≤ 1 / 2 ^ 53 * A + η) (h2 : |y2 - B| ≤ 1 / 2 ^ 53 * B + η)
    (h3 : |R - (x2 + y2)| ≤ 1 / 2 ^ 53 * |x2 + y2| + η)
    (h4 : |dx - (A - x2)| ≤ 1 / 2 ^ 53 * |A - x2| + η)
    (h5 : |dy - (B - y2)| ≤ 1 / 2 ^ 53 * |B - y2| + η)
    (h6 : |g - (dx + dy)| ≤ 1 / 2 ^ 53 * |dx + dy| + η)
    (h7 : |e - (x2 + y2 - R + g)| ≤ 1 / 2 ^ 53 * |x2 + y2 - R + g| + η)
    (h8 : |T - s| ≤ 1 / 2 ^ 53 * s + η)
    (h9 : |ρ - (T * T - R)| ≤ 1 / 2 ^ 53 * |T * T - R| + η)
    (h10 : |d - (e - ρ)| ≤ 1 / 2 ^ 53 * |e - ρ| + η) :
    |R - (A + B)| ≤ 21 / 10 / 2 ^ 53 * (A + B) ∧ |d - (A + B - T * T)| ≤ (A + B) / 2 ^ 100 := by
  have hS : 0 ≤ A + B := add_nonneg hA hB
  rw [abs_sub_comm] at h1 h2
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have b3 : |x2 + y2| ≤ 1001 / 1000 * (A + B) := by
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, hη, hS, hA, hB]
  have h3' := abs_le.1 (h3.trans (add_le_add_left (mul_le_mul_of_nonneg_left b3 (by norm_num)) η))
  have hR : |R - (A + B)| ≤ 21 / 10 / 2 ^ 53 * (A + B) := by
    rw [abs_le]; constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2, hη, hS]
  have hR' := abs_le.1 hR
  refine ⟨hR, ?_⟩
  -- the errors of the squares
  have h4' := abs_le.1 (h4.trans (add_le_add_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) η))
  have h5' := abs_le.1 (h5.trans (add_le_add_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) η))
  have b6 : |dx + dy| ≤ 1001 / 1000 / 2 ^ 53 * (A + B) := by
    rw [abs_le]
    constructor <;> linarith only [h1'.1, h1'.2, h2'.1, h2'.2, h4'.1, h4'.2, h5'.1, h5'.2, hη, hS]
  have b6' := abs_le.1 b6
  have h6' := abs_le.1 (h6.trans (add_le_add_left (mul_le_mul_of_nonneg_left b6 (by norm_num)) η))
  have b7 : |x2 + y2 - R + g| ≤ 201 / 100 / 2 ^ 53 * (A + B) := by
    rw [abs_le]; constructor <;> linarith only [h3'.1, h3'.2, h6'.1, h6'.2, b6'.1, b6'.2, hη, hS]
  have b7' := abs_le.1 b7
  have h7' := abs_le.1 (h7.trans (add_le_add_left (mul_le_mul_of_nonneg_left b7 (by norm_num)) η))
  -- the residual of the root
  have b9 : |T * T - R| ≤ 202 / 100 / 2 ^ 53 * (A + B) := by
    have h8' := abs_le.1 h8
    have e1 : T * T - R = (T - s) * (T + s) := by rw [← hs]; ring
    have hT : |T + s| ≤ 2001 / 1000 * s + η := by
      rw [abs_le]; constructor <;> linarith only [h8'.1, h8'.2, hs0, hη0]
    rw [e1, abs_mul]
    refine (mul_le_mul h8 hT (abs_nonneg _) (by positivity)).trans ?_
    have e2 : (1 / 2 ^ 53 * s + η) * (2001 / 1000 * s + η) =
        1 / 2 ^ 53 * (2001 / 1000) * R + (1 / 2 ^ 53 + 2001 / 1000) * (η * s) + η * η := by
      rw [← hs]; ring
    rw [e2]
    have hηη : η * η ≤ η := by nlinarith only [hη0, hη1]
    linarith only [hR'.2, hηs, hηη, hη, hS]
  have b9' := abs_le.1 b9
  have h9' := abs_le.1 (h9.trans (add_le_add_left (mul_le_mul_of_nonneg_left b9 (by norm_num)) η))
  have b10 : |e - ρ| ≤ 41 / 10 / 2 ^ 53 * (A + B) := by
    rw [abs_le]; constructor <;> linarith only [h7'.1, h7'.2, b7'.1, b7'.2, h9'.1, h9'.2, b9'.1, b9'.2, hη, hS]
  have h10' := abs_le.1 (h10.trans (add_le_add_left (mul_le_mul_of_nonneg_left b10 (by norm_num)) η))
  rw [abs_le]
  constructor <;> linarith only [h4'.1, h4'.2, h5'.1, h5'.2, h6'.1, h6'.2, h7'.1, h7'.2, h9'.1,
    h9'.2, h10'.1, h10'.2, hη, hS]

/-- **The two sums are on the two sides of `h`** when `d` is close to `D = V·(h - T)`. -/
theorem pick_near {T h V D d y0 y1 : ℝ} (hV : 0 < V) (hD : V * (h - T) = D)
    (h0 : y0 * V ≤ 1 - 6 / 1000000) (h1 : 1 + 6 / 1000000 ≤ y1 * V)
    (hd : |d - D| ≤ |d| / 2 ^ 18) :
    (T + d * y0 ≤ h ∧ h ≤ T + d * y1) ∨ (T + d * y1 ≤ h ∧ h ≤ T + d * y0) := by
  have hd' := abs_le.1 hd
  have key : ∀ {y : ℝ}, (d * y) * V ≤ D → T + d * y ≤ h := fun {y} hy => by
    have : (d * y) * V ≤ (h - T) * V := by rw [mul_comm (h - T)]; linarith only [hy, hD]
    linarith only [le_of_mul_le_mul_right this hV]
  have key' : ∀ {y : ℝ}, D ≤ (d * y) * V → h ≤ T + d * y := fun {y} hy => by
    have : (h - T) * V ≤ (d * y) * V := by rw [mul_comm (h - T)]; linarith only [hy, hD]
    linarith only [le_of_mul_le_mul_right this hV]
  rcases le_total 0 d with hs | hs
  · rw [abs_of_nonneg hs] at hd'
    have m0 := mul_le_mul_of_nonneg_left h0 hs
    have m1 := mul_le_mul_of_nonneg_left h1 hs
    exact Or.inl ⟨key (by linarith only [m0, hd'.2, hs]), key' (by linarith only [m1, hd'.1, hs])⟩
  · rw [abs_of_nonpos hs] at hd'
    have m0 := mul_le_mul_of_nonpos_left h0 hs
    have m1 := mul_le_mul_of_nonpos_left h1 hs
    exact Or.inr ⟨key (by linarith only [m1, hd'.2, hs]), key' (by linarith only [m0, hd'.1, hs])⟩

/-- One Newton step for the reciprocal square root, from `v` with `v² ∈ [0.932, 1.07]`. -/
theorem newton_near {v : ℝ} (hv : 0 < v) (h1 : 233 / 250 ≤ v * v) (h2 : v * v ≤ 107 / 100) :
    1 - 1797 / 1000000 ≤ v * (3 - v * v) / 2 ∧ v * (3 - v * v) / 2 ≤ 1 := by
  have l1 : 9654 / 10000 ≤ v := by
    by_contra h; push Not at h; nlinarith only [h, hv, h1]
  have l2 : v ≤ 103441 / 100000 := by
    by_contra h; push Not at h; nlinarith only [h, hv, h2]
  have e : 1 - v * (3 - v * v) / 2 = (1 - v) * (1 - v) * (2 + v) / 2 := by ring
  constructor
  · have h3 : (1 - v) * (1 - v) * (2 + v) ≤ 3594 / 1000000 := by
      rcases le_total v 1 with h | h
      · have m1 : (1 - v) * (1 - v) ≤ 346 / 10000 * (346 / 10000) :=
          mul_le_mul (by linarith only [l1]) (by linarith only [l1]) (by linarith only [h])
            (by norm_num)
        exact (mul_le_mul m1 (by linarith only [h] : 2 + v ≤ 3) (by linarith only [hv])
          (by norm_num)).trans (by norm_num)
      · have m1 : (v - 1) * (v - 1) ≤ 3441 / 100000 * (3441 / 100000) :=
          mul_le_mul (by linarith only [l2]) (by linarith only [l2]) (by linarith only [h])
            (by norm_num)
        rw [show (1 - v) * (1 - v) = (v - 1) * (v - 1) by ring]
        exact (mul_le_mul m1 (by linarith only [l2] : 2 + v ≤ 303441 / 100000)
          (by linarith only [hv]) (by norm_num)).trans (by norm_num)
    linarith only [e, h3]
  · have : 0 ≤ (1 - v) * (1 - v) * (2 + v) := mul_nonneg (mul_self_nonneg _) (by linarith only [hv])
    linarith only [e, this]

/-- A product with a factor within `ε` of `1`. -/
private theorem mul_near {z δ ε B : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ B) (hδ : |δ| ≤ ε) :
    z - B * ε ≤ z * (1 + δ) ∧ z * (1 + δ) ≤ z + B * ε := by
  have h := abs_le.1 (pm (abs_le.2 ⟨by linarith only [hz0, hz], hz⟩ : |z| ≤ B) hδ)
  constructor <;> linarith only [h.1, h.2]

/-- **The slopes with their roundings**: `Y0 = 2√r·y0` and `Y1 = 2√r·y1`. -/
theorem slope_near {v e1 e2 e3 e4 e5 Y0 : ℝ} (hv : 0 < v) (hv1 : 233 / 250 ≤ v * v)
    (hv2 : v * v ≤ 107 / 100) (h1 : |e1| ≤ 1 / 2 ^ 50) (h2 : |e2| ≤ 1 / 2 ^ 50)
    (h3 : |e3| ≤ 1 / 2 ^ 50) (h4 : |e4| ≤ 1 / 2 ^ 50) (h5 : |e5| ≤ 1 / 2 ^ 50)
    (hY : Y0 = 131071 / 131072 * ((v * (3 - v * v) / 2 - v * (v * v) / 2 * e2) * (1 + e1) *
      (1 + e3) * (1 + e4))) :
    0 ≤ Y0 ∧ Y0 ≤ 1 - 7 / 1000000 ∧ 1 + 7 / 1000000 ≤ Y0 * (65655 / 65536) * (1 + e5) ∧
      Y0 * (65655 / 65536) * (1 + e5) ≤ 2 := by
  obtain ⟨n1, n2⟩ := newton_near hv hv1 hv2
  have hv3 : v ≤ 2 := by nlinarith only [hv, hv2]
  have m0 : |v * (v * v) / 2 * e2| ≤ 2 * (1 / 2 ^ 50) := by
    refine pm ?_ h2
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul hv3 hv2 (mul_self_nonneg v) (by norm_num)
    linarith only [this]
  have m0' := abs_le.1 m0
  generalize v * (3 - v * v) / 2 = m at *
  generalize hq0 : m - v * (v * v) / 2 * e2 = q0 at *
  have a0 : 0 ≤ q0 := by linarith only [hq0, n1, m0'.2]
  have b0 : q0 ≤ 2 := by linarith only [hq0, n2, m0'.1]
  obtain ⟨a1, b1⟩ := mul_near a0 b0 h1
  generalize q0 * (1 + e1) = q1 at *
  obtain ⟨a2, b2⟩ := mul_near (B := 2) (z := q1) (by linarith only [a1, hq0, n1, m0'.2])
    (by linarith only [b1, hq0, n2, m0'.1]) h3
  generalize q1 * (1 + e3) = q2 at *
  obtain ⟨a3, b3⟩ := mul_near (B := 2) (z := q2) (by linarith only [a2, a1, hq0, n1, m0'.2])
    (by linarith only [b2, b1, hq0, n2, m0'.1]) h4
  generalize q2 * (1 + e4) = q3 at *
  have c1 : 1 - 17971 / 10000000 ≤ q3 := by linarith only [a3, a2, a1, hq0, n1, m0'.2]
  have c2 : q3 ≤ 1 + 1 / 2 ^ 40 := by linarith only [b3, b2, b1, hq0, n2, m0'.1]
  obtain ⟨a5, b5⟩ := mul_near (B := 2) (z := Y0 * (65655 / 65536)) (by linarith only [hY, c1])
    (by linarith only [hY, c2]) h5
  exact ⟨by linarith only [hY, c1], by linarith only [hY, c2], by linarith only [a5, hY, c1],
    by linarith only [b5, hY, c2]⟩

end Mathri.Hypot.F64
