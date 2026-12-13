/-
The error of the table branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2B`) on
real numbers, in terms of `B = (1 + 2^-40)·2^-7·q ≥ |N|` (`k2B_err`): `H + L - arctan q` is
within `42·2^-54·B³ + 2^-76·q`. Of the `B³` part, `31·2^-54` comes from adding `hl` unscaled
(`Mathri.Atan.atan_add_small`, in `k2B_args` with the bounds of the quotient's parts), `8·2^-54`
from `c` and `2·2^-54` from the three roundings of `L`; the rest comes from the quotient and the
table.
-/
module

import Mathri.Atan.F64.CR.FastKerBR
public import Mathri.Atan.F64.CR.FastKerE

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxHeartbeats 400000 in
/-- The quotient's parts against `B ≥ |N|`: the bounds of `hh` and `hl`, adding `hl` unscaled and
replacing `hh + hl` by `Q` under `arctan`. -/
private theorem k2B_args {x l hh hl N Q B : ℝ} (hx0 : 129 / 32768 ≤ x)
    (hx1 : x ≤ 1) (hlx : |l| ≤ x / 2 ^ 50) (hB : B = (x + l) * ((1 + 1 / 2 ^ 40) / 2 ^ 7))
    (hNB : |N| ≤ B) (hQN : |Q| ≤ |N|)
    (h1 : |hh| ≤ |N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194)
    (h2 : |hh - Q| ≤ |N| * (30 / 2 ^ 54) + 1 / 2 ^ 194)
    (h3 : |hh + hl - Q| ≤ |N| / 2 ^ 70 + |l| / 2 ^ 47 + 1 / 2 ^ 180) :
    1 / 2 ^ 15 ≤ B ∧ B ≤ 1 / 127 ∧ 0 ≤ B * B * B ∧ |hl| ≤ B * (31 / 2 ^ 54) ∧
      |hh| * (hh * hh) ≤ B * B * B * ((1 + 1 / 2 ^ 17) * ((1 + 1 / 2 ^ 17) * (1 + 1 / 2 ^ 17))) ∧
      |Real.arctan (hh + hl) - Real.arctan hh - hl| ≤ B * B * B * (3104 / 100 / 2 ^ 54) ∧
      |Real.arctan (hh + hl) - Real.arctan Q| ≤ (x + l) * (51 / 100) / 2 ^ 76 + 1 / 2 ^ 179 := by
  have hl' := abs_le.1 hlx
  have hq0 : x * (1 - 1 / 2 ^ 50) ≤ x + l := by linarith only [hl'.1]
  have hB0 : 1 / 2 ^ 15 ≤ B := by rw [hB]; linarith only [hq0, hx0]
  have hB1 : B ≤ 1 / 127 := by rw [hB]; linarith only [hl'.2, hx1]
  have hqB : x + l ≤ 2 ^ 7 * B := by rw [hB]; linarith only [hq0, hx0]
  have hla : |l| ≤ (x + l) / 2 ^ 49 := by linarith only [hlx, hq0, hx0]
  have hN0 := abs_nonneg N
  -- `hh`, `hl`, `hh + hl`
  have hhh : |hh| ≤ B * (1 + 1 / 2 ^ 17) := by linarith only [h1, hNB, hB0, hN0]
  have hhl : |hl| ≤ B * (31 / 2 ^ 54) := by
    have e : hl = (hh + hl - Q) - (hh - Q) := by ring
    rw [e]
    have := abs_sub (hh + hl - Q) (hh - Q)
    linarith only [this, h2, h3, hNB, hla, hqB, hB0, hN0]
  have hsum : |hh + hl| ≤ B * (1 + 1 / 2 ^ 17) := by
    have := abs_le_of_sub h3
    linarith only [this, hQN, hNB, hla, hqB, hB0, hN0]
  have ha0 := abs_nonneg hh
  have hb0 := abs_nonneg hl
  have hw0 := abs_nonneg (hh + hl)
  have hBp : 0 ≤ B := by linarith only [hB0]
  -- the products
  have hsq : hh * hh = |hh| * |hh| := (abs_mul_abs_self hh).symm
  have p1 : |hh| * (hh * hh) ≤ B * B * B * ((1 + 1 / 2 ^ 17) * ((1 + 1 / 2 ^ 17) *
      (1 + 1 / 2 ^ 17))) := by
    rw [hsq]
    have k1 := mul_le_mul hhh hhh ha0 (by positivity)
    have k2 := mul_le_mul hhh k1 (by positivity) (by positivity)
    exact k2.trans_eq (by ring)
  have p2 : |hl| * |hh| * |hh + hl| ≤ B * B * B * (31 / 2 ^ 54 * ((1 + 1 / 2 ^ 17) *
      (1 + 1 / 2 ^ 17))) := by
    have k1 := mul_le_mul hhl hhh ha0 (by positivity)
    have k2 := mul_le_mul k1 hsum hw0 (by positivity)
    exact k2.trans_eq (by ring)
  have p3 : |hl| * |hl| * |hl| ≤ B * B * B * (31 / 2 ^ 54 * (31 / 2 ^ 54 * (31 / 2 ^ 54))) := by
    have k1 := mul_le_mul hhl hhl hb0 (by positivity)
    have k2 := mul_le_mul k1 hhl hb0 (by positivity)
    exact k2.trans_eq (by ring)
  have hB3 : 0 ≤ B * B * B := by positivity
  have hB3' : B * B * B ≤ 1 / 2 ^ 20 := by
    have k1 := mul_le_mul hB1 hB1 hBp (by norm_num)
    have k2 := mul_le_mul k1 hB1 hBp (by norm_num)
    linarith only [k2]
  -- `arctan(hh + hl)`
  have hhs : |hh| ≤ 1 / 64 := by linarith only [hhh, hB1]
  have hls : |hl| ≤ 1 / 64 := by linarith only [hhl, hB1]
  have E2 := atan_add_small hhs hls
  have hQs : |Q| ≤ 1 / 64 := by linarith only [hQN, hNB, hB1]
  have E3 := atan_lip_small (a := hh + hl) (b := Q) (by linarith only [hsum, hB1]) hQs
  refine ⟨hB0, hB1, hB3, hhl, p1, ?_, ?_⟩
  · linarith only [E2, p2, p3, hB3]
  · have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 11 by norm_num)
    linarith only [E3, this, hNB, hla, hB, hN0]

set_option maxHeartbeats 1000000 in
/-- **The error of the table branch** in terms of `B ≥ |N|`. -/
theorem k2B_err {x l Th Tl hh hl c H s2 r1 r2 L N Q B θ : ℝ} (hx0 : 129 / 32768 ≤ x)
    (hx1 : x ≤ 1) (hlx : |l| ≤ x / 2 ^ 50) (hB : B = (x + l) * ((1 + 1 / 2 ^ 40) / 2 ^ 7))
    (hNB : |N| ≤ B) (hQN : |Q| ≤ |N|) (hθ1 : θ ≤ 1)
    (hTab : |Th + Tl - θ| ≤ θ / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52) (hTh : Th ≤ 1)
    (h1 : |hh| ≤ |N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194)
    (h2 : |hh - Q| ≤ |N| * (30 / 2 ^ 54) + 1 / 2 ^ 194)
    (h3 : |hh + hl - Q| ≤ |N| / 2 ^ 70 + |l| / 2 ^ 47 + 1 / 2 ^ 180)
    (hc : |c - (Real.arctan hh - hh)| ≤ |hh| * (hh * hh) / 2 ^ 51 + 1 / 2 ^ 190)
    (hcb : |c| ≤ |hh| * (hh * hh) * (3335 / 10000) + 1 / 2 ^ 190)
    (hs : H + s2 = Th + hh) (hs2 : |s2| ≤ 1 / 2 ^ 52)
    (e1 : |r1 - (hl + c)| ≤ u * |hl + c| + η) (e2 : |r2 - (Tl + r1)| ≤ u * |Tl + r1| + η)
    (e3 : |L - (s2 + r2)| ≤ u * |s2 + r2| + η) :
    |H + L - (θ + Real.arctan Q)| ≤ B * B * B * (42 / 2 ^ 54) + (x + l) / 2 ^ 76 ∧
      |L| ≤ B * B * B * (3336 / 10000) + 1 / 2 ^ 49 := by
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
  obtain ⟨hB0, hB1, hB3, hhl, p1, E2, E3⟩ := k2B_args hx0 hx1 hlx hB hNB hQN h1 h2 h3
  have hl' := abs_le.1 hlx
  have hq0 : x * (1 - 1 / 2 ^ 50) ≤ x + l := by linarith only [hl'.1]
  have hBp : 0 ≤ B := by linarith only [hB0]
  -- the roundings
  have hTla : |Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh]
  have hlc : |hl + c| ≤ B * (31 / 2 ^ 54) + B * B * B * (33351 / 100000) + 1 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [hhl, hcb, p1, hB3])
  have hr1 : |r1| ≤ B * (32 / 2 ^ 54) + B * B * B * (33352 / 100000) + 1 / 2 ^ 189 := by
    have := abs_le_of_sub e1; linarith only [this, hlc, hB3, hB1, hBp]
  have htr : |Tl + r1| ≤ 1 / 2 ^ 52 + (B * (32 / 2 ^ 54) + B * B * B * (33352 / 100000) +
      1 / 2 ^ 189) := (abs_add_le _ _).trans (by linarith only [hTla, hr1])
  have hr2 : |r2| ≤ 1 / 2 ^ 51 + B * B * B * (33353 / 100000) := by
    have := abs_le_of_sub e2; linarith only [this, htr, hB3, hB1, hBp]
  have hsr : |s2 + r2| ≤ 1 / 2 ^ 52 + (1 / 2 ^ 51 + B * B * B * (33353 / 100000)) :=
    (abs_add_le _ _).trans (by linarith only [hs2, hr2])
  -- the sum
  have hθt : θ / 2 ^ 100 ≤ 1 / 2 ^ 100 := by linarith only [hθ1]
  constructor
  · have e : H + L - (θ + Real.arctan Q) = (L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (hl + c)) +
        (Th + Tl - θ) + (c - (Real.arctan hh - hh)) -
        (Real.arctan (hh + hl) - Real.arctan hh - hl) +
        (Real.arctan (hh + hl) - Real.arctan Q) := by linear_combination hs
    rw [e]
    have k1 := abs_add_le ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (hl + c)) +
        (Th + Tl - θ) + (c - (Real.arctan hh - hh)) -
        (Real.arctan (hh + hl) - Real.arctan hh - hl)) (Real.arctan (hh + hl) - Real.arctan Q)
    have k2 := abs_sub ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (hl + c)) +
        (Th + Tl - θ) + (c - (Real.arctan hh - hh))) (Real.arctan (hh + hl) - Real.arctan hh - hl)
    have k3 := abs_add_le ((L - (s2 + r2)) + (r2 - (Tl + r1)) + (r1 - (hl + c)) +
        (Th + Tl - θ)) (c - (Real.arctan hh - hh))
    have k4 := abs_add4 (L - (s2 + r2)) (r2 - (Tl + r1)) (r1 - (hl + c)) (Th + Tl - θ)
    linarith only [k1, k2, k3, k4, e1, e2, e3, hTab, hθt, hc, p1, E2, E3, hB0, hlc, htr, hsr,
      hB3, hx0, hq0, hB, hBp]
  · have := abs_le_of_sub e3
    linarith only [this, hsr, hB3, hB0]

end Mathri.Atan
