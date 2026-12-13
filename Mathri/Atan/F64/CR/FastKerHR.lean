/-
The quotient of the table branch of the binary64 `atan` fast-path core (`Mathri.Atan.a64K2H`), on
real numbers: with `N = n + ℓ` and `D ≈ dh + dl` (within `2^-72`),

    hh = RN(RN(N)/dh),  (pp, pe) ≈ hh·dh,  hl = RN(RN(RN(RN(RN(n - pp) - pe) + ℓ) - RN(hh·dl))/dh)

`dh·hh` is `N` within `2^-52·|N|` (`k2H_q`), `dh·hl` is `N - dh·hh - hh·dl` within
`2^-72·|N| + 2^-48·|ℓ|` (`k2H_res`: the residual is `2^-22·|N|` before its roundings), and
`hh + hl` is `N/D` within `2^-71·|N|` (`k2H_real`).
-/
module

public import Mathri.Atan.F64.CR.FastKerP
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The first quotient: `dh·hh ≈ N`. -/
theorem k2H_q {N N1 dh hh : ℝ} (hdh0 : 1 - 1 / 2 ^ 20 ≤ dh)
    (eN : |N1 - N| ≤ u * |N| + η) (ehh : |dh * hh - N1| ≤ |N1| / 2 ^ 53 + dh / 2 ^ 200)
    (hdh1 : dh ≤ 3) :
    |dh * hh - N| ≤ |N| / 2 ^ 51 + 1 / 2 ^ 195 ∧ |hh| ≤ |N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194 ∧
      |hh| * |dh| ≤ |N| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 195 := by
  replace eN := weaken_η eN
  have hN1 : |N1| ≤ |N| * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eN; linarith only [this]
  have h1 : |dh * hh - N| ≤ |N| / 2 ^ 51 + 1 / 2 ^ 195 := by
    have := abs_sub_le (dh * hh) N1 N
    linarith only [this, eN, ehh, hN1, hdh1, abs_nonneg N]
  have hdhp : 0 < dh := by linarith only [hdh0]
  have h2 : |hh| * |dh| ≤ |N| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 195 := by
    rw [← abs_mul, mul_comm]
    have := abs_le_of_sub h1; linarith only [this, abs_nonneg N]
  rw [abs_of_pos hdhp] at h2
  have h3 : (1 - 1 / 2 ^ 20) * |hh| ≤ |hh| * dh := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hdh0 (abs_nonneg _)
  refine ⟨h1, ?_, by rw [abs_of_pos hdhp]; exact h2⟩
  have : |hh| ≤ (|N| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 195) / (1 - 1 / 2 ^ 20) := by
    rw [le_div_iff₀ (by norm_num)]; linarith only [h2, h3]
  refine this.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [abs_nonneg N]

set_option maxHeartbeats 400000 in
/-- The residual: `dh·hl ≈ N - dh·hh - hh·dl`. -/
theorem k2H_res {n l N dh dl hh pp pe b1 b2 b3 b4 b5 hl : ℝ} (hNd : N = n + l)
    (hdh1 : dh ≤ 3)
    (hdl : |dl| ≤ 1 / 2 ^ 48)
    (q1 : |dh * hh - N| ≤ |N| / 2 ^ 51 + 1 / 2 ^ 195)
    (q2 : |hh| ≤ |N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194)
    (q3 : |hh| * |dh| ≤ |N| * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 195)
    (epp : |hh * dh - pp| ≤ 1 / 2 ^ 23 * (|hh| * |dh|) + 1 / 2 ^ 190)
    (epe : |pe - (hh * dh - pp)| ≤ 1 / 2 ^ 73 * (|hh| * |dh|) + 1 / 2 ^ 190)
    (e1 : |b1 - (n - pp)| ≤ u * |n - pp| + η) (e2 : |b2 - (b1 - pe)| ≤ u * |b1 - pe| + η)
    (e3 : |b3 - (b2 + l)| ≤ u * |b2 + l| + η) (e4 : |b4 - hh * dl| ≤ u * |hh * dl| + η)
    (e5 : |b5 - (b3 - b4)| ≤ u * |b3 - b4| + η) (e6 : |dh * hl - b5| ≤ |b5| / 2 ^ 53 + dh / 2 ^ 200) :
    |dh * hl - (N - dh * hh - hh * dl)| ≤ |N| / 2 ^ 72 + |l| / 2 ^ 48 + 1 / 2 ^ 185 := by
  replace e1 := weaken_η e1; replace e2 := weaken_η e2; replace e3 := weaken_η e3
  replace e4 := weaken_η e4; replace e5 := weaken_η e5
  have hN0 := abs_nonneg N
  have hl0 := abs_nonneg l
  -- `n - pp`
  have s1 : |n - pp| ≤ |N| / 2 ^ 21 + |l| + 1 / 2 ^ 189 := by
    have e : n - pp = -(dh * hh - N) - l + (hh * dh - pp) := by rw [hNd]; ring
    rw [e]
    have k1 := abs_add_le (-(dh * hh - N) - l) (hh * dh - pp)
    have k2 := abs_sub (-(dh * hh - N)) l
    rw [abs_neg] at k2
    linarith only [k1, k2, q1, epp, q3, hN0, hl0]
  -- `n - pp - pe`
  have s2 : |b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp)))| ≤ |N| / 2 ^ 74 + |l| / 2 ^ 53 +
      1 / 2 ^ 199 := by
    have e : b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp))) = b1 - (n - pp) := by
      rw [hNd]; ring
    rw [e]; linarith only [e1, s1, hN0, hl0]
  have s3 : |b1 - pe| ≤ |N| / 2 ^ 50 + |l| * 2 + 1 / 2 ^ 188 := by
    have := abs_le_of_sub s2
    have k1 := abs_sub (N - dh * hh - l) (pe - (hh * dh - pp))
    have k2 := abs_sub (N - dh * hh) l
    have k3 : |N - dh * hh| = |dh * hh - N| := abs_sub_comm _ _
    linarith only [this, k1, k2, k3, q1, epe, q3, hN0, hl0]
  have s4 : |b2 + l| ≤ |N| / 2 ^ 49 + |l| * 4 + 1 / 2 ^ 187 := by
    have := abs_le_of_sub e2
    have k1 := abs_add_le b2 l
    linarith only [this, k1, s3, hN0, hl0]
  have s5 : |b3| ≤ |N| / 2 ^ 48 + |l| * 5 + 1 / 2 ^ 186 := by
    have := abs_le_of_sub e3; linarith only [this, s4, hN0, hl0]
  have s6 : |hh * dl| ≤ (|N| * (1 + 1 / 2 ^ 18) + 1 / 2 ^ 194) * (1 / 2 ^ 48) := pm q2 hdl
  have s7 : |b4| ≤ |N| / 2 ^ 47 + 1 / 2 ^ 199 := by
    have := abs_le_of_sub e4; linarith only [this, s6, hN0, hl0]
  have s8 : |b3 - b4| ≤ |N| / 2 ^ 46 + |l| * 5 + 1 / 2 ^ 185 :=
    (abs_sub _ _).trans (by linarith only [s5, s7, hN0, hl0])
  have s9 : |b5| ≤ |N| / 2 ^ 45 + |l| * 6 + 1 / 2 ^ 184 := by
    have := abs_le_of_sub e5; linarith only [this, s8, hN0, hl0]
  -- the sum
  have e : dh * hl - (N - dh * hh - hh * dl) = (dh * hl - b5) + (b5 - (b3 - b4)) +
      (b3 - (b2 + l)) + (b2 - (b1 - pe)) + (b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp)))) -
      (pe - (hh * dh - pp)) - (b4 - hh * dl) := by ring
  rw [e]
  have k1 := abs_sub ((dh * hl - b5) + (b5 - (b3 - b4)) + (b3 - (b2 + l)) + (b2 - (b1 - pe)) +
    (b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp)))) - (pe - (hh * dh - pp))) (b4 - hh * dl)
  have k2 := abs_sub ((dh * hl - b5) + (b5 - (b3 - b4)) + (b3 - (b2 + l)) + (b2 - (b1 - pe)) +
    (b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp))))) (pe - (hh * dh - pp))
  have k3 := abs_add_le ((dh * hl - b5) + (b5 - (b3 - b4)) + (b3 - (b2 + l)) + (b2 - (b1 - pe)))
    (b1 - pe - (N - dh * hh - l - (pe - (hh * dh - pp))))
  have k4 := abs_add_le ((dh * hl - b5) + (b5 - (b3 - b4)) + (b3 - (b2 + l))) (b2 - (b1 - pe))
  have k5 := abs_add_le ((dh * hl - b5) + (b5 - (b3 - b4))) (b3 - (b2 + l))
  have k6 := abs_add_le (dh * hl - b5) (b5 - (b3 - b4))
  linarith only [k1, k2, k3, k4, k5, k6, e6, e5, e4, e3, e2, s2, epe, q3, s9, s8, s6, s4, s3,
    hdh1, hN0, hl0]

/-- From `c·X ≤ B`, `c ≥ 1 - 2^-20` and `B ≤ T·(1 - 2^-20)`: `X ≤ T`. -/
private theorem k2H_div {X B T c : ℝ} (hX : 0 ≤ X) (hc : 1 - 1 / 2 ^ 20 ≤ c) (h : c * X ≤ B)
    (hB : B ≤ T * (1 - 1 / 2 ^ 20)) : X ≤ T := by
  have h2 : (1 - 1 / 2 ^ 20) * X ≤ c * X := mul_le_mul_of_nonneg_right hc hX
  by_contra hc'
  push Not at hc'
  have := mul_lt_mul_of_pos_left hc' (show (0 : ℝ) < 1 - 1 / 2 ^ 20 by norm_num)
  linarith only [this, h2, h, hB]

/-- **The quotient** `hh + hl ≈ Q = N/D`, from `dh·hh ≈ N` and the residual. -/
theorem k2H_real {N D Q dh dl hh hl R : ℝ} (hQ : Q * D = N) (hD1 : 1 ≤ D)
    (hdh0 : 1 - 1 / 2 ^ 20 ≤ dh) (hdl : |dl| ≤ 21 / 2 ^ 54)
    (hD : |dh + dl - D| ≤ 1 / 2 ^ 72)
    (q1 : |dh * hh - N| ≤ |N| / 2 ^ 51 + 1 / 2 ^ 195)
    (hres : |dh * hl - (N - dh * hh - hh * dl)| ≤ R) :
    |Q| ≤ |N| ∧ |hh - Q| ≤ |N| * (30 / 2 ^ 54) + 1 / 2 ^ 194 ∧
      |hh + hl - Q| ≤ (|N| / 2 ^ 72 + |N| / 2 ^ 90 + R) * (1 + 1 / 2 ^ 19) + 1 / 2 ^ 190 := by
  have hN0 := abs_nonneg N
  have hdhp : 0 < dh := by linarith only [hdh0]
  have hQb : |Q| ≤ |N| := by
    rw [← hQ, abs_mul, abs_of_pos (by linarith only [hD1] : (0 : ℝ) < D)]
    have := mul_le_mul_of_nonneg_left hD1 (abs_nonneg Q); linarith only [this]
  -- `dh·(hh - Q) = (dh·hh - N) + Q·(dl + ε)`, `ε = D - dh - dl`
  have hQd : |Q * (D - dh)| ≤ |N| * (21 / 2 ^ 54 + 1 / 2 ^ 72) := by
    refine pm hQb ?_
    rw [show D - dh = -(dh + dl - D) + dl by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith only [hD, hdl])
  have e1 : dh * (hh - Q) = (dh * hh - N) + Q * (D - dh) := by rw [← hQ]; ring
  have h1 : dh * |hh - Q| ≤ |N| / 2 ^ 51 + 1 / 2 ^ 195 + |N| * (21 / 2 ^ 54 + 1 / 2 ^ 72) := by
    rw [← abs_of_pos hdhp, ← abs_mul, e1]
    exact (abs_add_le _ _).trans (by linarith only [q1, hQd])
  have hhq : |hh - Q| ≤ |N| * (30 / 2 ^ 54) + 1 / 2 ^ 194 :=
    k2H_div (abs_nonneg _) hdh0 h1 (by linarith only [hN0])
  refine ⟨hQb, hhq, ?_⟩
  -- `dh·(hh + hl - Q) = dl·(Q - hh) + Q·ε + (residual)`
  have e2 : dh * (hh + hl - Q) = dl * (Q - hh) + Q * (D - dh - dl) +
      (dh * hl - (N - dh * hh - hh * dl)) := by rw [← hQ]; ring
  have t1 : |dl * (Q - hh)| ≤ 21 / 2 ^ 54 * (|N| * (30 / 2 ^ 54) + 1 / 2 ^ 194) :=
    pm hdl (by rw [abs_sub_comm]; exact hhq)
  have t2 : |Q * (D - dh - dl)| ≤ |N| * (1 / 2 ^ 72) :=
    pm hQb (by rw [show D - dh - dl = -(dh + dl - D) by ring, abs_neg]; exact hD)
  have h3 : dh * |hh + hl - Q| ≤ 21 / 2 ^ 54 * (|N| * (30 / 2 ^ 54) + 1 / 2 ^ 194) +
      |N| * (1 / 2 ^ 72) + R := by
    rw [← abs_of_pos hdhp, ← abs_mul, e2]
    have k1 := abs_add_le (dl * (Q - hh) + Q * (D - dh - dl)) (dh * hl - (N - dh * hh - hh * dl))
    have k2 := abs_add_le (dl * (Q - hh)) (Q * (D - dh - dl))
    linarith only [k1, k2, t1, t2, hres]
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) hres
  exact k2H_div (abs_nonneg _) hdh0 h3 (by linarith only [hN0, hR0])

end Mathri.Atan
