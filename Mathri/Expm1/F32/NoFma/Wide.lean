/-
The kernel in binary64 arithmetic of the binary32 `expm1`, `exp2m1` and `exp10m1`
(`Mathri.Expm1.F32.Wide`) without FMA: products and sums in place of the fused operations,

    y = (t - 1) + (t·r)·(c1 + r·(c2 + r·c3))

within the same `2^-36·|b^x - 1|` (`wide_fin`).

* `wideN_poly`: the polynomial with its roundings;
* `wideN_red`: the reduction in one step, `r = x - n·H`: only the product rounds at its scale.
-/
module

public import Mathri.Expm1.F32.Wide
import Mathri.Exp.F64.CR.Quick
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `c1 + r·(c2 + r·c3)`. -/
def widePNF (c1 c2 c3 : Nat) (r : Binary64) : Binary64 :=
  d64 c1 + r * (d64 c2 + r * d64 c3)

/-- The end of the kernel, from the shifted argument `s` and the reduced one `r`. -/
def wideNF (T : List (BitVec 64)) (c1 c2 c3 : Nat) (s r : Binary64) : Binary64 :=
  let t := quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  (t - d64 wOne64) + t * r * widePNF c1 c2 c3 r

/-- The same as a program, on `[v, r, …]`, `v` the word of `s`. -/
def wideNIR (T : List (BitVec 64)) (c1 c2 c3 : Nat) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- [t, i, v, r, …]
  tab1IR T (.note (.rem "\n(t - 1) + t*r*P(r), P(r) = (b^r - 1)/r of degree 2") <|
    .add64 (.sub64 (v# 0) (.f64 wOne64)) (.mul64 (.mul64 (v# 0) (v# 3))
    (.add64 (.f64 c1) (.mul64 (v# 3) (.add64 (.f64 c2) (.mul64 (v# 3) (.f64 c3)))))))

/-- The polynomial with its roundings. -/
theorem wideN_poly {r : Binary64} {w1 w2 w3 : Nat} {c1 c2 c3 : ℝ} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 1000) (f1 : Fin64 (d64 w1) ∧ val (d64 w1) = c1)
    (f2 : Fin64 (d64 w2) ∧ val (d64 w2) = c2) (f3 : Fin64 (d64 w3) ∧ val (d64 w3) = c3)
    (h1 : |c1| ≤ 24 / 10) (h2 : |c2| ≤ 27 / 10) (h3 : |c3| ≤ 21 / 10) :
    Fin64 (widePNF w1 w2 w3 r) ∧
      |val (widePNF w1 w2 w3 r) - (c1 + c2 * val r + c3 * val r ^ 2)| ≤ 1 / 2 ^ 50 ∧
      |val (widePNF w1 w2 w3 r)| ≤ 25 / 10 := by
  obtain ⟨f1, v1⟩ := f1
  obtain ⟨f2, v2⟩ := f2
  obtain ⟨f3, v3⟩ := f3
  have b1 := v1.symm ▸ h1
  have b2 := v2.symm ▸ h2
  have b3 := v3.symm ▸ h3
  have hη := η_le
  unfold widePNF
  obtain ⟨g3, e3, -⟩ := rn_mul fr f3 hr b3 (by norm_num)
  have m3 := pm hr b3
  have a3 : |val (r * d64 w3)| ≤ 1 / 100 := by
    have := abs_le_of_sub e3; rw [u_val] at this; linarith only [this, m3, hη]
  obtain ⟨g2, e2, -⟩ := rn_add f2 g3 b2 a3 (by norm_num)
  have m2 := (abs_add_le _ _).trans (add_le_add b2 a3)
  have a2 : |val (d64 w2 + r * d64 w3)| ≤ 28 / 10 := by
    have := abs_le_of_sub e2; rw [u_val] at this; linarith only [this, m2, hη]
  obtain ⟨g1, e1, -⟩ := rn_mul fr g2 hr a2 (by norm_num)
  have m1 := pm hr a2
  have a1 : |val (r * (d64 w2 + r * d64 w3))| ≤ 1 / 100 := by
    have := abs_le_of_sub e1; rw [u_val] at this; linarith only [this, m1, hη]
  obtain ⟨g0, e0, -⟩ := rn_add f1 g1 b1 a1 (by norm_num)
  have m0 := (abs_add_le _ _).trans (add_le_add b1 a1)
  refine ⟨g0, ?_, by have := abs_le_of_sub e0; rw [u_val] at this; linarith only [this, m0, hη]⟩
  rw [u_val] at e3 e2 e1 e0
  rw [v3] at e3 m3
  rw [v2] at e2 m2
  rw [v1] at e0 m0
  set p3 := r * d64 w3
  set p2 := d64 w2 + p3
  set p1 := r * p2
  have n2 : |val r * (val p2 - (c2 + val r * c3))| ≤ 1 / 1000 * (4 / 2 ^ 53) := by
    refine pm hr ?_
    rw [show val p2 - (c2 + val r * c3) = (val p2 - (c2 + val p3)) + (val p3 - val r * c3) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e2, e3, m2, m3, hη]
  rw [show val (d64 w1 + p1) - (c1 + c2 * val r + c3 * val r ^ 2) = (val (d64 w1 + p1) - (c1 + val p1)) +
    (val p1 - val r * val p2) + val r * (val p2 - (c2 + val r * c3)) by ring]
  have t1 := abs_add_le ((val (d64 w1 + p1) - (c1 + val p1)) + (val p1 - val r * val p2))
    (val r * (val p2 - (c2 + val r * c3)))
  have t2 := abs_add_le (val (d64 w1 + p1) - (c1 + val p1)) (val p1 - val r * val p2)
  linarith only [t1, t2, e0, e1, m0, m1, n2, hη]

/-- **The reduction in one step**, `H` within `δ·Λ` of `Λ`, `k = n`. -/
theorem wideN_red {X k H : Binary64} {n : ℤ} {Λ δ ρ : ℝ} (fX : Fin64 X) (fk : Fin64 k)
    (vk : val k = n) (fH : Fin64 H) (hX : |val X| ≤ 200) (hΛ : 0 < Λ) (hδ : δ ≤ 1 / 2 ^ 53)
    (hH : |val H - Λ| ≤ δ * Λ) (hz : |val X - n * Λ| ≤ ρ) (hρ : ρ ≤ 1 / 1000) :
    Fin64 (X - k * H) ∧ (n = 0 → val (X - k * H) = val X) ∧
      |val (X - k * H) - (val X - n * Λ)| ≤
        (1 / 2 ^ 53 * (1 + 1 / 1000) + δ) * (|val X| + ρ) + 1001 / 1000 / 2 ^ 53 * ρ + 1 / 2 ^ 198 := by
  have hη := η_le
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hz
  have hδ0 : 0 ≤ δ := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) hΛ
    linarith only [(abs_nonneg _).trans hH, this]
  have hx0 := abs_nonneg (val X)
  have hnΛ : |(n : ℝ) * Λ| ≤ |val X| + ρ := by
    have := abs_le_of_sub (y := val X) (x := n * Λ) (a := ρ) (by rw [abs_sub_comm]; exact hz)
    exact this
  have hd : |(n : ℝ) * (val H - Λ)| ≤ δ * (|val X| + ρ) := by
    rw [abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hH (abs_nonneg (n : ℝ))
    have h2 : |(n : ℝ)| * (δ * Λ) = δ * |(n : ℝ) * Λ| := by rw [abs_mul, abs_of_pos hΛ]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hnΛ hδ0)
  have hS : δ * (|val X| + ρ) ≤ 1 / 2 ^ 53 * (|val X| + ρ) :=
    mul_le_mul_of_nonneg_right hδ (by linarith only [hx0, hρ0])
  have hnH : |val k * val H| ≤ (1 + 1 / 2 ^ 53) * (|val X| + ρ) := by
    rw [vk, show (n : ℝ) * val H = n * Λ + n * (val H - Λ) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [hnΛ, hd, hS]
  have h200 : (1000 : ℝ) ≤ 2 ^ (1023 : ℤ) := (by norm_num : (1000 : ℝ) ≤ 2 ^ (10 : ℤ)).trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have fp : Fin64 (k * H) := mul_fin fk fH (hnH.trans (by linarith only [h200, hX, hρ]))
  have ep := roundAt_err (val k * val H)
  rw [← mul_val fp, u_val] at ep
  have hpa := abs_le_of_sub ep
  have fr : Fin64 (X - k * H) := sub_fin fX fp (by
    refine (abs_sub _ _).trans ?_
    linarith only [h200, hX, hρ, hpa, hnH, hη])
  refine ⟨fr, fun h0 => ?_, ?_⟩
  · have v0 : val (k * H) = 0 := by
      have h1 : val k * val H = 0 := by rw [vk, h0]; simp
      rw [mul_exact fp (by rw [h1]; exact ⟨0, 0, by simp, by norm_num, by norm_num⟩), h1]
    rw [sub_exact fr (by rw [v0, sub_zero]; exact onGrid_val fX), v0, sub_zero]
  · have er := roundAt_err (val X - val (k * H))
    rw [← sub_val fr, u_val] at er
    have h1 : val X - val (k * H) - (val X - n * Λ) =
        -(val (k * H) - val k * val H) - n * (val H - Λ) := by rw [vk]; ring
    have h2 : |val X - val (k * H) - (val X - n * Λ)| ≤
        (1 / 2 ^ 53 * (1 + 1 / 2000) + δ) * (|val X| + ρ) + 1 / 2 ^ 200 := by
      rw [h1]
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith only [ep, hnH, hd, hη, hx0, hρ0]
    have h3 := abs_le_of_sub h2
    have h4 := abs_sub_le (val (X - k * H)) (val X - val (k * H)) (val X - n * Λ)
    linarith only [er, h2, h3, h4, hz, hη, hS, hx0, hρ0]

end Mathri.Expm1
