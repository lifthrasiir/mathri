/-
The middle fast path of the binary64 `sinh_in` (`shMidInK`, `1/16 ≤ a < 26`): the pair `(s, l)` of
`mathri_sinh_cr`'s middle path, within `3·2^-64·(A + B)` of `A - B = sinh a`
(`Mathri.Sinh.shMidCR_real`), with the test of `Mathri.Sinh.zStepW` and the same width
`RN(P·2^-61)`, `P ≈ A`; from `4^X ≥ 9/8`, `A - B ≥ A/9`.
-/
module

public import Mathri.Sinh.F64.IN.Near
public import Mathri.Sinh.F64.CR.SinhFastFn
public import Mathri.Sinh.F64.SinhKernel
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Exp2.F64.CR.Fast
import Mathri.Sinh.F64.CR.SinhFastMid

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The middle path of `sinh_in`, `1/16 ≤ a < 26`: the pair of `cr` and the test with the width
`RN(P·2^-61)`. -/
noncomputable def shMidInK (ker : Ker64) (a : Binary64) : Binary64 :=
  let rp := ker a
  let rn := ker (-a)
  let qp := scaleF (d64 wHalf64) rp.2.2
  let qn := scaleF (d64 wHalf64) rn.2.2
  let P := rp.1 * qp
  let N := rn.1 * qn
  let s := P - N
  zStepW (P * d64 wE61) s (P - s - N + (rp.2.1 * qp - rn.2.1 * qn))

/-- **The middle path of `sinh_in`**, for `0 ≤ X ≤ 38` with `4^X ≥ 9/8`: not finite, or a strict
truncation of `2^X/2 - 2^-X/2`. -/
theorem shMidInK_spec {ker : Ker64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK X (ker a)) (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 38) (hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    ¬ Fin64 (shMidInK ker a) ∨ TruncOK (shMidInK ker a) ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  unfold shMidInK
  simp only
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  have hAB : (2 : ℝ) ^ X / 2 * ((2 : ℝ) ^ (-X) / 2) = 1 / 4 := by
    have := two_rpow_mul_neg X; field_simp; linarith only [this]
  have h4A : 4 * ((2 : ℝ) ^ X / 2) * ((2 : ℝ) ^ X / 2) = (2 : ℝ) ^ X * 2 ^ X := by ring
  set A := (2 : ℝ) ^ X / 2 with hAd
  set B := (2 : ℝ) ^ (-X) / 2 with hBd
  have hA1 : 1 / 2 ≤ A := by have := two_rpow_ge_one hX0; rw [hAd]; linarith only [this]
  have hA2 : A ≤ 2 ^ 37 := by
    have c1 : (2 : ℝ) ^ X ≤ 2 ^ (38 : ℤ) := two_rpow_zpow (by push_cast; exact hX1)
    have c2 : (2 : ℝ) ^ (38 : ℤ) = 2 ^ 38 := by norm_num
    rw [hAd]; linarith only [c1, c2]
  have hB0 : 0 < B := by rw [hBd]; have := Mathri.Real.two_rpow_pos (-X); linarith only [this]
  have hB1 : B ≤ 1 / 2 := by
    have c1 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c1
    rw [hBd]; linarith only [c1]
  -- `8·A ≥ 9·B`
  have h98 : 9 * B ≤ 8 * A := by
    have c : 9 * B * A ≤ 8 * A * A := by linarith only [hAB, h4A, hX2]
    exact le_of_mul_le_mul_right c (by linarith only [hA1])
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 1 / 4 ≤ val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hNP : val N ≤ val P := by linarith only [hP'.1, hf'.2, hN'.2, hg'.1, h98, hB0]
  have hPb : val P ≤ 2 ^ 39 := by linarith only [hP'.2, hf'.1, hA2]
  have hNb : val N ≤ 1 := by linarith only [hN'.2, hg'.1, hB1]
  have h1000 : (2 : ℝ) ^ 39 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 39 = 2 ^ (39 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, -⟩ := F64.rn_sub fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos (by linarith only [hP0])]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb)
    (by norm_num)
  obtain ⟨fe, ve⟩ := shErr_spec fP fN fs (sub_val fs) hN0.le hNP hP0 (hPb.trans h1000)
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := F64.rn_sub fF fG bF bG (by norm_num)
  have bE : |val (P - (P - N) - N)| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P - val N - val (P - N) = -(val (P - N) - (val P - val N)) by ring, abs_neg]
    have : |val P - val N| ≤ 2 ^ 40 := by
      rw [abs_of_nonneg (by linarith only [hNP])]; linarith only [hPb, hN0]
    linarith
  obtain ⟨fl, el, -⟩ := rn_add fe fh bE ah (by norm_num)
  obtain ⟨key, kl⟩ := shMidCR_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  -- the width `RN(P·2^-61)`, from `P ≥ A·(1 - 2^-11)` and `A + B ≤ 17/9·A`
  obtain ⟨fE, vE⟩ := wE61_spec
  have fe : Fin64 (P * d64 wE61) := mul_fin fP fE (le_2_1023' (by
    rw [vE, abs_mul, abs_of_pos (by linarith only [hP0] : (0 : ℝ) < val P)]; norm_num
    linarith only [hPb]))
  have ee : |val (P * d64 wE61) - val P * (1 / 2 ^ 61)| ≤ u * |val P * (1 / 2 ^ 61)| + η := by
    rw [mul_val fe, vE]; exact roundAt_err _
  have hP61 : 0 ≤ val P * (1 / 2 ^ 61) := mul_nonneg (by linarith only [hP0]) (by norm_num)
  rw [abs_of_nonneg hP61] at ee
  obtain ⟨ve1, ve2⟩ := abs_le.1 ee
  have hu := u_val
  have hη := η_le
  have hs9 : A / 9 ≤ A - B := by linarith only [h98]
  have hsp : 0 < A - B := by linarith only [hs9, hA1]
  have hsa : |A - B| = A - B := abs_of_pos hsp
  refine zStepW_ok fs fl fe (s := A - B) (B := 3 * (A + B) / 2 ^ 64) ?_ ?_ key ?_ ?_ ?_
  · rw [hsa]; linarith only [h98, hA1, hB0]
  · rw [abs_of_pos (by linarith only [ve1, hP0, hη, hu])]
    linarith only [ve1, hP'.1, hf'.2, h98, hA1, hB0, hη, hu]
  · rw [hsa]; linarith only [kl, h98, hA1, hB0]
  · rw [hsa]; linarith only [hs9, hA1]
  · rw [hsa]; linarith only [hA2, hB0]

end Mathri.Sinh
