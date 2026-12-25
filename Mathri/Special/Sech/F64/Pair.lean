/-
`cosh a` and `sinh a` as pairs `s + l` before their last addition (`Mathri.Special.Sech.chPairK`,
`shPairK`), for `a = X·log 2`, `X ≤ 38`: within `2^-59` relatively (`cosh`) and `9·2^-59` (`sinh`,
`a ≥ 1/8`), `l` below `2^-6·s` (`chPairK_spec`, `shPairK_spec`), from the rounding errors that
`cosh_p0` and `sinh_p0` were proved with (`Mathri.Sinh.chMid_real`, `shMid_real`). And the quotients
of such pairs, which are faithful (`pair_quot`).
-/
module

public import Mathri.Special.Sech.F64.Quot
public import Mathri.Sinh.F64.Kernel
public import Mathri.Sinh.F64.SinhKernel
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Sech

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sinh FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the quotients need of a pair for `v`: `s + l` within `ε·v` of `v`, `l` small. -/
def PairOK (p : Binary64 × Binary64) (v ε : ℝ) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2 ∧ |val p.1 + val p.2 - v| ≤ v * ε ∧ |val p.1 - v| ≤ v / 2 ^ 6

/-- **`cosh`'s pair**, around any kernel, for `0 ≤ X ≤ 38`. -/
theorem chPairK_spec {ker : Ker64} {a : Binary64} {X : ℝ} (hp : E64KerOK X (ker a))
    (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38) :
    PairOK (chPairK ker a) ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2) (1 / 2 ^ 59) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  simp only [chPairK, PairOK]
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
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
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 0 < val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hPb : val P ≤ 2 ^ 39 := by linarith only [hP'.2, hf'.1, hA2]
  have hNb : val N ≤ 1 := by linarith only [hN'.2, hg'.1, hB1]
  have h1000 : (2 : ℝ) ^ 39 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (2 : ℝ) ^ 39 = 2 ^ (39 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fs, es, -⟩ := rn_add fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos hP0]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb) (by norm_num)
  obtain ⟨fe, ve⟩ := chErr_spec fP fN fs (add_val fs) hP0.le hN0.le (hPb.trans h1000)
    (hNb.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := rn_add fF fG bF bG (by norm_num)
  have bPN : |val P + val N| ≤ 2 ^ 40 := by
    rw [abs_of_pos (by linarith only [hP0, hN0])]; linarith only [hPb, hNb]
  have bE : |val (chErr P N (P + N))| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P + val N - val (P + N) = -(val (P + N) - (val P + val N)) by ring, abs_neg]
    linarith
  obtain ⟨fl, el, -⟩ := rn_add fe fh bE ah (by norm_num)
  have key := chMid_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  refine ⟨fs, fl, by rw [mul_one_div]; exact key, ?_⟩
  have es' := weaken_η es
  rw [abs_of_pos (show 0 < val P + val N by linarith only [hP0, hN0])] at es'
  obtain ⟨s1, s2⟩ := abs_le.1 es'
  norm_num at *
  rw [abs_le]; constructor <;>
    linarith only [s1, s2, hP'.1, hP'.2, hN'.1, hN'.2, hf'.1, hf'.2, hg'.1, hg'.2, hA1, hB0]

/-- **`sinh`'s pair**, around any kernel, for `0 ≤ X ≤ 38` with `4^X ≥ 5/4`; and
`A + B ≤ 9·(A - B)`, `A - B ≥ 1/20`. -/
theorem shPairK_spec {ker : Ker64} {a : Binary64} {X : ℝ} (hp : E64KerOK X (ker a))
    (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38)
    (hX2 : 5 / 4 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    PairOK (shPairK ker a) ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) (9 / 2 ^ 59) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  simp only [shPairK, PairOK]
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
  have h45 : 5 * B ≤ 4 * A := by
    have c : 5 * B * A ≤ 4 * A * A := by linarith only [hAB, h4A, hX2]
    exact le_of_mul_le_mul_right c (by linarith only [hA1])
  have hP' := abs_le.1 hP
  have hN' := abs_le.1 hN
  have hf' := abs_le.1 hf
  have hg' := abs_le.1 hg
  have hP0 : 1 / 4 ≤ val P := by linarith only [hP'.1, hf'.2, hA1]
  have hN0 : 0 < val N := by linarith only [hN'.1, hg'.2, hB0]
  have hNP : val N ≤ val P := by linarith only [hP'.1, hf'.2, hN'.2, hg'.1, h45, hB0]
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
  have bPN : |val P - val N| ≤ 2 ^ 40 := by
    rw [abs_of_nonneg (by linarith only [hNP])]; linarith only [hPb, hN0]
  have bE : |val (P - (P - N) - N)| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P - val N - val (P - N) = -(val (P - N) - (val P - val N)) by ring, abs_neg]
    linarith
  obtain ⟨fl, el, -⟩ := rn_add fe fh bE ah (by norm_num)
  have key := shMid_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  refine ⟨fs, fl, key.trans ?_, ?_⟩
  · norm_num; linarith only [h45, hB0]
  have es' := weaken_η es
  rw [abs_of_nonneg (show 0 ≤ val P - val N by linarith only [hNP])] at es'
  obtain ⟨s1, s2⟩ := abs_le.1 es'
  norm_num at *
  rw [abs_le]; constructor <;>
    linarith only [s1, s2, hP'.1, hP'.2, hN'.1, hN'.2, hf'.1, hf'.2, hg'.1, hg'.2, hA1, hB0, h45]

/-! ## The quotients -/

/-- A pair for `v`, renormalized. -/
theorem norm_ok {p : Binary64 × Binary64} {v : ℝ} (h : PairOK p v (9 / 2 ^ 59)) (hv0 : 1 / 2 ^ 10 ≤ v)
    (hv1 : v ≤ 2 ^ 40) :
    Fin64 (f2sF p).1 ∧ Fin64 (f2sF p).2 ∧ |val (f2sF p).1 + val (f2sF p).2 - v| ≤ v * (9 / 2 ^ 59) ∧
      |val (f2sF p).2| ≤ val (f2sF p).1 / 2 ^ 52 ∧ v * (1 - 1 / 2 ^ 50) ≤ val (f2sF p).1 ∧
      val (f2sF p).1 ≤ v * (1 + 1 / 2 ^ 50) := by
  obtain ⟨s, l⟩ := p
  obtain ⟨fs, fl, hsum, hs⟩ := h
  simp only at fs fl hsum hs
  have hv : 0 < v := lt_of_lt_of_le (by norm_num) hv0
  obtain ⟨a1, a2⟩ := abs_le.1 hsum
  obtain ⟨b1, b2⟩ := abs_le.1 hs
  have hs0 : 0 < val s := by norm_num at *; linarith only [b1, hv]
  obtain ⟨f1, f2, h1, h2⟩ := f2sF_spec fs fl
    (by rw [abs_of_pos hs0]; norm_num at *; linarith only [b2, hv1])
    (by rw [abs_of_pos hs0, abs_le]; norm_num at *; constructor <;> linarith only [a1, a2, b1, b2, hv])
  rw [← h1] at hsum a1 a2
  obtain ⟨c1, c2⟩ := abs_le.1 h2
  have hS : 0 < val (f2sF (s, l)).1 := by
    by_contra hc
    rw [abs_of_nonpos (not_lt.1 hc)] at c1 c2
    norm_num at *; linarith only [a1, c1, c2, hc, hv]
  rw [abs_of_pos hS] at h2 c1 c2
  refine ⟨f1, f2, hsum, h2, ?_, ?_⟩ <;> norm_num at * <;> linarith only [a1, a2, c1, c2, hv, hS]

/-- A quotient of approximations: `N/D` for `N` within `ε` of `n`, `D` within `ε` of `d`. -/
private theorem ratio_real {N D n d : ℝ} (hn : 0 < n) (hd : 0 < d) (hN : |N - n| ≤ n * (1 / 2 ^ 59))
    (hD : |D - d| ≤ d * (9 / 2 ^ 59)) : |N / D - n / d| ≤ n / d / 2 ^ 55 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hD
  have hD1 : d * (1 - 1 / 2 ^ 55) ≤ D := by norm_num at *; linarith only [a1, hd]
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos hd (by norm_num)) hD1
  have e : N / D - n / d = ((N - n) * d - n * (D - d)) / (D * d) := by field_simp; ring
  rw [e, abs_div, abs_of_pos (mul_pos hD0 hd), div_le_iff₀ (mul_pos hD0 hd)]
  have b1 : |(N - n) * d| ≤ n * (1 / 2 ^ 59) * d := by
    rw [abs_mul, abs_of_pos hd]; exact mul_le_mul_of_nonneg_right hN hd.le
  have b2 : |n * (D - d)| ≤ n * (d * (9 / 2 ^ 59)) := by
    rw [abs_mul, abs_of_pos hn]; exact mul_le_mul_of_nonneg_left hD hn.le
  refine (abs_sub _ _).trans ?_
  have e2 : n / d / 2 ^ 55 * (D * d) = n * D / 2 ^ 55 := by field_simp
  rw [e2]
  have h3 := mul_le_mul_of_nonneg_left hD1 hn.le
  have h0 := mul_pos hn hd
  norm_num at *; linarith only [b1, b2, h3, h0]

/-- **A quotient of two pairs is faithful**: `(N + Nl)/(S + Sl)` for `n/d`. -/
theorem pair_quot {N Nl S Sl : Binary64} {n d : ℝ} (fN : Fin64 N) (fNl : Fin64 Nl) (fS : Fin64 S)
    (fSl : Fin64 Sl) (hn1 : 3 / 4 ≤ n) (hn2 : n ≤ 2 ^ 40) (hd1 : 1 / 2 ^ 10 ≤ d) (hd2 : d ≤ 2 ^ 40)
    (hN : |val N + val Nl - n| ≤ n * (1 / 2 ^ 59)) (hNl : |val Nl| ≤ val N / 2 ^ 52)
    (hN1 : n * (1 - 1 / 2 ^ 50) ≤ val N) (hN2 : val N ≤ n * (1 + 1 / 2 ^ 50))
    (hS : |val S + val Sl - d| ≤ d * (9 / 2 ^ 59)) (hSl : |val Sl| ≤ val S / 2 ^ 52)
    (hS1 : d * (1 - 1 / 2 ^ 50) ≤ val S) (hS2 : val S ≤ d * (1 + 1 / 2 ^ 50)) :
    Fin64 (quotF N Nl S Sl (d64 0)) ∧ |val (quotF N Nl S Sl (d64 0)) - n / d| ≤ ulp (n / d) := by
  have hn : 0 < n := by linarith only [hn1]
  have hd : 0 < d := lt_of_lt_of_le (by norm_num) hd1
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at v0
  have hS0 : 1 / 2 ^ 11 ≤ val S := by norm_num at *; linarith only [hS1, hd1]
  have hS0' : 0 < val S := lt_of_lt_of_le (by norm_num) hS0
  have hN0 : 1 / 2 ≤ val N := by norm_num at *; linarith only [hN1, hn1]
  have hN3 : val N ≤ 2 ^ 41 := by norm_num at *; linarith only [hN2, hn2]
  have hQ : val N / val S ≤ 2 ^ 51 * 2 := by
    rw [div_le_iff₀ hS0']; norm_num at *; linarith only [hN3, hS0]
  refine quotF_spec fN fNl fS fSl f0 hN0 (hN3.trans (by norm_num)) (le_trans (by norm_num) hS0)
    (by norm_num at *; linarith only [hS2, hd2]) (hQ.trans (by norm_num)) hNl hSl
    (by rw [v0, abs_zero]; exact div_nonneg (div_nonneg (by linarith only [hN0]) hS0'.le) (by norm_num))
    (div_pos hn hd) ?_
  rw [v0, add_zero]
  exact ratio_real hn hd hN hS

end Mathri.Special.Sech
