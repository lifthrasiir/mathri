/-
The middle fast path of the correctly rounded binary64 `sinh` (`Mathri.Sinh.shMidCRF`): the pair
`(s, l)` of `p0`'s middle path is within `3·2^-64·(A + B)` of `A - B = 2^X/2 - 2^-X/2`
(`shMidCR_real`, a finer count than `Mathri.Sinh.shMid_real`: the kernel's `44·2^-69`, and `u`
times `|f|`, `|g|`, `|F - G|` and `|e + h|`, each about `2^-12·(A + B)`) with
`|l| ≤ (2^-12 + 2^-20)·(A + B)`. The error follows `A + B`, not `A - B`, so the width of Ziv's test
is `e = RN(P·2^-61)`, `P ≈ A`: from `a ≥ 1/16`, `4^X = e^(2a) ≥ 9/8`, so `A + B ≤ 17/9·A`, and
the error with the roundings of `l ± e` stays below `0.8·e` (`Mathri.Sinh.ziv_e`): the test passes
only on `RN(A - B)` (`shMidCR_spec`). Relative to `A - B`, the width is `2^-61/(1 - e^(-2a))`:
`2^-57.9` at `a = 1/16`, `2^-60.8` at `a = 1`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.SinhFastFn
import Mathri.Sinh.F64.CR.Ziv
public import Mathri.Sinh.F64.SinhKernel
import Mathri.Exp2.F64.CR.Fast

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The rounding errors of the middle path, on real numbers: `s + l` within `3·(A + B)·2^-64` of
`A - B`, and `|l| ≤ (2^-12 + 2^-20)·(A + B)`. -/
theorem shMidCR_real {A B P N f g F G s e h l : ℝ} (h1 : 1 / 2 ≤ A + B)
    (hP : |P + f - A| ≤ 44 / 2 ^ 69 * A) (hf : |f| ≤ A / 2 ^ 12)
    (hF : |F - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200)
    (hN : |N + g - B| ≤ 44 / 2 ^ 69 * B) (hg : |g| ≤ B / 2 ^ 12)
    (hG : |G - g| ≤ 1 / 9007199254740992 * |g| + 1 / 2 ^ 200)
    (hs : |s - (P - N)| ≤ 1 / 9007199254740992 * |P - N| + 1 / 2 ^ 200) (he : e = P - N - s)
    (hh : |h - (F - G)| ≤ 1 / 9007199254740992 * |F - G| + 1 / 2 ^ 200)
    (hl : |l - (e + h)| ≤ 1 / 9007199254740992 * |e + h| + 1 / 2 ^ 200) :
    |s + l - (A - B)| ≤ 3 * (A + B) / 2 ^ 64 ∧ |l| ≤ (A + B) * (1 / 2 ^ 12 + 1 / 2 ^ 20) := by
  have hA0 : 0 ≤ A := by have := abs_nonneg f; linarith only [hf, this]
  have hB0 : 0 ≤ B := by have := abs_nonneg g; linarith only [hg, this]
  have bP : |P - N| ≤ 2 * (A + B) := by
    have := abs_le.1 hP; have := abs_le.1 hN; have := abs_le.1 hf; have := abs_le.1 hg
    rw [abs_le]; constructor <;> linarith
  have bE : |e| ≤ 1 / 2 ^ 52 * (A + B) + 1 / 2 ^ 200 := by
    rw [he, show P - N - s = -(s - (P - N)) by ring, abs_neg]; linarith only [hs, bP]
  have bF : |F| ≤ A / 2 ^ 12 + A / 2 ^ 65 + 1 / 2 ^ 200 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf]
  have bG : |G| ≤ B / 2 ^ 12 + B / 2 ^ 65 + 1 / 2 ^ 200 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg]
  have bFG : |F - G| ≤ (A + B) / 2 ^ 12 + (A + B) / 2 ^ 65 + 1 / 2 ^ 199 :=
    (abs_sub _ _).trans (by linarith only [bF, bG])
  have bH : |h| ≤ (A + B) / 2 ^ 12 + (A + B) / 2 ^ 63 + 1 / 2 ^ 198 := by
    have c1 := abs_le_of_sub hh; have c2 := abs_nonneg (F - G)
    linarith only [c1, c2, bFG, h1, hA0, hB0]
  have bEH : |e + h| ≤ (A + B) / 2 ^ 12 + (A + B) / 2 ^ 51 :=
    (abs_add_le _ _).trans (by linarith only [bE, bH, h1])
  have k1 := abs_le.1 hl
  have k2 := abs_le.1 hh
  have k3 := abs_le.1 hF
  have k4 := abs_le.1 hG
  have k5 := abs_le.1 hP
  have k6 := abs_le.1 hN
  have k7 := abs_nonneg (e + h)
  have k8 := abs_nonneg (F - G)
  constructor
  · rw [abs_le]
    constructor <;> linarith only [k1, k2, k3, k4, k5, k6, he, bEH, bFG, hf, hg, h1,
      abs_nonneg f, abs_nonneg g, k7, k8, hA0, hB0]
  · have c1 := abs_le_of_sub hl
    linarith only [c1, bEH, h1, k7]

/-- **The middle fast path**, around any kernel, for `0 ≤ X ≤ 38` with `4^X ≥ 9/8`: the accurate path, or
`RN(2^X/2 - 2^-X/2)`. -/
theorem shMidCRK_spec {ker : Ker64} {acc : BitVec 64 → Binary64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK X (ker a)) (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 38) (hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    shMidCRK ker acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (shMidCRK ker acc a) ∧
        val (shMidCRK ker acc a) = Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  unfold shMidCRK zivEF
  simp only
  set P := (ker a).1 * scaleF (d64 wHalf64) (ker a).2.2
  set N := (ker (-a)).1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  set F := (ker a).2.1 * scaleF (d64 wHalf64) (ker a).2.2
  set G := (ker (-a)).2.1 * scaleF (d64 wHalf64) (ker (-a)).2.2
  split_ifs with hb
  · exact Or.inl rfl
  right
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
  have hl1 := abs_nonneg (val (P - (P - N) - N + (F - G)))
  exact ziv_e fs fl fe key (by linarith only [ve1, hP0, hη, hu])
    (by linarith only [ve2, hPb, hη, hu]) (by linarith only [kl, hA2, hB1])
    (by have c := abs_le_of_sub (weaken_η es)
        rw [abs_of_nonneg (by linarith only [hNP] : 0 ≤ val P - val N)] at c
        linarith only [c, hPb, hN0])
    (by linarith only [ve1, ve2, kl, hP'.1, hf'.2, h98, hA1, hB0, hη, hPb, hu])
    (by rw [eq_of_xor hb])

/-- **The middle fast path**, for `0 ≤ X ≤ 38` with `4^X ≥ 9/8`: the accurate path, or
`RN(2^X/2 - 2^-X/2)`. -/
theorem shMidCR_spec {E : E64eWords} {acc : BitVec 64 → Binary64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK X (efKer64F E a)) (hn : E64KerOK (-X) (efKer64F E (-a))) (hX0 : 0 ≤ X)
    (hX1 : X ≤ 38) (hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    shMidCRF E acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (shMidCRF E acc a) ∧
        val (shMidCRF E acc a) = Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)) := by
  rw [shMidCRF_eq]
  exact shMidCRK_spec hp hn hX0 hX1 hX2

end Mathri.Sinh
