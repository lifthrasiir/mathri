/-
The paths of the binary64 `sinh` past the polynomial (`Mathri.Sinh.shMidF`, and `cosh`'s
`Mathri.Sinh.chBigF`) against `c = 2^X/2 - 2^-X/2`, which is `sinh a` for `X = a/log 2`, from the
promise of `exp`'s kernel (`Mathri.Exp2.E64KerOK`), as for `cosh` (`Mathri.Sinh.F64.Kernel`).

* The middle path (`shMid_spec`, `4^X ≥ 5/4`, i.e. `a ≥ 1/8`, and `X ≤ 38`): `P` and `N` as for
  `cosh` (`chSide`); `P > N`, so Fast2Sum on `P - N` is exact (`shErr_spec`); the rest is within
  `(A + B)·2^-59` of `A - B` before the last addition (`shMid_real`), and `A + B ≤ 9·(A - B)`.
* The big path (`shBig_spec`, `37 ≤ X ≤ 1025 - 2^-44`): `cosh`'s, where `c/2^(2·ie - 1)` now lies
  within `2^-74` below `T²` instead of above (`shFinal`).
-/
import Mathri.Sinh.F64.SinhFn
import Mathri.Sinh.F64.Kernel

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Fast2Sum on a difference -/

/-- One rounded subtraction: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem shRnSub {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η ∧
      |val (a - b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a - b) := sub_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η := by
    rw [sub_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a - val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a - val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

set_option maxRecDepth 10000 in
/-- **Fast2Sum on `P - N`**, `0 ≤ N ≤ P`: `(P - s) - N` is the error of `s = RN(P - N)`, exactly. -/
theorem shErr_spec {P N s : Binary64} (fP : Fin64 P) (fN : Fin64 N) (fs : Fin64 s)
    (hs : val s = Model.roundAt fmt (val P - val N)) (hN0 : 0 ≤ val N) (hNP : val N ≤ val P)
    (hP1 : 1 / 4 ≤ val P) (hPb : val P ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (P - s - N) ∧ val (P - s - N) = val P - val N - val s := by
  have gP := onGrid_val fP
  have gN := onGrid_val fN
  have hK : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hK2 : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hK0 := two_zpow_pos (1022 : ℤ)
  have hsP : val s ≤ val P := by
    rw [hs]
    calc Model.roundAt fmt (val P - val N) ≤ Model.roundAt fmt (val P) :=
          Model.roundAt_mono fmt (by linarith only [hN0])
      _ = val P := roundAt_of_onGrid gP
  -- `P - s` is exact
  have hd : Model.roundAt fmt (val P - val s) = val P - val s ∧ 0 ≤ val s := by
    by_cases hc : val P ≤ 2 * val N
    · have e : val s = val P - val N := by rw [hs]; exact sterbenz gP gN hc (by linarith only [hNP, hN0])
      rw [e, show val P - (val P - val N) = val N by ring]
      exact ⟨roundAt_of_onGrid gN, by linarith only [hNP]⟩
    · have m := m1022_le
      have e : Model.roundAt fmt (val P * 2 ^ (-1 : ℤ)) = val P * 2 ^ (-1 : ℤ) := by
        rw [roundAt_mul_two_zpow (-1) ?_ ?_, roundAt_of_onGrid gP]
        · rw [abs_of_pos (by linarith only [hP1])]; exact m.trans (by linarith only [hP1])
        · rw [abs_of_pos (by norm_num; linarith only [hP1])]
          exact m.trans (by norm_num; linarith only [hP1])
      have hh : val P / 2 ≤ val s := by
        rw [hs]
        calc val P / 2 = Model.roundAt fmt (val P * 2 ^ (-1 : ℤ)) := by rw [e]; norm_num; ring
          _ ≤ Model.roundAt fmt (val P - val N) :=
            Model.roundAt_mono fmt (by norm_num; linarith only [hc])
      exact ⟨sterbenz gP (onGrid_val fs) (by linarith only [hh]) (by linarith only [hsP, hP1]),
        by linarith only [hh, hP1]⟩
  obtain ⟨hd, hs0⟩ := hd
  have f1 : Fin64 (P - s) := sub_fin fP fs (by
    rw [abs_of_nonneg (by linarith only [hsP])]; linarith only [hs0, hPb, hK, hK2, hK0])
  have v1 : val (P - s) = val P - val s := by rw [sub_val f1, hd]
  have hg : OnGrid (val (P - s) - val N) := by
    rw [v1, show val P - val s - val N = val P + -val N - val s by ring, hs, sub_eq_add_neg]
    exact add_err_onGrid gP (onGrid_neg gN)
  have f2 : Fin64 (P - s - N) := sub_fin f1 fN (by
    rw [v1, abs_le]; constructor <;> linarith only [hs0, hsP, hN0, hNP, hPb, hK, hK2, hK0])
  exact ⟨f2, by rw [sub_exact f2 hg, v1]; ring⟩

/-! ## The middle path -/

/-- The rounding errors of the middle path, on real numbers: `s + l` within `(A + B)·2^-59` of
`A - B`. -/
theorem shMid_real {A B P N f g F G s e h l : ℝ} (h1 : 1 / 2 ≤ A + B)
    (hP : |P + f - A| ≤ 44 / 2 ^ 69 * A) (hf : |f| ≤ A / 2 ^ 12)
    (hF : |F - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200)
    (hN : |N + g - B| ≤ 44 / 2 ^ 69 * B) (hg : |g| ≤ B / 2 ^ 12)
    (hG : |G - g| ≤ 1 / 9007199254740992 * |g| + 1 / 2 ^ 200)
    (hs : |s - (P - N)| ≤ 1 / 9007199254740992 * |P - N| + 1 / 2 ^ 200) (he : e = P - N - s)
    (hh : |h - (F - G)| ≤ 1 / 9007199254740992 * |F - G| + 1 / 2 ^ 200)
    (hl : |l - (e + h)| ≤ 1 / 9007199254740992 * |e + h| + 1 / 2 ^ 200) :
    |s + l - (A - B)| ≤ (A + B) / 2 ^ 59 := by
  have bP : |P - N| ≤ 2 * (A + B) := by
    have := abs_le.1 hP; have := abs_le.1 hN; have := abs_le.1 hf; have := abs_le.1 hg
    rw [abs_le]; constructor <;> linarith
  have bE : |e| ≤ 1 / 2 ^ 52 * (A + B) + 1 / 2 ^ 200 := by
    rw [he, show P - N - s = -(s - (P - N)) by ring, abs_neg]; linarith only [hs, bP]
  have bF : |F| ≤ A / 2 ^ 11 + 1 / 2 ^ 199 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf]
  have bG : |G| ≤ B / 2 ^ 11 + 1 / 2 ^ 199 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg]
  have bFG : |F - G| ≤ (A + B) / 2 ^ 11 + 1 / 2 ^ 198 :=
    (abs_sub _ _).trans (by linarith only [bF, bG])
  have bH : |h| ≤ (A + B) / 2 ^ 10 := by
    have c1 := abs_le_of_sub hh; have c2 := abs_nonneg (F - G); linarith only [c1, c2, bFG, h1]
  have bEH : |e + h| ≤ (A + B) / 2 ^ 9 :=
    (abs_add_le _ _).trans (by linarith only [bE, bH, h1])
  have k1 := abs_le.1 hl
  have k2 := abs_le.1 hh
  have k3 := abs_le.1 hF
  have k4 := abs_le.1 hG
  have k5 := abs_le.1 hP
  have k6 := abs_le.1 hN
  have k7 := abs_nonneg (e + h)
  have k8 := abs_nonneg (F - G)
  rw [abs_le]
  constructor <;> linarith only [k1, k2, k3, k4, k5, k6, he, bEH, bFG, hf, hg, h1,
    abs_nonneg f, abs_nonneg g, k7, k8]

/-- `2^X·2^-X = 1`. -/
theorem two_rpow_mul_neg (X : ℝ) : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
  rw [← Mathri.Real.two_rpow_add, add_neg_cancel, Real.rpow_zero]

/-- **The middle path**, around any kernel, is within an ulp of `2^X/2 - 2^-X/2`, for `0 ≤ X ≤ 38` with `4^X ≥ 5/4`. -/
theorem shMidK_spec {ker : Ker64} {a : Binary64} {X : ℝ} (hp : E64KerOK X (ker a))
    (hn : E64KerOK (-X) (ker (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38)
    (hX2 : 5 / 4 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    Fin64 (shMidK ker a) ∧
      |val (shMidK ker a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := chSide hp (by linarith only [hX0]) (by linarith only [hX1])
  obtain ⟨g, fN, fG, hN, hg, hG⟩ := chSide hn (by linarith only [hX1]) (by linarith only [hX0])
  simp only [shMidK]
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
  -- `4·A ≥ 5·B`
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
  obtain ⟨fs, es, -⟩ := shRnSub fP fN (A := 2 ^ 39) (B := 1)
    (by rw [abs_of_pos (by linarith only [hP0])]; exact hPb) (by rw [abs_of_pos hN0]; exact hNb)
    (by norm_num)
  obtain ⟨fe, ve⟩ := shErr_spec fP fN fs (sub_val fs) hN0.le hNP hP0 (hPb.trans h1000)
  have bF : |val F| ≤ 2 ^ 26 := by
    have c1 := abs_le_of_sub hF; have c2 := abs_nonneg f; linarith only [c1, c2, hf, hA2]
  have bG : |val G| ≤ 1 := by
    have c1 := abs_le_of_sub hG; have c2 := abs_nonneg g; linarith only [c1, c2, hg, hB1]
  obtain ⟨fh, eh, ah⟩ := shRnSub fF fG bF bG (by norm_num)
  have bPN : |val P - val N| ≤ 2 ^ 40 := by
    rw [abs_of_nonneg (by linarith only [hNP])]; linarith only [hPb, hN0]
  have bE : |val (P - (P - N) - N)| ≤ 1 := by
    rw [ve]
    have := weaken_η es
    rw [show val P - val N - val (P - N) = -(val (P - N) - (val P - val N)) by ring, abs_neg]
    linarith
  obtain ⟨fl, el, al⟩ := rn_add fe fh bE ah (by norm_num)
  have bS : |val (P - N)| ≤ 2 ^ 41 := by
    have := abs_le_of_sub (weaken_η es)
    linarith
  obtain ⟨fz, -, -⟩ := rn_add fs fl bS al (by norm_num)
  refine ⟨fz, ?_⟩
  rw [add_val fz]
  have key := shMid_real (by linarith only [hA1, hB0]) hP hf hF
    hN hg hG (weaken_η es) ve (weaken_η eh) (weaken_η el)
  apply faithful
  have hc0 : 0 < A - B := by linarith only [h45, hB0]
  have hu := ulp_ge (A - B)
  rw [abs_of_pos hc0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [key, hu, h45, hB0]


/-- **The middle path** is within an ulp of `2^X/2 - 2^-X/2`, for `0 ≤ X ≤ 38` with `4^X ≥ 5/4`. -/
theorem shMid_spec {E : E64eWords} {a : Binary64} {X : ℝ} (hp : E64KerOK X (efKer64 E a))
    (hn : E64KerOK (-X) (efKer64 E (-a))) (hX0 : 0 ≤ X) (hX1 : X ≤ 38)
    (hX2 : 5 / 4 ≤ (2 : ℝ) ^ X * 2 ^ X) :
    Fin64 (shMidF E a) ∧
      |val (shMidF E a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) :=
  shMidK_spec (ker := efKer64 E) hp hn hX0 hX1 hX2

/-! ## The big path -/

set_option maxRecDepth 10000 in
/-- The end of the big path: `RN(z)` with `z` within `2^-57` of `T' = c/2^k`, scaled by `2^k`
through the word, is within an ulp of `c`, below the overflow threshold. -/
theorem shFinal {y : Binary64} {z T' c : ℝ} {k : ℤ} (fy : Fin64 y)
    (vy : val y = Model.roundAt fmt z) (hT1 : 1 / 8 ≤ T') (hz : |z - T'| ≤ T' / 2 ^ 57)
    (hk : 0 ≤ k) (hc : c = T' * 2 ^ k) (hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) - c| ≤ ulp c := by
  have hQ := two_zpow_pos k
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have hv : |z - T'| ≤ ulp T' / 2 := by
    have hu := ulp_ge T'
    rw [abs_of_pos (by linarith only [hT1]),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
    linarith only [hz, hu, hT1]
  have hf := faithful hv
  rw [← vy] at hf
  have hη := η_small
  have e1 := roundAt_err z
  have hz' := abs_le.1 hz
  rw [u_val, abs_of_pos (show 0 < z by linarith only [hz'.1, hT1])] at e1
  have e1' := abs_le.1 e1
  have hy0 : 1 / 16 ≤ val y := by rw [vy]; linarith only [e1'.1, hz'.2, hz'.1, hT1, hη]
  have hrv : val y ≤ T' * (1 + 1 / 2 ^ 51) := by
    rw [vy]; linarith only [e1'.2, hz'.2, hT1, hη]
  have hK : (2 : ℝ) ^ 60 ≤ 2 ^ (1024 : ℤ) :=
    le_of_eq_of_le (by norm_num : (2 : ℝ) ^ 60 = 2 ^ (60 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have m16 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 16 := le_trans m1022_le (by norm_num)
  obtain ⟨fr, vr⟩ := scale_word fy k (m16.trans hy0)
    (m16.trans (hy0.trans (le_mul_of_one_le_right (by linarith only [hy0]) hQ1)))
    (by
      calc val y * 2 ^ k ≤ T' * (1 + 1 / 2 ^ 51) * 2 ^ k := mul_le_mul_of_nonneg_right hrv hQ.le
        _ = c * (1 + 1 / 2 ^ 51) := by rw [hc]; ring
        _ < 2 ^ (1024 : ℤ) := by
            generalize (2 : ℝ) ^ (1024 : ℤ) = K at hc1 hK ⊢
            linarith only [hc1, hK])
  refine ⟨fr, ?_⟩
  have hT'0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T'| := by
    rw [abs_of_pos (by linarith only [hT1])]
    exact m16.trans (by linarith only [hT1])
  have hc0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T' * 2 ^ k| := by
    rw [abs_mul, abs_of_pos hQ]
    exact hT'0.trans (le_mul_of_one_le_right (abs_nonneg _) hQ1)
  rw [vr, hc, ← sub_mul, abs_mul, abs_of_pos hQ, ulp_mul_two_zpow k hT'0 hc0]
  exact mul_le_mul_of_nonneg_right hf hQ.le

set_option maxRecDepth 10000 in
/-- **The big path** is within an ulp of `2^X/2 - 2^-X/2`, for `37 ≤ X ≤ 1025 - 2^-44`, from the
kernel on `a/2` (`2^(X/2)`), around any kernel and any exact square error `sq`. -/
theorem shBigK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hsq : SqGood sq) {a : Binary64}
    {X : ℝ} (hp : E64KerOK (X / 2) (ker (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    Fin64 (chBigK ker sq a) ∧
      |val (chBigK ker sq a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) := by
  simp only [chBigK]
  generalize ker (a * d64 wHalf64) = r at hp ⊢
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hp
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : 18 ≤ ie := by
    have : (17 : ℝ) < ie := by linarith only [h1, hX0]
    have : (17 : ℤ) < ie := by exact_mod_cast this
    omega
  set T := (2 : ℝ) ^ (X / 2 - ie) with hTd
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  have th1 : 1 / 4 ≤ val r.1 := by linarith only [hth.1, hfl'.2, hT1]
  have th4 : val r.1 ≤ 4 := by linarith only [hth.2, hfl'.1, hT2]
  have ath : |val r.1| ≤ 4 := by rw [abs_of_pos (by linarith only [th1])]; exact th4
  have afl : |val r.2.1| ≤ 1 := by linarith only [hfl, hT2]
  -- `hi`, and `lo` exactly
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val r.1 * val r.1| ≤ 16 := (pm ath ath).trans (by norm_num)
  obtain ⟨flo, vlo⟩ := hsq r.1 fth th1 th4
  have alo : |val (sq r.1)| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  -- `m = fl·((th + th) + fl)`, `t = lo + m`, `z = hi + t`
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, at'⟩ := rn_add flo fm alo am (by norm_num)
  have ahi : |val (r.1 * r.1)| ≤ 17 := by
    rw [abs_le]; have c := abs_le.1 a16; constructor <;> linarith only [bhi.1, bhi.2, a16, c.1, c.2]
  obtain ⟨fz, -, -⟩ := rn_add fhi ft ahi at' (by norm_num)
  have hz := chSq_real hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed) (weaken_η ew)
    (weaken_η em) (weaken_η et)
  rw [hsb, chWord]
  -- `c = T'·2^(2·ie - 1)` with `T'` just below `T²`
  have hQ := two_zpow_pos (2 * ie)
  have hD0 := Mathri.Real.two_rpow_pos (-X)
  have hX2 : (2 : ℝ) ^ X = T ^ 2 * 2 ^ (2 * ie) := by
    rw [show X = X / 2 + X / 2 by ring, Mathri.Real.two_rpow_add, hX, two_mul,
      zpow_add₀ (by norm_num)]
    ring
  set c := (2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2 with hcd
  have hT' : c / 2 ^ (2 * ie - 1) = T ^ 2 - (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := by
    rw [hcd, hX2, zpow_sub_one_eq]; field_simp
  have hQ1 := two_zpow_pos (2 * ie - 1)
  have hcT : c = c / 2 ^ (2 * ie - 1) * 2 ^ (2 * ie - 1) := by rw [div_mul_cancel₀ _ hQ1.ne']
  have htail : (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) ≤ T ^ 2 / 2 ^ 74 := by
    rw [div_le_div_iff₀ hQ (by norm_num), ← hX2]; exact two_rpow_tail hX0
  have htail0 : 0 ≤ (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := (div_pos hD0 hQ).le
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
    have c1 := two_rpow_hi1025 hX1
    rw [hcd]; linarith only [c1, hD0]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have hz2 := abs_le.1 hz
  exact shFinal fz (add_val fz) (by rw [hT']; linarith only [hT4, htail])
    (by
      rw [hT', abs_le]
      constructor <;> linarith only [hz2.1, hz2.2, htail, htail0, hT4])
    (by omega) hcT hc1

set_option maxRecDepth 10000 in
/-- **The big path** is within an ulp of `2^X/2 - 2^-X/2`, for `37 ≤ X ≤ 1025 - 2^-44`, from the
kernel on `a/2` (`2^(X/2)`). -/
theorem shBig_spec {E : E64eWords} {a : Binary64} {X : ℝ}
    (hp : E64KerOK (X / 2) (efKer64 E (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    Fin64 (chBigF E a) ∧
      |val (chBigF E a) - ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)| ≤
        ulp ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) :=
  shBigK_spec (ker := efKer64 E) fmaSq_good hp hX0 hX1

end Mathri.Sinh
