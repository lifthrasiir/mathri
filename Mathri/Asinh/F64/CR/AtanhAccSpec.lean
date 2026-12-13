/-
**The accurate path of the binary64 `atanh_cr` rounds right** (`atCRAcc_spec`): on a finite `x` with
`2^-27 ≤ |x| < 1`, the word `atCRAcc DA D w` is `RN(artanh x)` under the axiom `Mathri.TMD.atanh_tmd`.

`log2 u` (`u = (1 + |x|)/(1 - |x|)`, `log2 u = 2·artanh |x|/log 2`) is within `2^-142·log2 u` of
`log2 (V/2^376) + K` (`atCRV_facts`), which `asinh_cr`'s kernel computes within `2^-123·log2 (V/2^376)`
(`asLogV_err`); together `2^-122·log2 u` (`atCR_S_comb`). Then `T'` is within
`(2^-120 + 2^-180)·artanh |x|` (`asTo_err`), and `log2`'s output (`Mathri.Log2.l64OutT_spec`) rounds a
value within `2^-119·|artanh x|` of `artanh x`. Also what the word program needs of `w` (`AtPre`,
`atPre_of`).
-/
module

public import Mathri.Asinh.F64.CR.AtanhAccW
import Mathri.Asinh.F64.CR.AtanhTMD
import Mathri.Asinh.F64.CR.AtanhTiny
import Mathri.Asinh.F64.CR.LinPre
public import Mathri.Asinh.F64.CR.AccLogV
import Mathri.Asinh.F64.CR.AccOut
import Mathri.Asinh.Spec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Sin FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The two errors together: `S1 - S2` within `2^-122·L·2^256` of `L·2^256`. -/
private theorem atCR_S_comb {D lv K L : ℝ} (hK0 : 0 ≤ K)
    (h1 : |D - (K + lv) * 2 ^ 256| ≤ lv * 2 ^ 256 / 2 ^ 123) (h2 : |lv + K - L| ≤ L / 2 ^ 142) :
    |D - L * 2 ^ 256| ≤ L * 2 ^ 256 / 2 ^ 122 := by
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hL : 0 ≤ L := by
    have := abs_nonneg (lv + K - L); linarith only [this, h2]
  have hlvL : lv ≤ L + L / 2 ^ 142 := by linarith only [b2, hK0]
  have k1 : lv * 2 ^ 256 / 2 ^ 123 ≤ (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlvL (by positivity)) (by positivity)
  have k2 : (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 ≤ L * 2 ^ 256 / 2 ^ 122 := by
    have : (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 =
        L * (2 ^ 133 + 2 ^ 114 / 2 ^ 123 + 2 ^ 114) := by ring
    rw [this, show L * 2 ^ 256 / 2 ^ 122 = L * 2 ^ 134 by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) hL
  have k3 : |(lv + K - L) * 2 ^ 256| ≤ L / 2 ^ 142 * 2 ^ 256 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have e : D - L * 2 ^ 256 = (D - (K + lv) * 2 ^ 256) + (lv + K - L) * 2 ^ 256 := by ring
  rw [e]
  calc _ ≤ |D - (K + lv) * 2 ^ 256| + |(lv + K - L) * 2 ^ 256| := abs_add_le _ _
    _ ≤ lv * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 := add_le_add h1 k3
    _ ≤ (L + L / 2 ^ 142) * 2 ^ 256 / 2 ^ 123 + L / 2 ^ 142 * 2 ^ 256 := by linarith only [k1]
    _ ≤ _ := k2

/-- The word of `x` with `2^-27 ≤ |x| < 1`: `996 ≤ E ≤ 1022`, `|x| = M·2^(E - 1075) ≤ 1 - 2^-53`. -/
private theorem atCR_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1) :
    996 ≤ arcE (ExecFloat.Binary.toNatBits x) ∧ arcE (ExecFloat.Binary.toNatBits x) ≤ 1022 ∧
      |val x| = (arcM (ExecFloat.Binary.toNatBits x) : ℝ) *
        2 ^ ((arcE (ExecFloat.Binary.toNatBits x) : ℤ) - 1075) ∧ |val x| ≤ 1 - 1 / 2 ^ 53 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨hn, -, -, hxa, -, -⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 27).trans hlo)
  rw [← hw] at hxa hn
  have hM1 : 2 ^ 52 ≤ arcM w := by unfold arcM; omega
  have hM2 : arcM w < 2 ^ 53 := by
    unfold arcM; have := Nat.mod_lt w (show 0 < 2 ^ 52 by norm_num); omega
  refine ⟨?_, ?_, hxa, arc_word_lt1 hx hhi hn⟩
  · by_contra h
    have h1 : |val x| < 2 ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) := by
      rw [hxa]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hM2) (by positivity)
    have h2 : (2 : ℝ) ^ 53 * 2 ^ ((arcE w : ℤ) - 1075) ≤ 2 ^ (-27 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have hb : (arcE w : ℤ) ≤ 995 := by exact_mod_cast (show arcE w ≤ 995 by omega)
      exact zpow_le_zpow_right₀ (by norm_num) (by
        generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; push_cast; linarith only [hb])
    have h3 : (2 : ℝ) ^ (-27 : ℤ) = 1 / 2 ^ 27 := by norm_num
    rw [h3] at h2
    linarith only [h1, h2, hlo]
  · by_contra h
    have h1 : (2 : ℝ) ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) ≤ |val x| := by
      rw [hxa]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) (by positivity)
    have h2 : (1 : ℝ) ≤ 2 ^ 52 * 2 ^ ((arcE w : ℤ) - 1075) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      have hb : (1023 : ℤ) ≤ arcE w := by exact_mod_cast (show 1023 ≤ arcE w by omega)
      exact one_le_zpow₀ (by norm_num) (by
        generalize ((arcE w : ℕ) : ℤ) = E at hb ⊢; push_cast; linarith only [hb])
    linarith only [h1, h2, hhi]

/-- `log2 u = 2·artanh a/log 2`. -/
private theorem atCR_L_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    Real.logb 2 ((1 + a) / (1 - a)) = 2 * Real.artanh a / Real.log 2 := by
  rw [Mathri.Real.logb2_eq, artanh_half h0 h1]; ring

/-- `artanh a ≤ 1100` for `0 ≤ a ≤ 1 - 2^-53`. -/
private theorem atCR_Y_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 - 1 / 2 ^ 53) : Real.artanh a ≤ 1100 := by
  have hD : 0 < 1 - a := by linarith only [h1]
  rw [artanh_half h0 (by linarith only [h1])]
  have hT : (1 + a) / (1 - a) ≤ 2 ^ 54 := by rw [div_le_iff₀ hD]; linarith only [h1]
  have hT0 : 0 < (1 + a) / (1 - a) := div_pos (by linarith only [h0]) hD
  have k := Real.log_le_log hT0 hT
  rw [Real.log_pow] at k
  have hL := Mathri.Real.log2_lt
  push_cast at k
  linarith only [k, hL]

/-- **`T'` against `artanh |x|·2^256`**, with `S2 ≤ S1` and `artanh |x| ≤ 1100`. -/
private theorem atCRTo_core {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1) :
    (asLogV D (atCRK (ExecFloat.Binary.toNatBits x)) (atCRV DA (ExecFloat.Binary.toNatBits x))).2 ≤
        (asLogV D (atCRK (ExecFloat.Binary.toNatBits x)) (atCRV DA (ExecFloat.Binary.toNatBits x))).1 ∧
      |(atCRTo DA D (ExecFloat.Binary.toNatBits x) : ℝ) - Real.artanh |val x| * 2 ^ 256| ≤
        Real.artanh |val x| * 2 ^ 256 / 2 ^ 120 + Real.artanh |val x| * 2 ^ 256 / 2 ^ 180 ∧
      Real.artanh |val x| ≤ 1100 := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨hE0, hE1, hxa, hx53⟩ := atCR_word hx hlo hhi
  rw [← hw] at hE0 hE1 hxa
  obtain ⟨r1, r2, -, hlog⟩ := atCRV_facts hDA hE0 hE1
  rw [← hxa] at hlog
  set V := atCRV DA w with hVd
  set K := atCRK w with hKd
  have hK := asLogV_err hI hD K (by omega : 2 ^ 376 ≤ V) r2 (Or.inr r1)
  set S := asLogV D K V with hSd
  set a := |val x| with had
  have ha0 : 0 ≤ a := abs_nonneg _
  set lv := Real.logb 2 ((V : ℝ) / 2 ^ 376) with hlvd
  have hK' : |(S.1 : ℝ) - S.2 - ((K : ℝ) + lv) * 2 ^ 256| ≤ lv * 2 ^ 256 / 2 ^ 123 := hK
  rw [atCR_L_eq ha0 hhi] at hlog
  have hc := atCR_S_comb (by positivity) hK' hlog
  set Y := Real.artanh a with hYd
  have hY27 : 1 / 2 ^ 27 ≤ Y := atCR_artanh_ge hlo hhi
  obtain ⟨hS21, hT⟩ := asTo_err hY27 hc
  have hTo : atCRTo DA D w = (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257 := rfl
  exact ⟨hS21, by rw [hTo]; exact hT, atCR_Y_le ha0 hx53⟩

/-- **The accurate path is `RN(artanh x)`** (axiom `Mathri.TMD.atanh_tmd`), on every finite `x` with
`2^-27 ≤ |x| < 1`. -/
theorem atCRAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (ExecFloat.Binary.ofNatBits (atCRAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (atCRAcc DA D (ExecFloat.Binary.toNatBits x)) : Binary64) =
        Model.roundAt fmt (Real.artanh (val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, hT, hY1⟩ := atCRTo_core hI hD hDA hx hlo hhi
  rw [← hw] at hT
  set a := |val x| with had
  set Y := Real.artanh a with hYd
  have hY27 : 1 / 2 ^ 27 ≤ Y := atCR_artanh_ge hlo hhi
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  -- the sign
  obtain ⟨-, -, -, -, -, hsgn⟩ := arc_word hx ((by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 27).trans hlo)
  rw [← hw, ← had] at hsgn
  set σ : ℝ := if arcS w then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY' : Real.artanh (val x) = σ * Y := by
    rw [hsgn, hσd, hYd]; split_ifs <;> simp [artanh_odd]
  have hYa : |Real.artanh (val x)| = Y := by rw [hY', abs_mul, hσ, one_mul, abs_of_nonneg hY0]
  have hDo : |σ * (atCRTo DA D w : ℝ) - Real.artanh (val x) * 2 ^ 256| ≤
      |Real.artanh (val x)| * 2 ^ 256 / 2 ^ 120 + |Real.artanh (val x)| * 2 ^ 256 / 2 ^ 180 := by
    rw [hYa, hY', show σ * (atCRTo DA D w : ℝ) - σ * Y * 2 ^ 256 =
      σ * ((atCRTo DA D w : ℝ) - Y * 2 ^ 256) by ring, abs_mul, hσ, one_mul]
    exact hT
  obtain ⟨hf, v, hv, hval⟩ := l64OutT_spec (by rw [hYa]; exact hY1)
    (Or.inr (by rw [hYa]; exact le_trans (by norm_num) hY27)) hDo
  refine ⟨hf, ?_⟩
  unfold atCRAcc
  rw [hval]
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.atanhB; positivity)
    (Mathri.TMD.atanh_tmd x hx hlo hhi) ?_
  unfold Mathri.TMD.atanhB
  refine hv.trans ?_
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)

/-! ## What the word program needs -/

/-- What the word program needs of the word `w`. -/
def AtPre (DA : ArcAccData) (D : L64AccData) (w : ℕ) : Prop :=
  996 ≤ arcE w ∧ arcE w ≤ 1022 ∧ 2 ^ 376 ≤ atCRV DA w ∧ atCRV DA w < 2 ^ 381 ∧
    asWf (asP D (atCRV DA w)) ≤ 2 ^ 184 ∧
    (asLogV D (atCRK w) (atCRV DA w)).2 ≤ (asLogV D (atCRK w) (atCRV DA w)).1 ∧
    2 ^ 194 ≤ atCRTo DA D w

/-- **Every finite `x` with `2^-27 ≤ |x| < 1` meets `AtPre`.** -/
theorem atPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) (hhi : |val x| < 1) :
    AtPre DA D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨hE0, hE1, -, -⟩ := atCR_word hx hlo hhi
  obtain ⟨r1, r2, -, -⟩ := atCRV_facts hDA hE0 hE1
  obtain ⟨hS, hT, -⟩ := atCRTo_core hI hD hDA hx hlo hhi
  refine ⟨hE0, hE1, by omega, r2, asWf_le hI hD (by omega) r2, hS, ?_⟩
  have hY27 : 1 / 2 ^ 27 ≤ Real.artanh |val x| := atCR_artanh_ge hlo hhi
  have h1 := (abs_le.1 hT).1
  have h2 : (2 : ℝ) ^ 194 ≤ atCRTo DA D (ExecFloat.Binary.toNatBits x) := by
    have h3 : (2 : ℝ) ^ 194 + (Real.artanh |val x| * 2 ^ 256 / 2 ^ 120 +
        Real.artanh |val x| * 2 ^ 256 / 2 ^ 180) ≤ Real.artanh |val x| * 2 ^ 256 := by
      have : (2 : ℝ) ^ 194 ≤ Real.artanh |val x| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by
        have := mul_le_mul_of_nonneg_right hY27 (by norm_num : (0 : ℝ) ≤ 2 ^ 256 - 2 ^ 136 - 2 ^ 76)
        refine le_trans ?_ this; norm_num
      linarith only [this]
    linarith only [h1, h3]
  exact_mod_cast h2

end Mathri.Asinh
