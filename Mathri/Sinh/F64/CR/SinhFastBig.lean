/-
The big fast path of the correctly rounded binary64 `sinh`, which is `cosh`'s
(`Mathri.Sinh.chBigCRF`): its pair `(hi, t)` is within `0.85·2^-61` of `T²`, with
`|t| ≤ (2^-11 + 2^-18)·T²` (`Mathri.Sinh.chSq_real61`), and `T²` within `2^-74` above
`T' = c/2^(2·ie - 1)`, `c = 2^X/2 - 2^-X/2`; Ziv's test with the width `2^-61`
(`Mathri.Sinh.ch_zivG`) passes only on `RN(T')`, and the word scales it to
`RN(c)` (`shCR_scaleRN`: `chScaleRN` from `T' ≥ 1/32`, since `T'` may lie just below `1/4`)
(`shBigCR_spec`).
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.CR.FastBig
import Mathri.Exp2.F64.CR.Fast
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
/-- `RN(T')·2^k` by the word is `RN(T'·2^k)`, below the largest finite value, for `T' ≥ 1/32`. -/
theorem shCR_scaleRN {lb : Binary64} {T' c : ℝ} {k : ℤ} (flb : Fin64 lb)
    (vlb : val lb = Model.roundAt fmt T') (hT1 : 1 / 32 ≤ T') (hk : 0 ≤ k) (hc : c = T' * 2 ^ k)
    (hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 53)) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) = Model.roundAt fmt c := by
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have m4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 32 := le_trans m1022_le (by norm_num)
  have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T'| := by
    rw [abs_of_pos (by linarith only [hT1])]; exact m4.trans hT1
  have hc0 : 1 / 32 ≤ c := by rw [hc]; nlinarith only [hT1, hQ1]
  have h2x : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T' * 2 ^ k| := by
    rw [← hc, abs_of_pos (by linarith only [hc0])]; exact m4.trans hc0
  have hs := roundAt_mul_two_zpow k hT0 h2x
  rw [← hc] at hs
  have e : (2 : ℝ) ^ (-5 : ℤ) = 1 / 32 := by norm_num
  have hlb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lb := by
    rw [vlb]
    have := roundAt_ge_pow (j := -5) (w := T') (by norm_num) (by rw [e]; linarith only [hT1])
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this
  have hR1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Model.roundAt fmt c := by
    have := roundAt_ge_pow (j := -5) (w := c) (by norm_num) (by rw [e]; linarith only [hc0])
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this
  have hR2 : Model.roundAt fmt c < 2 ^ (1024 : ℤ) := by
    have hpm := posMax_eq
    have e : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 53 * 2 ^ (971 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e] at hc1 ⊢
    have h971 := two_zpow_pos 971
    have h1 : (1 : ℝ) ≤ 2 ^ (971 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    have hle : c ≤ (Model.posMaxFinite fmt).toReal := by
      rw [hpm]
      generalize (2 : ℝ) ^ (971 : ℤ) = q at hc1 h971 h1 ⊢
      linarith only [hc1, h971, h1]
    have := roundAt_le_posMax hle
    rw [hpm] at this
    generalize (2 : ℝ) ^ (971 : ℤ) = q at this h971 ⊢
    linarith only [this, h971]
  rw [hs, ← vlb] at hR1 hR2
  obtain ⟨fr, vr⟩ := scale_word flb k hlb hR1 hR2
  exact ⟨fr, by rw [vr, vlb, ← hs]⟩

set_option maxRecDepth 10000 in
/-- **The big fast path** for `sinh`, around any kernel and `sq`, `37 ≤ X ≤ 1025 - 2^-44`: the accurate path, or
`RN(2^X/2 - 2^-X/2)`. -/
theorem shBigCRK_spec {ker : Ker64} {sq : Binary64 → Binary64} (hsq : SqGood sq)
    {acc : BitVec 64 → Binary64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK (X / 2) (ker (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    chBigCRK ker sq acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (chBigCRK ker sq acc a) ∧
        val (chBigCRK ker sq acc a) = Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)) := by
  unfold chBigCRK chZivWF chScaleK
  simp only
  generalize ker (a * d64 wHalf64) = r at hp ⊢
  split_ifs with hb
  · exact Or.inl rfl
  right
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
  obtain ⟨fhi, ehi, -⟩ := rn_mul fth fth ath ath (by norm_num)
  have ehi' := weaken_η ehi
  have bhi := abs_le.1 ehi'
  have a16 : |val r.1 * val r.1| ≤ 16 := (pm ath ath).trans (by norm_num)
  obtain ⟨flo, vlo⟩ := hsq r.1 fth th1 th4
  have alo : |val (sq r.1)| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, -⟩ := rn_add flo fm alo am (by norm_num)
  obtain ⟨hz, hzt⟩ := chSq_real61 hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed)
    (weaken_η ew) (weaken_η em) (weaken_η et)
  rw [hsb, chWord]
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
  have htail0 : 0 < (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := div_pos hD0 hQ
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
    have c1 := two_rpow_hi1025 hX1
    rw [hcd]; linarith only [c1, hD0]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have hT16 : T ^ 2 ≤ 4 := by nlinarith only [hT1, hT2]
  set T' := c / 2 ^ (2 * ie - 1) with hT'd
  have hy : |val (r.1 * r.1) + val (sq r.1 +
      r.2.1 * (r.1 + r.1 + r.2.1)) - T'| ≤ T ^ 2 * (17 / 20) / 2 ^ 61 + T ^ 2 / 2 ^ 74 := by
    rw [hT']
    have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, htail, htail0]
  obtain ⟨fE, vE⟩ := wE61_spec
  obtain ⟨flb, vlb⟩ := ch_zivG fhi ft fE vE (by norm_num) (by norm_num) hy
    (by rw [hT']; linarith only [htail, hT4]) (by rw [hT']; linarith only [hzt, htail, hT4])
    (by rw [hT']; linarith only [hzt, htail, hT4, abs_nonneg (val (sq r.1 +
      r.2.1 * (r.1 + r.1 + r.2.1)))])
    (by rw [hT']; linarith only [htail, hT4]) (by rw [hT']; linarith only [htail0, hT16])
    (by rw [eq_of_xor hb])
  exact shCR_scaleRN flb vlb (by rw [hT']; linarith only [htail, hT4]) (by omega) hcT (hc1.trans (by norm_num))

set_option maxRecDepth 10000 in
/-- **The big fast path** for `sinh`, `37 ≤ X ≤ 1025 - 2^-44`: the accurate path, or
`RN(2^X/2 - 2^-X/2)`. -/
theorem shBigCR_spec {E : E64eWords} {acc : BitVec 64 → Binary64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK (X / 2) (efKer64F E (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    chBigCRF E acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (chBigCRF E acc a) ∧
        val (chBigCRF E acc a) = Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2)) := by
  rw [chBigCRF_eq]
  exact shBigCRK_spec fmaSq_good hp hX0 hX1

end Mathri.Sinh
