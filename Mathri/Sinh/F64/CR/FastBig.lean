/-
The big fast path of the correctly rounded binary64 `cosh` (`Mathri.Sinh.chBigCRF`): the pair
`(hi, t)` of `p0`'s big path is within `2^-58` of `T²` (`Mathri.Sinh.chSq_real`), and `T²` within
`2^-74` below `T' = c/2^(2·ie - 1)`, `c = 2^X/2 + 2^-X/2`, with `|t| ≤ 2^-6·T²` (`chSq_t`); Ziv's
test (`Mathri.Sinh.ch_ziv`) passes only on `RN(T')`, and the word scales it to `RN(c)`
(`chScaleRN`, `chBigCR_spec`).
-/
import Mathri.Sinh.F64.CR.FastFn
import Mathri.Sinh.F64.Kernel

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The low part of the square is small. -/
theorem chSq_t {T th fl hi lo d w m t : ℝ} (hT1 : 1 / 2 ≤ T) (hT2 : T ≤ 2)
    (hv : |th + fl - T| ≤ 44 / 2 ^ 69 * T) (hfl : |fl| ≤ T / 2 ^ 12) (hlo : lo = th * th - hi)
    (hhi : |hi - th * th| ≤ 1 / 9007199254740992 * |th * th| + 1 / 2 ^ 200)
    (hd : |d - (th + th)| ≤ 1 / 9007199254740992 * |th + th| + 1 / 2 ^ 200)
    (hw : |w - (d + fl)| ≤ 1 / 9007199254740992 * |d + fl| + 1 / 2 ^ 200)
    (hm : |m - fl * w| ≤ 1 / 9007199254740992 * |fl * w| + 1 / 2 ^ 200)
    (ht : |t - (lo + m)| ≤ 1 / 9007199254740992 * |lo + m| + 1 / 2 ^ 200) :
    |t| ≤ T ^ 2 / 2 ^ 6 := by
  have hv' := abs_le.1 hv
  have hfl' := abs_le.1 hfl
  have th0 : 0 ≤ th := by linarith only [hv'.1, hfl'.2, hT1]
  have th3 : th ≤ 3 := by linarith only [hv'.2, hfl'.1, hT2]
  have a1 : |th * th| ≤ 9 := by
    rw [abs_of_nonneg (mul_nonneg th0 th0)]; nlinarith only [th0, th3]
  have a2 : |th + th| ≤ 6 := by rw [abs_of_nonneg (by linarith only [th0])]; linarith only [th3]
  have bl : |lo| ≤ 9 / 9007199254740992 + 1 / 2 ^ 200 := by
    rw [hlo, show th * th - hi = -(hi - th * th) by ring, abs_neg]; linarith only [hhi, a1]
  have bd := abs_le.1 hd
  have bfl : |fl| ≤ 1 / 2 ^ 11 := by linarith only [hfl, hT2]
  have a3 : |d + fl| ≤ 8 := by
    rw [abs_le]; have c1 := abs_le.1 a2; have c2 := abs_le.1 bfl
    constructor <;> linarith only [bd.1, bd.2, a2, c1.1, c1.2, c2.1, c2.2]
  have bw := abs_le.1 hw
  have bw8 : |w| ≤ 9 := by
    rw [abs_le]; have c1 := abs_le.1 a2; have c2 := abs_le.1 bfl
    constructor <;> linarith only [bw.1, bw.2, bd.1, bd.2, a2, a3, c1.1, c1.2, c2.1, c2.2]
  have a4 : |fl * w| ≤ |fl| * 9 := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left bw8 (abs_nonneg _)
  have bm := abs_le.1 hm
  have a6 : |lo + m| ≤ 1 / 2 ^ 48 + 10 * |fl| := by
    have c1 := abs_le.1 a4; have c2 := abs_le.1 bl
    rw [abs_le]; constructor <;> linarith only [c1.1, c1.2, c2.1, c2.2, bm.1, bm.2, a4, abs_nonneg fl]
  have c1 := abs_le_of_sub ht
  have hTT : T ≤ 2 * T ^ 2 := by nlinarith only [hT1]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  linarith only [c1, a6, hfl, hTT, hT4, abs_nonneg (lo + m)]

set_option maxRecDepth 100000 in
/-- `RN(T')·2^k` by the word is `RN(T'·2^k)`, below the overflow threshold. -/
theorem chScaleRN {lb : Binary64} {T' c : ℝ} {k : ℤ} (flb : Fin64 lb)
    (vlb : val lb = Model.roundAt fmt T') (hT1 : 1 / 4 ≤ T') (hk : 0 ≤ k) (hc : c = T' * 2 ^ k)
    (hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) = Model.roundAt fmt c := by
  have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_zpow₀ (by norm_num) hk
  have m4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 := le_trans m1022_le (by norm_num)
  have hT0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T'| := by
    rw [abs_of_pos (by linarith only [hT1])]; exact m4.trans hT1
  have hc0 : 1 / 4 ≤ c := by rw [hc]; nlinarith only [hT1, hQ1]
  have h2x : (2 : ℝ) ^ (-1022 : ℤ) ≤ |T' * 2 ^ k| := by
    rw [← hc, abs_of_pos (by linarith only [hc0])]; exact m4.trans hc0
  have hs := roundAt_mul_two_zpow k hT0 h2x
  rw [← hc] at hs
  have hlb : (2 : ℝ) ^ (-1022 : ℤ) ≤ val lb := by
    rw [vlb]
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    have := roundAt_ge_pow (j := -2) (w := T') (by norm_num) (by rw [e]; linarith only [hT1])
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) this
  have hR1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ Model.roundAt fmt c := by
    have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
    have := roundAt_ge_pow (j := -2) (w := c) (by norm_num) (by rw [e]; linarith only [hc0])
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
/-- **The big fast path**, for `37 ≤ X ≤ 1025 - 2^-44`: the accurate path, or
`RN(2^X/2 + 2^-X/2)`. -/
theorem chBigCR_spec {E : E64eWords} {acc : BitVec 64 → Binary64} {a : Binary64} {X : ℝ}
    (hp : E64KerOK (X / 2) (efKer64 E (a * d64 wHalf64))) (hX0 : 37 ≤ X)
    (hX1 : X ≤ 1025 - 1 / 2 ^ 44) :
    chBigCRF E acc a = acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ∨
      (Fin64 (chBigCRF E acc a) ∧
        val (chBigCRF E acc a) = Model.roundAt fmt ((2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2)) := by
  unfold chBigCRF chZivF chScaleK
  simp only
  generalize efKer64 E (a * d64 wHalf64) = r at hp ⊢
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
  have flo : Fin64 (ExecFloat.Binary.fma r.1 r.1 (-(r.1 * r.1))) := fma_fin fth fth (neg_fin fhi)
    (by
      rw [val_neg fhi]
      refine le_2_1023 ?_
      rw [abs_le]; have c := abs_le.1 a16; constructor <;> linarith only [bhi.1, bhi.2, a16, c.1, c.2])
  have glo : OnGrid (val r.1 * val r.1 + val (-(r.1 * r.1))) := by
    rw [val_neg fhi, mul_val fhi]
    have hb : (2 : ℝ) ^ (-2 : ℤ) ≤ |val r.1| := by
      rw [abs_of_pos (by linarith only [th1])]; norm_num; linarith only [th1]
    have := onGrid_neg (mul_err_onGrid (onGrid_val fth) (onGrid_val fth) hb hb (by norm_num))
    rw [neg_sub] at this
    rw [← sub_eq_add_neg]; exact this
  have vlo : val (ExecFloat.Binary.fma r.1 r.1 (-(r.1 * r.1))) = val r.1 * val r.1 - val (r.1 * r.1) := by
    rw [fma_exact flo glo, val_neg fhi]; ring
  have alo : |val (ExecFloat.Binary.fma r.1 r.1 (-(r.1 * r.1)))| ≤ 1 := by
    rw [vlo, abs_le]; constructor <;> linarith only [bhi.1, bhi.2, a16]
  obtain ⟨fd, ed, ad⟩ := rn_add fth fth ath ath (by norm_num)
  obtain ⟨fw, ew, aw⟩ := rn_add fd ffl ad afl (by norm_num)
  obtain ⟨fm, em, am⟩ := rn_mul ffl fw afl aw (by norm_num)
  obtain ⟨ft, et, -⟩ := rn_add flo fm alo am (by norm_num)
  have hz := chSq_real hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed) (weaken_η ew)
    (weaken_η em) (weaken_η et)
  have hzt := chSq_t hT1 (by linarith only [hT2]) herr hfl vlo ehi' (weaken_η ed) (weaken_η ew)
    (weaken_η em) (weaken_η et)
  rw [hsb, chWord]
  have hQ := two_zpow_pos (2 * ie)
  have hD0 := Mathri.Real.two_rpow_pos (-X)
  have hX2 : (2 : ℝ) ^ X = T ^ 2 * 2 ^ (2 * ie) := by
    rw [show X = X / 2 + X / 2 by ring, Mathri.Real.two_rpow_add, hX, two_mul,
      zpow_add₀ (by norm_num)]
    ring
  set c := (2 : ℝ) ^ X / 2 + (2 : ℝ) ^ (-X) / 2 with hcd
  have hT' : c / 2 ^ (2 * ie - 1) = T ^ 2 + (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := by
    rw [hcd, hX2, zpow_sub_one_eq]; field_simp
  have hQ1 := two_zpow_pos (2 * ie - 1)
  have hcT : c = c / 2 ^ (2 * ie - 1) * 2 ^ (2 * ie - 1) := by rw [div_mul_cancel₀ _ hQ1.ne']
  have htail : (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) ≤ T ^ 2 / 2 ^ 74 := by
    rw [div_le_div_iff₀ hQ (by norm_num), ← hX2]; exact two_rpow_tail hX0
  have htail0 : 0 < (2 : ℝ) ^ (-X) / 2 ^ (2 * ie) := div_pos hD0 hQ
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) + 1 / 2 := by
    have c1 := two_rpow_hi1025 hX1
    have c2 : (2 : ℝ) ^ (-X) ≤ 2 ^ (0 : ℤ) := two_rpow_zpow (by push_cast; linarith only [hX0])
    rw [zpow_zero] at c2
    rw [hcd]; linarith only [c1, c2]
  have hT4 : 1 / 4 ≤ T ^ 2 := by nlinarith only [hT1]
  have hT16 : T ^ 2 ≤ 4 := by nlinarith only [hT1, hT2]
  set T' := c / 2 ^ (2 * ie - 1) with hT'd
  have hy : |val (r.1 * r.1) + val (ExecFloat.Binary.fma r.1 r.1 (-(r.1 * r.1)) +
      r.2.1 * (r.1 + r.1 + r.2.1)) - T'| ≤ T ^ 2 / 2 ^ 58 + T ^ 2 / 2 ^ 74 := by
    rw [hT']
    have := abs_le.1 hz
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, htail, htail0]
  obtain ⟨fE, vE⟩ := wE56_spec
  obtain ⟨flb, vlb⟩ := ch_ziv fhi ft fE vE hy
    (by rw [hT']; linarith only [htail0, hT4]) (by rw [hT']; linarith only [hzt, htail0, hT4])
    (by rw [hT']; linarith only [htail0, hT4]) (by rw [hT']; linarith only [htail, hT16, hT4])
    (by rw [eq_of_xor hb])
  exact chScaleRN flb vlb (by rw [hT']; linarith only [htail0, hT4]) (by omega) hcT hc1

end Mathri.Sinh
