/-
The fast path of the binary64 `exp2_p1` without FMA (`Mathri.Exp2.p1nFast`) against `2^x`: within
`2` ulp on finite `|x| < 1012` (`p1nFast_spec`), under `exp2_p1`'s obligations (`P1Inst`).

* `nfEstrin_round`: Estrin's scheme without FMA, `m + r²·((c2 + r·c3) + r²·c4)` with `m ≈ r·c1`,
  is within `2^-60` of `r·(c1 + c2·r + c3·r² + c4·r³)` for `|r| ≤ 1/512` and `|c1| ≤ 1`,
  `|c2| ≤ 1/2`, `|c3| ≤ 1/5`, `|c4| ≤ 1/20` (shared with `exp_p1` without FMA): the roundings of
  `m` and of the last sum, each below `2^-62`, dominate. That is the bound of the FMA scheme
  (`p1Q_real`), so `p` is again within `3·2^-56` of `2^r - 1`.
* `p1nFin`: `t + RN(t·p)` in place of `fma(t, p, t)`. `|t·p| < 2^(k-7)`, so its rounding adds at
  most `2^(k-61)`, within the slack of `exp2_p1`'s last step (`p1Fin_of`): 2 ulp.
-/
module

public import Mathri.Exp2.F64.P1.NoFma.Fn
public import Mathri.Exp2.F64.P1.Kernel
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Estrin's scheme without FMA -/

/-- The rounding error of `p = m + q·((c2 + g) + q·c4)`, `q = RN(r·r)`, `g = RN(r·c3)`, on real
numbers: each hypothesis is one operation. -/
private theorem nfEstrin_real {r c1 c2 c3 c4 m q g a h b w p : ℝ} (hr : |r| ≤ 1 / 512)
    (h1 : |c1| ≤ 1) (h2 : |c2| ≤ 1 / 2) (h3 : |c3| ≤ 1 / 5) (h4 : |c4| ≤ 1 / 20)
    (em : |m - r * c1| ≤ 1 / 9007199254740992 * |r * c1| + 1 / 2 ^ 200)
    (eq : |q - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (eg : |g - r * c3| ≤ 1 / 9007199254740992 * |r * c3| + 1 / 2 ^ 200)
    (ea : |a - (c2 + g)| ≤ 1 / 9007199254740992 * |c2 + g| + 1 / 2 ^ 200)
    (eh : |h - q * c4| ≤ 1 / 9007199254740992 * |q * c4| + 1 / 2 ^ 200)
    (eb : |b - (a + h)| ≤ 1 / 9007199254740992 * |a + h| + 1 / 2 ^ 200)
    (ew : |w - q * b| ≤ 1 / 9007199254740992 * |q * b| + 1 / 2 ^ 200)
    (ep : |p - (m + w)| ≤ 1 / 9007199254740992 * |m + w| + 1 / 2 ^ 200) :
    |p - r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤ 1 / 2 ^ 60 := by
  have hU : (0 : ℝ) ≤ 1 / 9007199254740992 := by norm_num
  -- m
  have hM : |r * c1| ≤ 1 / 512 * 1 := pm hr h1
  have em' : |m - r * c1| ≤ 1 / 512 / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hM hU
    linarith only [em, this]
  have hm : |m| ≤ 1 / 511 := by have := abs_le_of_sub em'; linarith only [this, hM]
  -- q = r²
  have hQ : |r * r| ≤ 1 / 512 * (1 / 512) := pm hr hr
  have eq' : |q - r * r| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left hQ hU
    linarith only [eq, this]
  have hq : |q| ≤ 1 / 262000 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- g
  have hG : |r * c3| ≤ 1 / 512 * (1 / 5) := pm hr h3
  have eg' : |g - r * c3| ≤ 1 / 2 ^ 64 := by
    have := mul_le_mul_of_nonneg_left hG hU
    linarith only [eg, this]
  have hg : |g| ≤ 1 / 2559 := by have := abs_le_of_sub eg'; linarith only [this, hG]
  -- a
  have hA : |c2 + g| ≤ 1 / 2 + 1 / 2559 := (abs_add_le _ _).trans (add_le_add h2 hg)
  have ea' : |a - (c2 + g)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hA hU
    linarith only [ea, this]
  have ha : |a| ≤ 501 / 1000 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- h
  have hH : |q * c4| ≤ 1 / 262000 * (1 / 20) := pm hq h4
  have eh' : |h - q * c4| ≤ 1 / 2 ^ 75 := by
    have := mul_le_mul_of_nonneg_left hH hU
    linarith only [eh, this]
  have hh : |h| ≤ 1 / 5000000 := by have := abs_le_of_sub eh'; linarith only [this, hH]
  -- b
  have hB : |a + h| ≤ 501 / 1000 + 1 / 5000000 := (abs_add_le _ _).trans (add_le_add ha hh)
  have eb' : |b - (a + h)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hB hU
    linarith only [eb, this]
  have hb : |b| ≤ 502 / 1000 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  -- w
  have hW : |q * b| ≤ 1 / 262000 * (502 / 1000) := pm hq hb
  have ew' : |w - q * b| ≤ 1 / 2 ^ 71 := by
    have := mul_le_mul_of_nonneg_left hW hU
    linarith only [ew, this]
  have hw : |w| ≤ 1 / 490000 := by have := abs_le_of_sub ew'; linarith only [this, hW]
  -- p
  have hP : |m + w| ≤ 1 / 511 + 1 / 490000 := (abs_add_le _ _).trans (add_le_add hm hw)
  have ep' : |p - (m + w)| ≤ 1 / 510 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP hU
    linarith only [ep, this]
  -- the chain
  have m1 := pm eq' h4
  have eB : |b - (c2 + r * c3 + r * r * c4)| ≤
      1 / 2 ^ 53 + 1 / 2 ^ 53 + 1 / 2 ^ 64 + 1 / 2 ^ 75 + 1 / 2 ^ 70 * (1 / 20) := by
    have e : b - (c2 + r * c3 + r * r * c4) = (b - (a + h)) + (a - (c2 + g)) + (g - r * c3) +
        (h - q * c4) + (q - r * r) * c4 := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add eb' ea')) eg'))
      eh')) m1)
  have m2 := pm eq' hb
  have m3 := pm hQ eB
  have e : p - r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
      (p - (m + w)) + (m - r * c1) + (w - q * b) + (q - r * r) * b +
        r * r * (b - (c2 + r * c3 + r * r * c4)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ep' em')) ew')) m2))
    m3).trans ?_)
  norm_num

set_option maxHeartbeats 1000000 in
/-- **Estrin's scheme without FMA**, for `m ≈ r·c1`: finite, and within `2^-60` of
`r·(c1 + c2·r + c3·r² + c4·r³)`. -/
theorem nfEstrin_round {m r c2 c3 c4 : Binary64} {c1 : ℝ} (fm : Fin64 m) (fr : Fin64 r)
    (f2 : Fin64 c2) (f3 : Fin64 c3) (f4 : Fin64 c4) (hr : |val r| ≤ 1 / 512) (h1 : |c1| ≤ 1)
    (h2 : |val c2| ≤ 1 / 2) (h3 : |val c3| ≤ 1 / 5) (h4 : |val c4| ≤ 1 / 20)
    (em : |val m - val r * c1| ≤ u * |val r * c1| + η) (hm : |val m| ≤ 1) :
    Fin64 (nfEstrin m r c2 c3 c4) ∧
      |val (nfEstrin m r c2 c3 c4) -
        val r * (c1 + val c2 * val r + val c3 * val r ^ 2 + val c4 * val r ^ 3)| ≤ 1 / 2 ^ 60 := by
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_mul fr fr hr1 hr1 (by norm_num)
  obtain ⟨gg, eg, ag⟩ := rn_mul fr f3 hr1 h3 (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_add f2 gg h2 ag (by norm_num)
  obtain ⟨gh, eh, ah⟩ := rn_mul gq f4 aq h4 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_add ga gh aa ah (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rn_mul gq gb aq ab (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_add fm gw hm aw (by norm_num)
  exact ⟨gp, nfEstrin_real hr h1 (by linarith only [h2]) (by linarith only [h3])
    (by linarith only [h4]) (weaken_η em) (weaken_η eq) (weaken_η eg) (weaken_η ea) (weaken_η eh)
    (weaken_η eb) (weaken_η ew) (weaken_η ep)⟩

/-! ## The polynomial -/

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p` against `2^r - 1`. -/
private theorem p1nP_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P1Inst W T c1 c2 c3 c4) {r : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 512) :
    Fin64 (p1nP W r) ∧ |val (p1nP W r) - ((2 : ℝ) ^ val r - 1)| ≤ 3 / 2 ^ 56 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 1 := by rw [v1]; linarith only [r1]
  have b2 : |val (d64 W.wC2)| ≤ 1 / 2 := by rw [v2]; linarith only [r2]
  have b3 : |val (d64 W.wC3)| ≤ 1 / 5 := by rw [v3]; linarith only [r3]
  have b4 : |val (d64 W.wC4)| ≤ 1 / 20 := by rw [v4]; linarith only [r4]
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨gm, em, -⟩ := rn_mul hrf f1 hr1 b1 (by norm_num)
  have hm : |val (r * d64 W.wC1)| ≤ 1 := by
    have h0 : |val r * val (d64 W.wC1)| ≤ 1 / 512 * 1 := pm hr b1
    have := abs_le_of_sub (weaken_η em)
    have h5 : 1 / 9007199254740992 * |val r * val (d64 W.wC1)| ≤ 1 / 9007199254740992 * 1 :=
      mul_le_mul_of_nonneg_left (h0.trans (by norm_num)) (by norm_num)
    linarith only [this, h0, h5]
  obtain ⟨gp, hR⟩ := nfEstrin_round gm hrf f2 f3 f4 hr b1 b2 b3 b4 em hm
  rw [v1, v2, v3, v4] at hR
  have hA := p1Approx hI.poly hr
  refine ⟨gp, ?_⟩
  have e : val (p1nP W r) - ((2 : ℝ) ^ val r - 1) =
      (val (p1nP W r) - val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3)) +
        (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add hR hA).trans (by norm_num)

/-! ## The last step -/

set_option maxHeartbeats 1000000 in
/-- **The last step without FMA**: `t + RN(t·p)` for `t = 2^k·h`, `h ≈ 2^(j/256)` and
`p ≈ 2^R - 1`, within 2 ulp of `2^(k + j/256 + R)`. -/
theorem p1nFin {t p : Binary64} {k : ℤ} {j : ℕ} {h R : ℝ} (hk1 : -1012 ≤ k) (hk2 : k ≤ 1020)
    (hj : j < 256) (ft : Fin64 t) (hvt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1995 / 1000)
    (h0 : j = 0 → h = 1) (hT : |h - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h / 2 ^ 53)
    (fp : Fin64 p) (hR : |R| ≤ 1 / 400) (hp : |val p - ((2 : ℝ) ^ R - 1)| ≤ 3 / 2 ^ 56) :
    Fin64 (t + t * p) ∧
      |val (t + t * p) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| ≤
        2 * ulp ((2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)) := by
  obtain ⟨hpa, hVa⟩ := p1Fin_V hvt h1 h2 hR hp
  set s : ℝ := 2 ^ k with hsd
  have hs : 0 < s := two_zpow_pos k
  have hk7 : (2 : ℝ) ^ (k - 8 + 1) = s / 128 := by
    rw [hsd, show k - 8 + 1 = k - 7 by ring, zpow_sub₀ (by norm_num)]; norm_num
  -- P = RN(t·p)
  have hta : |val t| ≤ 1995 / 1000 * s := by
    rw [hvt, abs_mul, abs_of_pos hs, abs_of_nonneg (by linarith only [h1])]
    exact mul_le_mul_of_nonneg_right h2 hs.le
  have hTP : |val t * val p| ≤ s / 128 := by
    have := pm hta hpa; linarith only [this, hs]
  have hk1023 : s ≤ 2 ^ (1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
  have h1020 : (2 : ℝ) ^ (1020 : ℤ) * 2 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have fP : Fin64 (t * p) := mul_fin ft fp (by linarith only [hTP, hk1023, h1020, hs])
  have eP : |val (t * p) - val t * val p| ≤ 2 ^ (k - 8 - 53) + η := by
    rw [mul_val fP]; exact rnd_binade _ (k - 8) (by omega) (by rw [hk7]; exact hTP)
  have e61 : (2 : ℝ) ^ (k - 8 - 53) = s / 2 ^ 61 := by
    rw [hsd, show k - 8 - 53 = k - 61 by ring, zpow_sub₀ (by norm_num)]; norm_num
  have hη : η ≤ s / 2 ^ 63 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (k - 63) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num)] at this; norm_num at this ⊢; exact this
  rw [e61] at eP
  -- y = RN(t + P)
  have hS : |val t + val (t * p)| ≤ 2 ^ (k + 1) := by
    have e : val t + val (t * p) = (val t * val p + val t) + (val (t * p) - val t * val p) := by ring
    rw [e, zpow_add₀ (by norm_num), zpow_one, ← hsd]
    refine (abs_add_le _ _).trans ?_
    linarith only [hVa, eP, hη, hs]
  have fy : Fin64 (t + t * p) := add_fin ft fP (hS.trans (zpow_le_zpow_right₀ (by norm_num)
    (by omega)))
  have hy0 : |val (t + t * p) - (val t + val (t * p))| ≤ 2 ^ (k - 53) + η := by
    rw [add_val fy]; exact rnd_binade _ k (by omega) hS
  have e53 : (2 : ℝ) ^ (k - 53) = s / 2 ^ 53 := by rw [hsd, zpow_sub₀ (by norm_num)]; norm_num
  rw [e53] at hy0
  refine ⟨fy, p1Fin_of hj hvt h2 h0 hT hR hp ?_⟩
  have e : val (t + t * p) - (val t * val p + val t) =
      (val (t + t * p) - (val t + val (t * p))) + (val (t * p) - val t * val p) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hy0, eP, hη, hs]

/-! ## The fast path -/

set_option maxHeartbeats 1000000 in
/-- **The fast path without FMA** is within 2 ulp of `2^x` on finite `|x| < 1012`. -/
theorem p1nFast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P1Inst W T c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 (p1nFast W T x) ∧
      |val (p1nFast W T x) - (2 : ℝ) ^ val x| ≤ 2 * ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 (x + d64 wSH44)) n hn1 hn2 hmod
  set r := x - (x + d64 wSH44 - d64 wSH44) with hrd
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  obtain ⟨fp, hp⟩ := p1nP_round hI hrf hr
  obtain ⟨fy, hy⟩ := p1nFin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp
    (hr.trans (by norm_num)) hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + val r = val x := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hrv, this]; ring
  rw [hxe] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp2
