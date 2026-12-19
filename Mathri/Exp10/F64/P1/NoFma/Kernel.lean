/-
The fast path of the binary64 `exp10_p1` without FMA (`Mathri.Exp10.e10P1nFast`) against `10^x`:
within `2` ulp on finite `|x| < 304` (`e10P1nFast_spec`), under the obligations of an instance
(`E10P1nInst`): `p0`'s (for the coefficients), the reduction's and `exp2_p1`'s table.

* `e10nEstrin_round`: Estrin's scheme without FMA (`Mathri.Exp2.nfEstrin`) on the coefficients of
  `10^z - 1`, larger than those of `2^r - 1` (`Mathri.Exp2.nfEstrin_round`) on a smaller `z`, is
  within `2^-60` of `z·(c1 + c2·z + c3·z² + c4·z³)`, as `exp10_p1`'s FMA scheme, and the
  reduction's `2^-64 + 2^-72` moves `10^z` by at most `2^-60` (`e10P1_exp_near`): `p` is within
  `3·2^-56` of `10^zt - 1`.
* The last step is `exp2_p1`'s without FMA (`Mathri.Exp2.p1nFin`): 2 ulp.
-/
module

public import Mathri.Exp10.F64.P1.NoFma.Red
public import Mathri.Exp10.F64.P1.Kernel
public import Mathri.Exp2.F64.P1.NoFma.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52)

set_option exponentiation.threshold 2000

/-- The obligations of an instance: `p0`'s (only its coefficients are read here), the reduction's
and the table's. -/
structure E10P1nInst (V : E10P1Words) (inv : ℚ) (N : ℕ) (l2l : ℚ) : Prop where
  p0 : ∃ inv0 : ℚ, ∃ M0 : ℕ, ∃ l2l0 c1 c2 c3 c4 : ℚ, E10Inst64 V.E inv0 M0 l2l0 c1 c2 c3 c4
  red : E10P1nRedInst V inv N l2l
  tab : p1TabOK V.T = true

/-- Estrin's scheme on real numbers, `p = m + q·((c2 + g) + h)`, `m ≈ r·c1`, `q ≈ r²`, `g ≈ r·c3`,
`h ≈ q·c4`: each hypothesis is one operation. -/
private theorem e10nEstrin_real {r c1 c2 c3 c4 m q g a h b w p : ℝ} (hr : |r| ≤ 58796 / 10 ^ 8)
    (h1 : |c1| ≤ 231 / 100) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 205 / 100) (h4 : |c4| ≤ 118 / 100)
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
  have hM : |r * c1| ≤ 58796 / 10 ^ 8 * (231 / 100) := pm hr h1
  have em' : |m - r * c1| ≤ 136 / 100000 / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hM hU
    linarith only [em, this]
  have hm : |m| ≤ 1359 / 1000000 := by have := abs_le_of_sub em'; linarith only [this, hM]
  -- q = r²
  have hQ : |r * r| ≤ 58796 / 10 ^ 8 * (58796 / 10 ^ 8) := pm hr hr
  have eq' : |q - r * r| ≤ 1 / 2 ^ 74 := by
    have := mul_le_mul_of_nonneg_left hQ hU
    linarith only [eq, this]
  have hq : |q| ≤ 3458 / 10 ^ 10 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- g
  have hG : |r * c3| ≤ 58796 / 10 ^ 8 * (205 / 100) := pm hr h3
  have eg' : |g - r * c3| ≤ 1 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left hG hU
    linarith only [eg, this]
  have hg : |g| ≤ 1206 / 1000000 := by have := abs_le_of_sub eg'; linarith only [this, hG]
  -- a
  have hA : |c2 + g| ≤ 266 / 100 + 1206 / 1000000 := (abs_add_le _ _).trans (add_le_add h2 hg)
  have ea' : |a - (c2 + g)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hA hU
    linarith only [ea, this]
  have ha : |a| ≤ 26613 / 10000 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- h
  have hH : |q * c4| ≤ 3458 / 10 ^ 10 * (118 / 100) := pm hq h4
  have eh' : |h - q * c4| ≤ 1 / 2 ^ 74 := by
    have := mul_le_mul_of_nonneg_left hH hU
    linarith only [eh, this]
  have hh : |h| ≤ 1 / 2000000 := by have := abs_le_of_sub eh'; linarith only [this, hH]
  -- b
  have hB : |a + h| ≤ 26613 / 10000 + 1 / 2000000 := (abs_add_le _ _).trans (add_le_add ha hh)
  have eb' : |b - (a + h)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hB hU
    linarith only [eb, this]
  have hb : |b| ≤ 26614 / 10000 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  -- w
  have hW : |q * b| ≤ 3458 / 10 ^ 10 * (26614 / 10000) := pm hq hb
  have ew' : |w - q * b| ≤ 1 / 2 ^ 72 := by
    have := mul_le_mul_of_nonneg_left hW hU
    linarith only [ew, this]
  have hw : |w| ≤ 1 / 1000000 := by have := abs_le_of_sub ew'; linarith only [this, hW]
  -- p
  have hP : |m + w| ≤ 1359 / 1000000 + 1 / 1000000 := (abs_add_le _ _).trans (add_le_add hm hw)
  have ep' : |p - (m + w)| ≤ 136 / 100000 / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hP hU
    linarith only [ep, this]
  -- the chain
  have m1 := pm eq' h4
  have eB : |b - (c2 + r * c3 + r * r * c4)| ≤
      1 / 2 ^ 51 + 1 / 2 ^ 51 + 1 / 2 ^ 62 + 1 / 2 ^ 74 + 1 / 2 ^ 74 * (118 / 100) := by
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
/-- **Estrin's scheme without FMA** on the coefficients of `10^z - 1`: finite, and within `2^-60`
of `z·(c1 + c2·z + c3·z² + c4·z³)`. -/
theorem e10nEstrin_round {z c1 c2 c3 c4 : Binary64} (fz : Fin64 z) (f1 : Fin64 c1)
    (f2 : Fin64 c2) (f3 : Fin64 c3) (f4 : Fin64 c4) (hz : |val z| ≤ 58796 / 10 ^ 8)
    (h1 : |val c1| ≤ 231 / 100) (h2 : |val c2| ≤ 266 / 100) (h3 : |val c3| ≤ 205 / 100)
    (h4 : |val c4| ≤ 118 / 100) :
    Fin64 (nfEstrin (z * c1) z c2 c3 c4) ∧
      |val (nfEstrin (z * c1) z c2 c3 c4) -
        val z * (val c1 + val c2 * val z + val c3 * val z ^ 2 + val c4 * val z ^ 3)| ≤
          1 / 2 ^ 60 := by
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul fz f1 hz1 h1 (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_mul fz fz hz1 hz1 (by norm_num)
  obtain ⟨gg, eg, ag⟩ := rn_mul fz f3 hz1 h3 (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_add f2 gg h2 ag (by norm_num)
  obtain ⟨gh, eh, ah⟩ := rn_mul gq f4 aq h4 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_add ga gh aa ah (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rn_mul gq gb aq ab (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_add gm gw am aw (by norm_num)
  exact ⟨gp, e10nEstrin_real hz h1 h2 h3 h4 (weaken_η em) (weaken_η eq) (weaken_η eg)
    (weaken_η ea) (weaken_η eh) (weaken_η eb) (weaken_η ew) (weaken_η ep)⟩

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = z·C1 + z²·((C2 + z·C3) + z²·C4)` against `10^zt - 1`. -/
private theorem e10P1nP_round {E : E10Words} {inv0 : ℚ} {M0 : ℕ} {l2l0 c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv0 M0 l2l0 c1 c2 c3 c4) {z : Binary64} (hzf : Fin64 z)
    (hz : |val z| ≤ 58796 / 10 ^ 8) {zt : ℝ} (hzt : |zt| ≤ 58795 / 10 ^ 8)
    (hd : |val z - zt| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 72) :
    Fin64 (e10P1nP E z) ∧ |val (e10P1nP E z) - ((10 : ℝ) ^ zt - 1)| ≤ 3 / 2 ^ 56 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨r1, r2, r3, r4⟩ := e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4
  obtain ⟨hL1, hL⟩ := ln10_mem
  have hL0 := log10_pos
  have hLh : Real.log 10 ≤ 2302586 / 10 ^ 6 := by
    have : (ln10Hi : ℝ) ≤ 2302586 / 10 ^ 6 := by unfold ln10Hi; norm_num
    linarith only [this, hL]
  have hLl : 2302585 / 10 ^ 6 ≤ Real.log 10 := by
    have : 2302585 / 10 ^ 6 ≤ (ln10Lo : ℝ) := by unfold ln10Lo; norm_num
    linarith only [this, hL1]
  have hL2 : Real.log 10 ^ 2 ≤ (2302586 / 10 ^ 6) ^ 2 := pow_le_pow_left₀ hL0.le hLh 2
  have hL3 : Real.log 10 ^ 3 ≤ (2302586 / 10 ^ 6) ^ 3 := pow_le_pow_left₀ hL0.le hLh 3
  have hL4 : Real.log 10 ^ 4 ≤ (2302586 / 10 ^ 6) ^ 4 := pow_le_pow_left₀ hL0.le hLh 4
  have hL2' : 0 ≤ Real.log 10 ^ 2 := by positivity
  have hL3' : 0 ≤ Real.log 10 ^ 3 := by positivity
  have hL4' : 0 ≤ Real.log 10 ^ 4 := by positivity
  have b1 : |val (d64 E.wC1)| ≤ 231 / 100 := by
    rw [v1, abs_le]; constructor <;> linarith only [(abs_le.1 r1).1, (abs_le.1 r1).2, hLh, hLl]
  have b2 : |val (d64 E.wC2)| ≤ 266 / 100 := by
    rw [v2, abs_le]; constructor <;> linarith only [(abs_le.1 r2).1, (abs_le.1 r2).2, hL2, hL2']
  have b3 : |val (d64 E.wC3)| ≤ 205 / 100 := by
    rw [v3, abs_le]; constructor <;> linarith only [(abs_le.1 r3).1, (abs_le.1 r3).2, hL3, hL3']
  have b4 : |val (d64 E.wC4)| ≤ 118 / 100 := by
    rw [v4, abs_le]; constructor <;> linarith only [(abs_le.1 r4).1, (abs_le.1 r4).2, hL4, hL4']
  obtain ⟨gp, hR⟩ := e10nEstrin_round hzf f1 f2 f3 f4 hz b1 b2 b3 b4
  rw [v1, v2, v3, v4] at hR
  have hA := e10P1Approx hz hL0.le hLh r1 r2 r3 r4
  have hN := e10P1_exp_near hzt hd
  have e10 : (10 : ℝ) ^ val z = Real.exp (val z * Real.log 10) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  refine ⟨gp, ?_⟩
  have e : val (e10P1nP E z) - ((10 : ℝ) ^ zt - 1) =
      (val (e10P1nP E z) - val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) +
        (val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) -
          (Real.exp (val z * Real.log 10) - 1)) +
        ((10 : ℝ) ^ val z - (10 : ℝ) ^ zt) := by rw [e10]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hR' : |val (e10P1nP E z) - val z * (c1 + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤
      1 / 2 ^ 60 := hR
  linarith only [hR', hA, hN]

set_option maxHeartbeats 1000000 in
/-- **The fast path without FMA** is within 2 ulp of `10^x` on finite `|x| < 304`. -/
theorem e10P1nFast_spec {V : E10P1Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hI : E10P1nInst V inv N l2l) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    Fin64 (e10P1nFast V x) ∧
      |val (e10P1nFast V x) - (10 : ℝ) ^ val x| ≤ 2 * ulp ((10 : ℝ) ^ val x) := by
  obtain ⟨inv0, M0, l2l0, c1, c2, c3, c4, hI0⟩ := hI.p0
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := e10P1n_red hI.red hx hxa
  set s := x * d64 V.wInv + d64 wSH52 with hsd
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set z := e10P1nZ V x with hzd'
  set L := Real.log 2 / Real.log 10 with hLd
  obtain ⟨-, g2⟩ := log2_10_mem
  set zt := val x - n * L / 256 with hztd
  have hz : |val z| ≤ 58796 / 10 ^ 8 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := e10P1nP_round hI0 hzf hz hzt hzd
  -- R = zt·log2 10
  set R := zt * (Real.log 10 / Real.log 2) with hRd
  have h2R : (2 : ℝ) ^ R = (10 : ℝ) ^ zt := by rw [hRd, exp10_eq_two_rpow]
  have hR : |R| ≤ 1 / 400 := by
    have hg : 0 < Real.log 10 / Real.log 2 := by linarith only [log2_10_mem.1]
    rw [hRd, abs_mul, abs_of_pos hg]
    have := mul_le_mul hzt g2.le hg.le (by norm_num)
    linarith only [this]
  rw [← h2R] at hp
  obtain ⟨fy, hy⟩ := p1nFin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp hR hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + R = val x * (Real.log 10 / Real.log 2) := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    have h10 : Real.log 10 ≠ 0 := ne_of_gt log10_pos
    have h2 : Real.log 2 ≠ 0 := ne_of_gt Mathri.Real.log2_pos
    rw [hRd, hztd, hLd, this]; field_simp; ring
  rw [hxe, ← exp10_eq_two_rpow] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp10
