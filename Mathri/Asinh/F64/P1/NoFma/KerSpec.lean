/-
The FMA-free kernel of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1` (`Mathri.Asinh.lnP1N`)
against `y = log(th + tl) + e·log 2`: within `1.86u·|y|` (`lnP1N_spec`), as `Mathri.Asinh.lnP1_spec`,
on the data of `mathri_log_p1`. `w` is `Mathri.Log2.lq64n_w`'s, within `u·|w*| + 2^-71` of `w*`
(exactly `z - 1` where `R = 1`), the tail `Mathri.Log2.lq64nTail_spec`'s, `lo = RN(RN(kf·CL) + Ll)`
within `2^-80` of `K·CL + Ll` (exactly `0` where `K = 0` and `R = 1`).
-/
module

public import Mathri.Asinh.F64.P1.NoFma.Kernel
public import Mathri.Log2.F64.P1.Core
import Mathri.Asinh.F64.P1.NoFma.ErrCase
import Mathri.Log2.F64.P1.NoFma.Red
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `lo = RN(RN(kf·CL) + Ll)` within `2^-80` of `K·CL + Ll`, and `0` where `K = 0`, `Ll = 0`. -/
private theorem lnLoN_spec {kf cL lL : Binary64} {K cl ll : ℝ} (fk : Fin64 kf) (fc : Fin64 cL)
    (fl : Fin64 lL) (vk : val kf = K) (vc : val cL = cl) (vl : val lL = ll)
    (hKb : |K| ≤ 1100) (hcl : |cl| ≤ 1 / 2 ^ 40) (hll : |ll| ≤ 1 / 2 ^ 43) :
    Fin64 (kf * cL + lL) ∧ |val (kf * cL + lL) - (K * cl + ll)| ≤ 1 / 2 ^ 80 ∧
      |val (kf * cL + lL)| ≤ |K| / 2 ^ 39 + 1 / 2 ^ 42 ∧
      (K = 0 → ll = 0 → val (kf * cL + lL) = 0) := by
  have hKc : |K * cl| ≤ 1100 / 2 ^ 40 := by
    rw [abs_mul]; have := mul_le_mul hKb hcl (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fm, em, -⟩ := mul_step fk fc (B := 1) (by rw [vk, vc]; exact hKc.trans (by norm_num))
    (by norm_num)
  rw [vk, vc] at em
  have bm : |val (kf * cL)| ≤ 1101 / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val (kf * cL)) (K * cl)
    have h2 := mul_le_mul_of_nonneg_left hKc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, em, h2, hKc]
  have fs : Fin64 (kf * cL + lL) := add_fin fm fl (big4096 (by
    rw [vl]; have := abs_add_le (val (kf * cL)) ll; linarith only [this, bm, hll]))
  have es := rn64 (val (kf * cL) + val lL)
  rw [← add_val fs, vl] at es
  have e1 : val (kf * cL + lL) - (K * cl + ll) =
      (val (kf * cL + lL) - (val (kf * cL) + ll)) + (val (kf * cL) - K * cl) := by ring
  have hml : |val (kf * cL) + ll| ≤ 1101 / 2 ^ 40 + 1 / 2 ^ 43 := by
    have := abs_add_le (val (kf * cL)) ll; linarith only [this, bm, hll]
  have h2 := mul_le_mul_of_nonneg_left hml (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have h3 := mul_le_mul_of_nonneg_left hKc (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hE : |val (kf * cL + lL) - (K * cl + ll)| ≤ 1 / 2 ^ 80 := by
    rw [e1]
    have := abs_add_le (val (kf * cL + lL) - (val (kf * cL) + ll)) (val (kf * cL) - K * cl)
    linarith only [this, es, em, h2, h3]
  refine ⟨fs, hE, ?_, fun hK0 hl0 => ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (kf * cL + lL)) (K * cl + ll)
    have h4 := abs_add_le (K * cl) ll
    rw [abs_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left hcl (abs_nonneg K)
    have hk0 := abs_nonneg K
    linarith only [this, hE, h4, h5, hll, hk0]
  · have hg0 : OnGrid (val kf * val cL) := by
      rw [vk, hK0, zero_mul]; simpa using onGrid_int 0 (by norm_num)
    have vm : val (kf * cL) = 0 := by rw [mul_exact fm hg0, vk, hK0, zero_mul]
    have hg1 : OnGrid (val (kf * cL) + val lL) := by
      rw [vm, vl, hl0, add_zero]; simpa using onGrid_int 0 (by norm_num)
    rw [add_exact fs hg1, vm, vl, hl0, add_zero]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- **The kernel without FMA**: within `1.86u·|y|` of `y = log(th + tl) + e·log 2`. -/
theorem lnP1N_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th tl off : Binary64}
    (fth : Fin64 th) (ftl : Fin64 tl) (foff : Fin64 off) {e : ℕ} (he : e ≤ 2)
    (hoff : val off = 1024 - e) (h1 : 1 ≤ val th) (hth : val th ≤ 2 ^ 1023)
    (hsm : val tl = 0 ∨ val th ≤ 2 ^ 60) (htl : |val tl| ≤ val th / 2 ^ 48)
    (hY28 : 1 / 2 ^ 28 ≤ Real.log (val th + val tl)) :
    Fin64 (lnP1N P th tl off) ∧
      |val (lnP1N P th tl off) - (Real.log (val th + val tl) + e * Real.log 2)| ≤
        186 / 100 * (1 / 2 ^ 53) * |Real.log (val th + val tl) + e * Real.log 2| := by
  obtain ⟨-, ⟨fCL, vCL⟩, -⟩ := hI.words
  obtain ⟨-, -, -, hcl, hCL⟩ := lq64Base_spec hI.base
  rw [baseL_false, div_one] at hCL
  have hth0 : 0 < val th := by linarith only [h1]
  obtain ⟨q, z, r, lh, ll, hkk, hq1024, -, hz7, hz141, hzx, fZ, vZ, hr0, hr15, hlh, hll, hlam,
    fR, vR, fLl, vLl, hkf, hkv, hKb, fs, vs, hwsb, hone, hother⟩ :=
    lnHeadN_spec hI fth foff he hoff h1
  rw [lnP1N_eq]
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hq2047 := lnP1_qmax hz7 hzx hth
  set k : ℤ := (q : ℤ) - 1024 with hkd
  set K : ℤ := k + e with hKd
  set ws := z * r - 1 with hwsd
  -- `w`
  have hr6 : 6 / 10 ≤ r := by
    have := (abs_le.1 hwsb).1
    by_contra hc
    have hc' : r < 6 / 10 := lt_of_not_ge hc
    nlinarith only [this, hc', hz141, hz7, hr0]
  obtain ⟨fw, ew, hw0, hwone⟩ := lq64n_w fZ fR (by rw [vZ]; exact hz7)
    (by rw [vZ]; linarith only [hz141]) (by rw [vR]; exact hr6) (by rw [vR]; exact hr15)
    (by rw [vZ, vR]; exact hwsb)
  rw [vZ, vR] at ew hwone
  change Fin64 (lnWP1N P th) at fw
  change |val (lnWP1N P th) - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71 at ew
  change val (lnWP1N P th) = 0 ∨ 1 / 2 ^ 200 ≤ |val (lnWP1N P th)| at hw0
  change r = 1 → val (lnWP1N P th) = z - 1 at hwone
  set w := lnWP1N P th
  set kf := lnKf th off
  set s := lnSN P th off
  have hwm : -(1 / 69) ≤ val w ∧ val w ≤ 1 / 54 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2.2
      rw [hwone hr1]; rw [hwsd, hr1, mul_one] at this; exact this
    · have h1 := (hother hr1).1
      have := abs_sub_abs_le_abs_sub (val w) ws
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have h3 : |val w| ≤ 1 / 255 := by linarith only [this, ew, h1, h2]
      exact ⟨by linarith only [(abs_le.1 h3).1], by linarith only [(abs_le.1 h3).2]⟩
  have hwb : |val w| ≤ 1 / 54 := abs_le.2 ⟨by linarith only [hwm.1], hwm.2⟩
  -- `lo`
  obtain ⟨flo, elo, hlob, hlo0⟩ := lnLoN_spec hkf fCL fLl hkv vCL vLl hKb hcl hll
  change Fin64 (lnLoN P th off) at flo
  change |val (lnLoN P th off) - (K * cl + ll)| ≤ 1 / 2 ^ 80 at elo
  change |val (lnLoN P th off)| ≤ |(K : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42 at hlob
  change (K : ℝ) = 0 → ll = 0 → val (lnLoN P th off) = 0 at hlo0
  set lo := lnLoN P th off
  -- `sc = 2^-k`, `d`, `e`
  have fsc : Fin64 (lnSc th) := lnP1_scF hkk hq1024 hq2047
  set sc := lnSc th
  have h2k : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) _
  have hthz : val th = z * 2 ^ k := by rw [← hzx]
  have hδb : |val tl / val th| ≤ 1 / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hth0, div_le_iff₀ hth0]; linarith only [htl]
  have h1ws : 0 < 1 + ws := by rw [hwsd]; nlinarith only [hz0, hr0]
  obtain ⟨tlz, htlz, htlzb, hAb, hDeq⟩ : ∃ tlz : ℝ, val tl * val sc = tlz ∧ |tlz| ≤ 1 / 2 ^ 46 ∧
      |tlz * r| ≤ 1 / 2 ^ 47 ∧ tlz * r / (1 + ws) = val tl / val th := by
    rcases hsm with h0 | h60
    · refine ⟨0, by rw [h0, zero_mul], by norm_num, by norm_num, by rw [h0]; simp⟩
    obtain ⟨-, vsc⟩ : Fin64 (lnSc th) ∧ val (lnSc th) = 2 ^ (1024 - (q : ℤ)) :=
      lnP1_sc hkk hq1024 (lnP1_q hz7 hz141 hzx h1 h60).2
    rw [show (1024 : ℤ) - q = -k by rw [hkd]; ring] at vsc
    have htlz_eq : val tl * 2 ^ (-k) = val tl / val th * z := by
      rw [hthz, zpow_neg]; field_simp
    have hAeq : val tl * 2 ^ (-k) * r = val tl / val th * (1 + ws) := by
      rw [htlz_eq, hwsd]; ring
    refine ⟨val tl * 2 ^ (-k), by rw [vsc], ?_, ?_, ?_⟩
    · rw [htlz_eq, abs_mul, abs_of_pos hz0]
      have := mul_le_mul hδb hz141 hz0.le (by norm_num)
      linarith only [this]
    · rw [hAeq, abs_mul]
      have h1w : |1 + ws| ≤ 1 + 1 / 54 :=
        (abs_add_le 1 ws).trans (by rw [abs_one]; linarith only [hwsb])
      have := mul_le_mul hδb h1w (abs_nonneg _) (by norm_num)
      linarith only [this]
    · rw [hAeq]; field_simp
  obtain ⟨fce, eD, bce⟩ := lnP1N_corr ftl fsc fR fw vR htlz hr0 hr15 hwsb hwb ew htlzb hAb
  set ce := (tl * sc * lnR P th) * (w * w - w) + tl * sc * lnR P th
  rw [hDeq] at eD
  have hδh : |val tl / val th| ≤ 1 / 2 := hδb.trans (by norm_num)
  set D := Real.log (1 + val tl / val th) with hDd
  have hDb : |D| ≤ 1 / 2 ^ 47 := by
    have := p1_log1p_sq hδh
    have h2 : 2 * (val tl / val th) ^ 2 ≤ 1 / 2 ^ 95 := by
      rw [← sq_abs]; nlinarith only [hδb, abs_nonneg (val tl / val th)]
    have := abs_sub_abs_le_abs_sub D (val tl / val th)
    linarith only [this, ‹|Real.log (1 + val tl / val th) - val tl / val th| ≤ _›, h2, hδb]
  -- `lo2 = lo + ce`
  have flo2 : Fin64 (lo + ce) := add_fin flo fce (big4096 (by
    have := abs_add_le (val lo) (val ce); linarith only [this, hlob, bce, hKb]))
  have elo2 := rn64 (val lo + val ce)
  rw [← add_val flo2] at elo2
  set lo2 := lo + ce
  have hlo2b : |val lo2| ≤ |(K : ℝ)| / 2 ^ 38 + 1 / 2 ^ 41 := by
    have h1 := abs_sub_abs_le_abs_sub (val lo2) (val lo + val ce)
    have h2 := abs_add_le (val lo) (val ce)
    have h3 : 1 / 2 ^ 53 * |val lo + val ce| ≤
        1 / 2 ^ 53 * (|(K : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42 + 1 / 2 ^ 45) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, hlob, bce]) (by norm_num)
    linarith only [h1, h2, h3, elo2, hlob, bce, abs_nonneg (K : ℝ)]
  -- the tail
  obtain ⟨ft, et, -⟩ := lq64nTail_spec hI fw flo2 hwb (by
    have hk0 := abs_nonneg (K : ℝ); linarith only [hlo2b, hKb]) hw0
  set t := lq64nTail P w lo2
  have hL0 : (0 : ℝ) < baseL false := by rw [baseL_false]; norm_num
  have hφ := p1Approx hL0 hI.poly (w := val w) hwm hwb (by norm_num : (1 : ℝ) / 54 < 1)
  rw [baseL_false, div_one] at hφ
  set φ := 1 / 2 ^ 55 + (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * 1) with hφd
  have hφ1 : φ ≤ 1 / 2 ^ 55 + 1 / 2 ^ 62 := by rw [hφd]; norm_num
  -- `y = K·log 2 - log R + log(1 + w*) + D`
  have hlz : Real.log z = -Real.log r + Real.log (1 + ws) := by
    rw [show 1 + ws = z * r by rw [hwsd]; ring, Real.log_mul hz0.ne' hr0.ne']; ring
  have hlth : Real.log (val th) = k * Real.log 2 + Real.log z := by
    rw [hthz, Real.log_mul hz0.ne' h2k.ne', Real.log_zpow]; ring
  have htt : val th + val tl = val th * (1 + val tl / val th) := by field_simp
  have h1d : 0 < 1 + val tl / val th := by linarith only [(abs_le.1 hδh).1]
  have hY : Real.log (val th + val tl) + e * Real.log 2 =
      K * Real.log 2 + (-Real.log r + D) + Real.log (1 + ws) / 1 := by
    rw [htt, Real.log_mul hth0.ne' h1d.ne', hlth, hlz, hKd]; push_cast; ring
  set Y := Real.log (val th + val tl) + e * Real.log 2 with hYd
  have hsum := p1_sumE (L := 1) (Lb := Real.log 2) (k := K) (CH := ch) (CL := cl) (Lh := lh)
    (Ll := ll + D) (lam := -Real.log r + D) (ws := ws) (w := val w) (lo := val lo2) (t := val t)
    (P0 := hornR (([c0, c1, c2, c3, c4, c5, c6, c7] : List ℚ).map (fun q : ℚ => (q : ℝ))) (val w))
    (W := 1 / 54) (φ := φ) (εC := |(K : ℝ)| / 2 ^ 95) (εT := 1 / 2 ^ 94)
    (Ew := 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 71)
    (Elo := 1 / 2 ^ 80 + (1 / 2 ^ 53 * |val lo + val ce| + 1 / 2 ^ 1075) +
      (|tlz * r| * |ws| ^ 3 * (54 / 53) + 1 / 2 ^ 88))
    (by norm_num) (by norm_num) ew hwb hwsb (by rw [div_one]; exact hφ)
    (by
      have e1 : val lo2 - (K * cl + (ll + D)) = (val lo2 - (val lo + val ce)) +
          (val lo - (K * cl + ll)) + (val ce - D) := by ring
      rw [e1]
      have := abs_add_three (val lo2 - (val lo + val ce)) (val lo - (K * cl + ll)) (val ce - D)
      linarith only [this, elo2, elo, eD])
    et
    (by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hCL (abs_nonneg (K : ℝ))
      linarith only [this])
    (by rw [show lh + (ll + D) - (-Real.log r + D) = lh + ll - (-Real.log r) by ring]; exact hlam)
  rw [← hY] at hsum
  rw [show (K : ℝ) * ch + lh = val s by rw [vs]] at hsum
  set P0 := hornR (([c0, c1, c2, c3, c4, c5, c6, c7] : List ℚ).map (fun q : ℚ => (q : ℝ))) (val w)
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlzb := abs_log_le hz7 hz141
  have hYG : Y = (K * Real.log 2 + Real.log z) + D := by rw [hY, hlz]; ring
  have hYmax : |Y| ≤ 800 := by
    rw [hYG]
    have h1 := abs_add_three ((K : ℝ) * Real.log 2) (Real.log z) D
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at h1
    have h2 := mul_le_mul_of_nonneg_right hKb (by linarith only [hl2] : (0 : ℝ) ≤ Real.log 2)
    linarith only [h1, h2, hlzb, hl2', hDb]
  have hfin : ∀ E : ℝ, E ≤ 1 → |val s + val t - Y| ≤ E →
      Fin64 (s + t) ∧
        |val (s + t) - (val s + val t)| ≤ 1 / 2 ^ 53 * |val s + val t| + 1 / 2 ^ 1075 := by
    intro E hE1 hE
    have hb : |val s + val t| ≤ 801 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y; linarith only [this, hE, hE1, hYmax]
    have f := add_fin fs ft (big4096 (by linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val t); rwa [← add_val f] at this
  by_cases hsp : K = 0 ∧ r = 1
  · -- near `1`, `K = 0`
    obtain ⟨hK0, hr1⟩ := hsp
    obtain ⟨hlh0, hll0, -⟩ := hone hr1
    have he0 : e = 0 := by omega
    have hK0' : (K : ℝ) = 0 := by rw [hK0]; norm_num
    have vs0 : val s = 0 := by
      rw [vs, hlh0, show (((q : ℤ) - 1024 + e : ℤ) : ℝ) = K by rfl, hK0']; ring
    have vlo : val lo = 0 := hlo0 hK0' hll0
    have vw : val w = ws := by rw [hwone hr1, hwsd, hr1, mul_one]
    have hYw : Y = Real.log (1 + val w) + D := by
      rw [hY, hK0', vw, hr1, Real.log_one]; ring
    have hY28' : 1 / 2 ^ 28 ≤ |Y| := by
      rw [hYd, he0]; push_cast
      rw [zero_mul, add_zero, abs_of_pos (by linarith only [hY28] : (0 : ℝ) < _)]; exact hY28
    rw [vlo, zero_add] at elo2
    obtain ⟨ht, hYt⟩ := lnP1N_one vw hYw hY28' hwsb hAb eD elo2 bce hwb hφ1 hφ et hYmax hDb
    have f := add_fin fs ft (big4096 (by rw [vs0, zero_add]; linarith only [hYt]))
    refine ⟨f, ?_⟩
    rw [add_exact f (by rw [vs0, zero_add]; exact onGrid_val ft), vs0, zero_add]
    exact ht
  · -- elsewhere
    have hE := lnP1N_gen (r := r) (lo := val lo) hz0 hlzb hKb hwb hwsb ew
      (fun hK0 => hother (fun h => hsp ⟨hK0, h⟩)) hYG hDb hlob bce hlo2b hAb hφ1 hφ
    obtain ⟨f, hr⟩ := hfin _ (by
      have := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 85 / 100 * (1 / 2 ^ 53))
      linarith only [this, hE]) hsum
    exact ⟨f, p1_last rfl (by norm_num) hsum hr hE⟩

end Mathri.Asinh
