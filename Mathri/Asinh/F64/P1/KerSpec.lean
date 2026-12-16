/-
The kernel of the binary64 `asinh_p1`, `acosh_p1` and `atanh_p1` (`Mathri.Asinh.lnP1`) against
`y = log(th + tl) + e·log 2`: within `1.86u·|y|` (`lnP1_spec`), on the data of `mathri_log_p1`.

With `th = 2^k·z`, `1 + w* = z·R`, `K = k + e` and `D = log(1 + tl/th)`:

    y = K·log 2 - log R + log(1 + w*) + D

so `D` joins the low part of the tables (`Mathri.Log2.p1_sumE` with `Ll + D`), and the correction
`e` is within `|tl/th|·|w*|³ + 2^-88` of it (`p1e_real`). Two cases, as for `log_p1`:

* `K = 0`, `R = 1` (near `1`): `w = w*`, `s = lo = 0`, the result is the tail (`p1n_real`);
* otherwise `|y| ≥ 1/72`, `|w|` and `|w*|` are at most `0.28·|y|`, and the sum is within
  `0.85u·|y|` (`p1g_real`) before its last rounding (`p1_last`).
-/
module

public import Mathri.Asinh.F64.P1.Kernel
public import Mathri.Asinh.F64.LnRed
public import Mathri.Log2.F64.P1.Core
import Mathri.Asinh.F64.P1.ErrCase
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel, through its head and tail. -/
private theorem lnP1_eq (P : LQ64Words) (th tl off : Binary64) :
    lnP1 P th tl off = lnS P th off + lq64Tail P (lnW P th)
      (ExecFloat.Binary.fma (lnKf th off) (d64 P.wCL) (lnLl P th) +
        ExecFloat.Binary.fma (tl * lnSc th * lnR P th) (lnW P th * lnW P th - lnW P th)
          (tl * lnSc th * lnR P th)) := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- **The kernel**: within `1.86u·|y|` of `y = log(th + tl) + e·log 2`. -/
theorem lnP1_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th tl off : Binary64}
    (fth : Fin64 th) (ftl : Fin64 tl) (foff : Fin64 off) {e : ℕ} (he : e ≤ 2)
    (hoff : val off = 1024 - e) (h1 : 1 ≤ val th) (hth : val th ≤ 2 ^ 1023)
    (hsm : val tl = 0 ∨ val th ≤ 2 ^ 60) (htl : |val tl| ≤ val th / 2 ^ 48) (hY28 : 1 / 2 ^ 28 ≤ Real.log (val th + val tl)) :
    Fin64 (lnP1 P th tl off) ∧
      |val (lnP1 P th tl off) - (Real.log (val th + val tl) + e * Real.log 2)| ≤
        186 / 100 * (1 / 2 ^ 53) * |Real.log (val th + val tl) + e * Real.log 2| := by
  obtain ⟨-, ⟨fCL, vCL⟩, -⟩ := hI.words
  obtain ⟨-, -, -, hcl, hCL⟩ := lq64Base_spec hI.base
  rw [baseL_false, div_one] at hCL
  have hth0 : 0 < val th := by linarith only [h1]
  obtain ⟨q, z, r, lh, ll, hkk, hq1024, -, hz7, hz141, hzx, hr0, hr15, hlh, hll, hlam, fR, vR, fLl,
    vLl, hkf, hkv, hKb, fs, vs, fw, ew, hwm1, hwm2, hwsb, hone, hother⟩ :=
    lnRed_spec hI fth foff he hoff h1
  rw [lnP1_eq]
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  have hq2047 := lnP1_qmax hz7 hzx hth
  set k : ℤ := (q : ℤ) - 1024 with hkd
  set K : ℤ := k + e with hKd
  set ws := z * r - 1 with hwsd
  set w := lnW P th
  set kf := lnKf th off
  set s := lnS P th off
  have hwm : -(1 / 69) ≤ val w ∧ val w ≤ 1 / 54 := ⟨hwm1, hwm2⟩
  have hwb : |val w| ≤ 1 / 54 := abs_le.2 ⟨by linarith only [hwm.1], hwm.2⟩
  -- `lo`
  have hklb : |(K : ℝ) * cl + ll| ≤ |(K : ℝ)| / 2 ^ 40 + 1 / 2 ^ 43 := by
    have := abs_add_le ((K : ℝ) * cl) ll
    rw [abs_mul] at this
    have h2 := mul_le_mul_of_nonneg_left hcl (abs_nonneg (K : ℝ))
    linarith only [this, h2, hll]
  obtain ⟨flo, elo, -⟩ := fma_step hkf fCL fLl (B := 2) (by
    rw [hkv, vCL, vLl]; linarith only [hklb, hKb]) (by norm_num)
  rw [hkv, vCL, vLl] at elo
  set lo := ExecFloat.Binary.fma kf (d64 P.wCL) (lnLl P th)
  have hlob : |val lo| ≤ |(K : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub (val lo) (K * cl + ll)
    have h0 := abs_nonneg ((K : ℝ) * cl + ll)
    have h1 : 1 / 2 ^ 53 * |(K : ℝ) * cl + ll| ≤ |(K : ℝ)| / 2 ^ 40 + 1 / 2 ^ 43 := by
      have := mul_le_mul_of_nonneg_left hklb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      have hk0 := abs_nonneg (K : ℝ)
      linarith only [this, hk0]
    linarith only [this, elo, h1, hklb, abs_nonneg (K : ℝ)]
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
  obtain ⟨fce, eD, bce⟩ := lnP1_corr ftl fsc fR fw vR htlz hr0 hr15 hwsb hwb ew htlzb hAb
  set ce := ExecFloat.Binary.fma (tl * sc * lnR P th) (w * w - w) (tl * sc * lnR P th)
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
    have h3 : 1 / 2 ^ 53 * |val lo + val ce| ≤ 1 / 2 ^ 53 * (|(K : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42 + 1 / 2 ^ 45) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, hlob, bce]) (by norm_num)
    linarith only [h1, h2, h3, elo2, hlob, bce, abs_nonneg (K : ℝ)]
  -- the tail
  obtain ⟨ft, et⟩ := lq64Tail_spec hI fw flo2 hwb (by
    have hk0 := abs_nonneg (K : ℝ); linarith only [hlo2b, hKb])
  set t := lq64Tail P w lo2
  have hL0 : (0 : ℝ) < baseL false := by rw [baseL_false]; norm_num
  have hφ := p1Approx hL0 hI.poly (w := val w) hwm hwb (by norm_num : (1 : ℝ) / 54 < 1)
  rw [baseL_false, div_one] at hφ
  set φ := 1 / 2 ^ 55 + (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * 1) with hφd
  have hφ1 : φ ≤ 1 / 2 ^ 54 := by rw [hφd]; norm_num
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
    (P0 := hornR (([c0, c1, c2, c3, c4, c5, c6, c7] : List ℚ).map (fun q : ℚ => (q : ℝ))) (val w)) (W := 1 / 54) (φ := φ) (εC := |(K : ℝ)| / 2 ^ 95) (εT := 1 / 2 ^ 94)
    (Ew := 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 1075)
    (Elo := (1 / 2 ^ 53 * |(K : ℝ) * cl + ll| + 1 / 2 ^ 1075) +
      (1 / 2 ^ 53 * |val lo + val ce| + 1 / 2 ^ 1075) +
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
      Fin64 (s + t) ∧ |val (s + t) - (val s + val t)| ≤ 1 / 2 ^ 53 * |val s + val t| + 1 / 2 ^ 1075 := by
    intro E hE1 hE
    have hb : |val s + val t| ≤ 801 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y; linarith only [this, hE, hE1, hYmax]
    have f := add_fin fs ft (big4096 (by linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val t); rwa [← add_val f] at this
  by_cases hsp : K = 0 ∧ r = 1
  · -- near `1`, `K = 0`
    obtain ⟨hK0, hr1⟩ := hsp
    obtain ⟨hlh0, hll0, vw⟩ := hone hr1
    have he0 : e = 0 := by omega
    have hK0' : (K : ℝ) = 0 := by rw [hK0]; norm_num
    have hR1 : r = 1 := hr1
    have vs0 : val s = 0 := by rw [vs, hlh0, show (((q : ℤ) - 1024 + e : ℤ) : ℝ) = K by rfl, hK0']; ring
    have vlo : val lo = 0 := by
      have hg : OnGrid (val kf * val (d64 P.wCL) + val (lnLl P th)) := by
        rw [hkv, vCL, vLl, hll0, show (((q : ℤ) - 1024 + e : ℤ) : ℝ) = K by rfl, hK0']
        simpa using onGrid_int 0 (by norm_num)
      rw [fma_exact flo hg, hkv, vCL, vLl, hll0, show (((q : ℤ) - 1024 + e : ℤ) : ℝ) = K by rfl,
        hK0']; ring
    have hYw : Y = Real.log (1 + val w) + D := by
      rw [hY, hK0', vw, hR1, Real.log_one]; ring
    have hY28' : 1 / 2 ^ 28 ≤ |Y| := by
      rw [hYd, he0]; push_cast
      rw [zero_mul, add_zero, abs_of_pos (by linarith only [hY28] : (0 : ℝ) < _)]; exact hY28
    rw [vlo, zero_add] at elo2
    obtain ⟨ht, hYt⟩ := lnP1_one vw hYw hY28' hwsb hAb eD elo2 bce hwb hφ1 hφ et hYmax hDb
    have f := add_fin fs ft (big4096 (by rw [vs0, zero_add]; linarith only [hYt]))
    refine ⟨f, ?_⟩
    rw [add_exact f (by rw [vs0, zero_add]; exact onGrid_val ft), vs0, zero_add]
    exact ht
  · -- elsewhere
    have hE := lnP1_gen (r := r) (kcl := K * cl + ll) (lo := val lo) hz0 hlzb hKb hwb hwsb ew
      (fun hK0 => hother (fun h => hsp ⟨hK0, h⟩)) hYG hDb hklb hlob bce hlo2b hAb hφ1 hφ
    obtain ⟨f, hr⟩ := hfin _ (by
      have := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 85 / 100 * (1 / 2 ^ 53))
      linarith only [this, hE]) hsum
    exact ⟨f, p1_last rfl (by norm_num) hsum hr hE⟩

end Mathri.Asinh
