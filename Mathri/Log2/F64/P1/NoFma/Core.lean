/-
The FMA-free fast path of the binary64 `log2_p1` and `log_p1`: within `2u·|log_b x|`, hence `2` ulp,
on every positive normal `x` (`lq64nFast_spec`), as `Mathri.Log2.lq64Fast_spec`, with the reduced
argument of `Mathri.Log2.F64.P1.NoFma.Red` and the tail of `Mathri.Log2.F64.P1.NoFma.Kernel`.
-/
module

public import Mathri.Log2.F64.P1.NoFma.Kernel
public import Mathri.Log2.F64.P1.NoFma.Red
public import Mathri.Log2.F64.P1.Core
import Mathri.Log2.F64.P1.NoFma.Err
public import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path, through its tail. -/
private theorem lq64nFast_eq (P : LQ64Words) (a x : Binary64) :
    lq64nFast P a x =
      let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd) >>> 52
      let iw := (ix + wAdd) >>> 45
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat :
        Binary64)
      let r := l64Tab P.R iw
      let w := (hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)
      let kf := cvt64F kk - a
      (kf * d64 P.wCH + l64Tab P.Lh iw) + lq64nTail P w (kf * d64 P.wCL + l64Tab P.Ll iw) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The FMA-free fast path**: within `2` ulp of `log_b X` for `X = x·2^-e`, on every positive
normal `x`, with the offset `a = 1024 + e` and `e` either `0` or `52`. -/
theorem lq64nFast_spec {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {x a : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) (fa : Fin64 a) {e : ℕ} (he : e = 0 ∨ e = 52)
    (va : val a = 1024 + e) :
    Fin64 (lq64nFast P a x) ∧
      |val (lq64nFast P a x) - Real.log (val x * 2 ^ (-(e : ℤ))) / baseL b2| ≤
        2 * ulp (Real.log (val x * 2 ^ (-(e : ℤ))) / baseL b2) := by
  obtain ⟨⟨fCH, vCH⟩, ⟨fCL, vCL⟩, -⟩ := hI.words
  obtain ⟨⟨nCH, hnCH⟩, hch0, hch1, hcl, hCL⟩ := lq64Base_spec hI.base
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr32, ⟨nl, hnl⟩, hlh, hll, hlam, hone, hother⟩ := lq64Entry_spec hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  rw [lq64nFast_eq]
  simp only []
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `k`
  have hkn : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat < 2 ^ 53 := by
    omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  rw [hkk] at vkd
  set k : ℤ := (q : ℤ) - 1024 - e with hkd
  have hke : ((q : ℝ) - (1024 + e)) = (k : ℝ) := by rw [hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 1076 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1076 := by rw [abs_le]; rcases he with rfl | rfl <;> constructor <;> omega
    exact_mod_cast this
  have hkf : Fin64 (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) :=
    sub_fin fkd fa (by rw [vkd, va, hke]; exact hkb.trans (by norm_num))
  have hkv : val (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) =
      k := by
    rw [sub_exact hkf ?_, vkd, va, hke]
    rw [vkd, va, hke]
    exact onGrid_int _ (by rw [abs_lt]; rcases he with rfl | rfl <;> constructor <;> omega)
  set kf := cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a
  -- `X = x·2^-e = z·2^k`
  set X := val x * 2 ^ (-(e : ℤ)) with hXd
  have hzX : z * 2 ^ k = X := by
    rw [hXd, ← hzx, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hkd]
    congr 2
  -- `s = k·CH + Lh`, exact
  have hsg : OnGrid ((k : ℝ) * ch + lh) := by
    refine ⟨k * nCH + nl, -42, ?_, ?_, by norm_num⟩
    · rw [hnCH, hnl]; push_cast
      rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
    · have hn1 : |(nCH : ℝ)| ≤ 2 ^ 42 := by
        have : (nCH : ℝ) = ch * 2 ^ 42 := by rw [hnCH]; field_simp
        rw [this, abs_of_nonneg (mul_nonneg hch0 (by norm_num))]
        have := mul_le_mul_of_nonneg_right hch1 (by norm_num : (0 : ℝ) ≤ 2 ^ 42); linarith only [this]
      have hn2 : |(nl : ℝ)| ≤ 52 / 100 * 2 ^ 42 := by
        have : (nl : ℝ) = lh * 2 ^ 42 := by rw [hnl]; field_simp
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 42)]
        exact mul_le_mul_of_nonneg_right hlh (by norm_num)
      have : |((k * nCH + nl : ℤ) : ℝ)| < 2 ^ 53 := by
        push_cast
        have h1 := abs_add_le ((k : ℝ) * nCH) nl
        rw [abs_mul] at h1
        have h2 := mul_le_mul hkb hn1 (abs_nonneg _) (by norm_num)
        linarith only [h1, h2, hn2]
      exact_mod_cast this
  have hsb : |(k : ℝ) * ch + lh| ≤ 1077 := by
    have := abs_add_le ((k : ℝ) * ch) lh
    rw [abs_mul, abs_of_nonneg hch0] at this
    have h2 := mul_le_mul hkb hch1 hch0 (by norm_num)
    linarith only [this, h2, hlh]
  have hkc : OnGrid ((k : ℝ) * ch) := by
    refine ⟨k * nCH, -42, ?_, ?_, by norm_num⟩
    · rw [hnCH]; push_cast
      rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
    · have hn1 : |(nCH : ℝ)| ≤ 2 ^ 42 := by
        have : (nCH : ℝ) = ch * 2 ^ 42 := by rw [hnCH]; field_simp
        rw [this, abs_of_nonneg (mul_nonneg hch0 (by norm_num))]
        have := mul_le_mul_of_nonneg_right hch1 (by norm_num : (0 : ℝ) ≤ 2 ^ 42); linarith only [this]
      have : |((k * nCH : ℤ) : ℝ)| < 2 ^ 53 := by
        push_cast; rw [abs_mul]
        have := mul_le_mul hkb hn1 (abs_nonneg _) (by norm_num); linarith only [this]
      exact_mod_cast this
  have fkc : Fin64 (kf * d64 P.wCH) := mul_fin hkf fCH (big4096 (by
    rw [hkv, vCH, abs_mul, abs_of_nonneg hch0]
    have := mul_le_mul hkb hch1 hch0 (by norm_num); linarith only [this]))
  have vkc : val (kf * d64 P.wCH) = k * ch := by
    rw [mul_exact fkc (by rw [hkv, vCH]; exact hkc), hkv, vCH]
  have fs : Fin64 (kf * d64 P.wCH + ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) :=
    add_fin fkc fLh (big4096 (by rw [vkc, vLh]; linarith only [hsb]))
  have vs : val (kf * d64 P.wCH + ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) =
      k * ch + lh := by
    rw [add_exact fs (by rw [vkc, vLh]; exact hsg), vkc, vLh]
  -- `lo`
  have hklb : |(k : ℝ) * cl + ll| ≤ |(k : ℝ)| / 2 ^ 40 + 1 / 2 ^ 43 := by
    have := abs_add_le ((k : ℝ) * cl) ll
    rw [abs_mul] at this
    have h2 := mul_le_mul_of_nonneg_left hcl (abs_nonneg (k : ℝ))
    linarith only [this, h2, hll]
  have hkcl : |(k : ℝ) * cl| ≤ |(k : ℝ)| / 2 ^ 40 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hcl (abs_nonneg (k : ℝ)); linarith only [this]
  obtain ⟨flo, elo, blo⟩ := mul_add_step hkf fCL fLl (B := |(k : ℝ)| / 2 ^ 40)
    (B' := |(k : ℝ)| / 2 ^ 40 + 1 / 2 ^ 43) (by rw [hkv, vCL]; exact hkcl)
    (by rw [hkv, vCL, vLl]; exact hklb) (by linarith only [hkb]) (by linarith only [hkb])
  rw [hkv, vCL, vLl] at elo
  set lo := kf * d64 P.wCL + ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat
  have hlob : |val lo| ≤ |(k : ℝ)| / 2 ^ 39 + 1 / 2 ^ 42 := by
    have := abs_nonneg (k : ℝ); linarith only [blo, this]
  -- `w`
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 1 / 54 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2.2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact abs_le.2 ⟨by linarith only [this.1], this.2⟩
    · exact ((hother hr1 z hzlo hzhi).1).trans (by norm_num)
  have hr6 : (6 / 10 : ℝ) ≤ r := by
    have h1 : z * r ≤ 141 / 100 * r := mul_le_mul_of_nonneg_right hz141 hr0'.le
    have h2 := (abs_le.1 hwsb).1
    linarith only [h1, h2]
  obtain ⟨fw, ew, hwz, hone1⟩ := lq64n_w fZ fR (by rw [vZ]; exact hz7)
    (by rw [vZ]; linarith only [hz141]) (by rw [vR]; exact hr6) (by rw [vR]; exact hr32)
    (by rw [vZ, vR]; exact hwsb)
  rw [vZ, vR, ← hwsd] at ew
  rw [vZ, vR] at hone1
  set zF : Binary64 := ExecFloat.Binary.ofNatBits zw
  set rF : Binary64 := ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat
  set w := (hi zF 27 * hi rF 26 - d64 wOne64) + (hi zF 27 * (rF - hi rF 26) + (zF - hi zF 27) * rF)
  -- `|w| ≤ 1/54`: exact near `1`, small elsewhere
  have hone' : r = 1 → val w = ws := fun hr1 => by
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    rw [hone1 hR1, hwsd, hR1, mul_one]
  have hwm : -(1 / 69) ≤ val w ∧ val w ≤ 1 / 54 := by
    by_cases hr1 : r = 1
    · rw [hone' hr1, hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact (hone hr1).2.2 z hzlo hzhi
    · have h1 := (hother hr1 z hzlo hzhi).1
      have := abs_sub_abs_le_abs_sub (val w) ws
      have h2 : 1 / 2 ^ 53 * |ws| ≤ 1 / 2 ^ 53 * (1 / 256) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h3 : |val w| ≤ 1 / 255 := by linarith only [this, ew, h1, h2]
      exact ⟨by linarith only [(abs_le.1 h3).1], by linarith only [(abs_le.1 h3).2]⟩
  have hwb : |val w| ≤ 1 / 54 := abs_le.2 ⟨by linarith only [hwm.1], hwm.2⟩
  -- the tail
  obtain ⟨ft, et, et0⟩ := lq64nTail_spec hI fw flo hwb (by
    have hk0 := abs_nonneg (k : ℝ); linarith only [hlob, hkb]) hwz
  set t := lq64nTail P w lo
  set cs := ([c0, c1, c2, c3, c4, c5, c6, c7] : List ℚ).map (fun q : ℚ => (q : ℝ))
  -- the approximation
  have hφ := p1Approx hL0 hI.poly (w := val w) hwm
    hwb (by norm_num : (1 : ℝ) / 54 < 1)
  set φ := 1 / 2 ^ 55 + (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * L) with hφd
  have hφ1 : φ ≤ 1 / 2 ^ 54 := by
    have : (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * L) ≤ (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * (69 / 100)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left hL1' (by norm_num))
    have h2 : (1 / 54 : ℝ) ^ 11 / ((1 - 1 / 54) * (69 / 100)) ≤ 1 / 2 ^ 55 := by norm_num
    rw [hφd]; linarith only [this, h2]
  -- `log_b x`
  have hdec := lq_decomp (L := L) hz0 hr0' (k := k) hzX
  set Y := Real.log X / L with hYd
  have hsum := p1_sumE (Lb := Real.log 2 / L) (k := k)
    (CH := ch) (CL := cl) (Lh := lh) (Ll := ll) (lam := -Real.log r / L) (εC := |(k : ℝ)| / 2 ^ 95)
    (εT := 1 / 2 ^ 94) hL0 (by norm_num : (1 : ℝ) / 54 < 1) ew hwb hwsb hφ elo et
    (by rw [abs_mul, show (ch : ℝ) + cl - Real.log 2 / L = ch + cl - Real.log 2 / baseL b2 from rfl]
        have := mul_le_mul_of_nonneg_left hCL (abs_nonneg (k : ℝ)); linarith only [this])
    hlam
  rw [← hdec] at hsum
  -- `|log x|`
  rw [← vs] at hsum
  set s := kf * d64 P.wCH + ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat
  have hlz := abs_log_le hz7 hz141
  have hlx : Real.log X = k * Real.log 2 + Real.log z := by
    rw [← hzX, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set G := |Real.log X| with hGd
  have hYG : |Y| = G / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hG0 : 0 ≤ G := abs_nonneg _
  have hGY : G ≤ |Y| := by
    rw [hYG, le_div_iff₀ hL0]; exact mul_le_of_le_one_right hG0 hL2'
  have hGmax : G ≤ 750 := by
    rw [hGd, hlx]
    have := abs_add_le ((k : ℝ) * Real.log 2) (Real.log z)
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at this
    have h2 := mul_le_mul_of_nonneg_right hkb (by linarith only [hl2] : (0 : ℝ) ≤ Real.log 2)
    linarith only [this, h2, hlz, hl2']
  have hYmax : |Y| ≤ 1100 := by
    rw [hYG, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1' (by norm_num : (0 : ℝ) ≤ 1100); linarith only [this, hGmax]
  -- the last addition
  have hfin : ∀ E : ℝ, E ≤ 1 → |val s + val t - Y| ≤ E →
      Fin64 (s + t) ∧ |val (s + t) - (val s + val t)| ≤ 1 / 2 ^ 53 * |val s + val t| + 1 / 2 ^ 1075 := by
    intro E hE1 hE
    have hb : |val s + val t| ≤ 1101 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y; linarith only [this, hE, hE1, hYmax]
    have f := add_fin fs ft (big4096 (by linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val t); rwa [← add_val f] at this
  have hfinal : |val (s + t) - Y| ≤ 2 * (1 / 2 ^ 53) * |Y| → |val (s + t) - Y| ≤ 2 * ulp Y := by
    intro h; have := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this; linarith only [h, this]
  by_cases hsp : k = 0 ∧ r = 1
  · -- near `1`, `k = 0`
    obtain ⟨hk0, hr1⟩ := hsp
    obtain ⟨hlh0, hll0, -⟩ := hone hr1
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    have vs0 : val s = 0 := by rw [vs, hk0', hlh0]; push_cast; ring
    have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
    have vlo : val lo = 0 := by
      have fkl : Fin64 (kf * d64 P.wCL) := mul_fin hkf fCL (by
        rw [hkv, vCL, hk0', zero_mul, abs_zero]; positivity)
      have v1 : val (kf * d64 P.wCL) = 0 := by rw [mul_val fkl, hkv, vCL, hk0', zero_mul, r0]
      rw [add_val flo, v1, vLl, hll0, Rat.cast_zero, add_zero, r0]
    have vw := hone' hr1
    rw [vlo] at et
    have hxz : X = z := by rw [← hzX, hk0]; simp
    have hwsz : ws = z - 1 := by rw [hwsd, hR1, mul_one]
    have hYw : Y = Real.log (1 + val w) / L := by
      rw [hYd, hxz, vw, hwsz]; ring_nf
    have hsum0 : ∀ {B : ℝ}, |val t| ≤ B → B ≤ 2000 → Fin64 (s + t) ∧ val (s + t) = val t := by
      intro B hB hB1
      have f := add_fin fs ft (big4096 (by rw [vs0, zero_add]; linarith only [hB, hB1]))
      exact ⟨f, by rw [add_exact f (by rw [vs0, zero_add]; exact onGrid_val ft), vs0, zero_add]⟩
    by_cases hz1 : z = 1
    · have hw0 : val w = 0 := by rw [vw, hwsz, hz1, sub_self]
      have hY0 : Y = 0 := by rw [hYw, hw0]; simp
      have vt : val t = 0 := et0 hw0 vlo
      obtain ⟨f, hv⟩ := hsum0 (B := 1) (by rw [vt]; norm_num) (by norm_num)
      refine ⟨f, ?_⟩
      rw [hv, hY0, sub_zero, vt, abs_zero]
      obtain ⟨c, -, hu, -⟩ := ulp_spec (0 : ℝ)
      rw [hu]; positivity
    · have h53 : 1 / 2 ^ 53 ≤ |z - 1| :=
        near1_grid (by rw [← vZ]; exact onGrid_val fZ) (by linarith only [hz7]) hz1
      have ht := lq64n_one_real hL1' hL2' hwb
        (by rw [vw, hwsz]; exact h53) hφ1 hφ (abs_log_one_add_ge hwb) et
      rw [← hYw] at ht
      obtain ⟨f, hv⟩ := hsum0 (B := 1101) (by
        have h1 := abs_sub_abs_le_abs_sub (val t) Y
        have h2 := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
        linarith only [h1, h2, ht]) (by norm_num)
      exact ⟨f, hfinal (by rw [hv]; exact ht)⟩
  · -- elsewhere: `|log x|` is at least `1/71`, and `|w|`, `|w*|` at most `0.28·|log x|`
    have hGb : 1 / 71 ≤ G ∧ 26 / 100 * |(k : ℝ)| ≤ G ∧ |val w| ≤ 28 / 100 * G ∧
        |ws| ≤ 28 / 100 * G := by
      by_cases hk0 : k = 0
      · have hr1 : r ≠ 1 := fun h => hsp ⟨hk0, h⟩
        have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
        obtain ⟨hws256, hfar⟩ := hother hr1 z hzlo hzhi
        have hGz : G = |Real.log z| := by rw [hGd, hlx, hk0', zero_mul, zero_add]
        have h71 := abs_log_far hz0 hfar
        have hw255 : |val w| ≤ 1 / 255 := by
          have := abs_sub_abs_le_abs_sub (val w) ws; linarith only [this, ew, hws256]
        rw [hGz, hk0', abs_zero]
        exact ⟨h71, by linarith only [h71], by linarith only [hw255, h71],
          by linarith only [hws256, h71]⟩
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
        have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
        rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2),
          ← hlx] at h
        have := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (k : ℝ))
        exact ⟨by linarith only [h, this, hk1, hlz], by linarith only [h, this, hk1, hlz],
          by linarith only [h, this, hk1, hlz, hwb], by linarith only [h, this, hk1, hlz, hwsb]⟩
    obtain ⟨hG71, hGk, hwG, hwsG⟩ := hGb
    have hdivL : ∀ {a : ℝ}, a ≤ 28 / 100 * G → a / L ≤ 28 / 100 * |Y| := fun h => by
      rw [hYG, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h hL0.le
    have hE := lq64n_gen_real (L := L) (Y := Y) (w := val w) (ws := ws) (lo := val lo)
      (Elo := 1 / 2 ^ 53 * |(k : ℝ) * cl + ll| + (2 / 2 ^ 53 * (|(k : ℝ)| / 2 ^ 40) + 3 / 2 ^ 1075))
      (εC := |(k : ℝ)| / 2 ^ 95) (εT := 1 / 2 ^ 94) (P0 := hornR cs (val w)) hL1' hL2'
      (by linarith only [hG71, hGY]) (hdivL hwG) (hdivL hwsG) hwb
      (by have := abs_nonneg (k : ℝ); linarith only [hklb, hGk, hG71, hGY, this])
      (by linarith only [hlob, hGk, hG71, hGY]) (by linarith only [hGk, hGY, hG71])
      (by linarith only [hG71, hGY]) hφ1 hφ
      (abs_log_one_add_le' hwb)
    obtain ⟨f, hr⟩ := hfin _ (by
      have := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 99 / 100 * (1 / 2 ^ 53))
      linarith only [this, hE]) hsum
    exact ⟨f, hfinal (p1_round (by norm_num) (by norm_num) (by norm_num) hsum hr (by linarith only [hE]))⟩

end Mathri.Log2
