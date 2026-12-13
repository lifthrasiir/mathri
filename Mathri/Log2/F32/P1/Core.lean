/-
The fast path of the binary32 `log2f_p1` and `logf_p1`: within `2u·|log_b x|`, hence `2` ulp, on
every positive normal `x` (`lq32Fast_spec`), with no axiom.

With `x = 2^k·z` and `1 + w* = z·R`, `w = RN(w*)` and `log_b x = k·log_b 2 + λ + log(1 + w*)/L`:

* `R = 1`, `k = 0` (near `1`): `w = w*`, `s = lo = 0`, the result is `t` (`lq32_one_real`);
* otherwise `|log x|` is at least `1/58` (`k = 0`, the interval `1/57` away from `1`) or `0.26·|k|`
  (`k ≠ 0`), the sum `s + t` is within `0.99u·|log_b x|` (`lq32_gen_real`), and so is the result
  within `2u·|log_b x|` (`Mathri.Log2.p1_round`).
-/
module

public import Mathri.Log2.F32.P1.Kernel
import Mathri.F32.EFT
import Mathri.Log2.F32.P1.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path, through its tail. -/
private theorem lq32Fast_eq (P : LQ32Words) (x : Binary32) :
    lq32Fast P x =
      let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd32) >>> 23
      let iw := (ix + wAdd32) >>> 16
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat :
        Binary32)
      let w := ExecFloat.Binary.fma z (lq32Tab P.R iw) (d32 wMOne32)
      let kf := cvtF (kk.setWidth 64) - d32 w128f
      ExecFloat.Binary.fma kf (d32 P.wCH) (lq32Tab P.Lh iw) +
        lq32Tail P w (ExecFloat.Binary.fma kf (d32 P.wCL) (lq32Tab P.Ll iw)) := rfl

/-- `kk - 128`, exactly, for `kk = q ≤ 256`. -/
private theorem lq32_kf {kk : BitVec 32} {q : ℕ} (hq : kk.toNat = q) (hq2 : q ≤ 256) :
    Fin32 (cvtF (kk.setWidth 64) - d32 w128f) ∧
      val (cvtF (kk.setWidth 64) - d32 w128f) = (q : ℝ) - 128 := by
  obtain ⟨fc, vc⟩ := cvt_spec (kk.setWidth 64)
  have hi : (kk.setWidth 64).toInt = q := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, hq]
    have : q % 2 ^ 64 = q := Nat.mod_eq_of_lt (by omega)
    rw [this, ite_eq_left (by omega)]
  have hqv : val (cvtF (kk.setWidth 64)) = q := by
    rw [vc, hi]
    have := roundAt_int_mul (q : ℤ) 0 (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
    simpa using this
  obtain ⟨fa, va⟩ := F32.of_decodes (w := w128f) (q := 128) (by decide +kernel)
  push_cast at va
  have hd : |val (cvtF (kk.setWidth 64)) - val (d32 w128f)| ≤ 2 ^ (127 : ℤ) := by
    rw [hqv, va]
    have : (q : ℝ) ≤ 256 := by exact_mod_cast hq2
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h3 : |(q : ℝ) - 128| ≤ 128 := abs_le.2 ⟨by linarith only [h0], by linarith only [this]⟩
    exact h3.trans (by norm_num)
  have f := sub_fin fc fa hd
  refine ⟨f, ?_⟩
  rw [sub_exact f ?_, hqv, va]
  rw [hqv, va, show (q : ℝ) - 128 = (((q : ℤ) - 128 : ℤ) : ℝ) * 2 ^ (0 : ℤ) by push_cast; ring]
  exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2` ulp of `log_b x` on every positive normal `x`. -/
theorem lq32Fast_spec {b2 : Bool} {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst b2 P ch cl c0 c1 c2 c3) {x : Binary32}
    (h1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x) (h2 : ExecFloat.Binary.toNatBits x < 0x7f800000) :
    Fin32 (lq32Fast P x) ∧
      |val (lq32Fast P x) - Real.log (val x) / baseL b2| ≤
        2 * ulp (Real.log (val x) / baseL b2) := by
  obtain ⟨⟨fCH, vCH⟩, ⟨fCL, vCL⟩, -⟩ := hI.words
  obtain ⟨⟨nCH, hnCH⟩, hch0, hch1, hcl, hCL⟩ := lq32Base_spec hI.base
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  -- the reduction and the entry
  obtain ⟨-, hxv⟩ := f32_self h1 h2
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits x) h1 h2
  rw [← hxv] at hzx
  obtain ⟨hRl, hLhl, hLll, hT⟩ := lq32Tab_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, -, ⟨nl, hnl⟩, hlh, hll, hlam, hone, hother⟩ := lq32Entry_spec hE
  have hTab : ∀ T : List (BitVec 32), T.length = 128 →
      lq32Tab T ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 16) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold lq32Tab; rw [hTl, hjj]
  rw [lq32Fast_eq]
  simp only []
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by omega) (by omega)
  set z := wordAbs32 zw with hzd
  have hzlo : (zLo32 j : ℝ) ≤ z := by
    unfold zLo32; rw [← wordAbs32_eq]; exact wordAbs32_le hz1
  have hzhi : z ≤ (zHi32 j : ℝ) := by
    unfold zHi32; rw [← wordAbs32_eq]; exact wordAbs32_le hz2.le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `k`
  obtain ⟨hkf, hkv0⟩ := lq32_kf hkk hq3
  set k : ℤ := (q : ℤ) - 128 with hkd
  have hkv : val (cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).setWidth
      64) - d32 w128f) = k := by rw [hkv0, hkd]; push_cast; ring
  have hkb : |(k : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  set kf := cvtF (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) + wAdd32) >>> 23).setWidth 64) -
    d32 w128f
  -- `s = k·CH + Lh`, exact
  have hsg : OnGrid ((k : ℝ) * ch + lh) := by
    have e : (k : ℝ) * ch + lh = ((k * nCH + nl : ℤ) : ℝ) * 2 ^ (-16 : ℤ) := by
      rw [hnCH, hnl]; push_cast
      rw [show (2 : ℝ) ^ (-16 : ℤ) = 1 / 2 ^ 16 by norm_num]; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have hn1 : |(nCH : ℝ)| ≤ 2 ^ 16 := by
      have : (nCH : ℝ) = ch * 2 ^ 16 := by rw [hnCH]; field_simp
      rw [this, abs_of_nonneg (mul_nonneg hch0 (by norm_num))]
      have := mul_le_mul_of_nonneg_right hch1 (by norm_num : (0 : ℝ) ≤ 2 ^ 16)
      linarith only [this]
    have hn2 : |(nl : ℝ)| ≤ 52 / 100 * 2 ^ 16 := by
      have : (nl : ℝ) = lh * 2 ^ 16 := by rw [hnl]; field_simp
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16)]
      exact mul_le_mul_of_nonneg_right hlh (by norm_num)
    have : |((k * nCH + nl : ℤ) : ℝ)| < 2 ^ 24 := by
      push_cast
      have h1 := abs_add_le ((k : ℝ) * nCH) nl
      rw [abs_mul] at h1
      have h2 := mul_le_mul hkb hn1 (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, hn2]
    exact_mod_cast this
  have hsb : |(k : ℝ) * ch + lh| ≤ 129 := by
    have := abs_add_le ((k : ℝ) * ch) lh
    rw [abs_mul, abs_of_nonneg hch0] at this
    have h2 := mul_le_mul hkb hch1 hch0 (by norm_num)
    linarith only [this, h2, hlh]
  have fs : Fin32 (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)) :=
    fma_fin hkf fCH fLh (big32 (by rw [hkv, vCH, vLh]; linarith only [hsb]))
  have vs : val (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)) = k * ch + lh := by
    rw [fma_exact fs (by rw [hkv, vCH, vLh]; exact hsg), hkv, vCH, vLh]
  -- `lo`
  have hklb : |(k : ℝ) * cl + ll| ≤ |(k : ℝ)| / 2 ^ 16 + 1 / 2 ^ 17 := by
    have := abs_add_le ((k : ℝ) * cl) ll
    rw [abs_mul] at this
    have h2 := mul_le_mul_of_nonneg_left hcl (abs_nonneg (k : ℝ))
    linarith only [this, h2, hll]
  obtain ⟨flo, elo, -⟩ := fma_step32 hkf fCL fLl (B := 1) (by
    rw [hkv, vCL, vLl]; linarith only [hklb, hkb]) (by norm_num)
  rw [hkv, vCL, vLl] at elo
  set lo := ExecFloat.Binary.fma kf (d32 P.wCL) (ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat)
  have hlob : |val lo| ≤ |(k : ℝ)| / 2 ^ 15 + 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val lo) (k * cl + ll)
    have h1 : 1 / 2 ^ 24 * |(k : ℝ) * cl + ll| ≤ |(k : ℝ)| / 2 ^ 16 + 1 / 2 ^ 17 := by
      have := mul_le_mul_of_nonneg_left hklb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
      have hk0 := abs_nonneg (k : ℝ)
      linarith only [this, hk0]
    linarith only [this, elo, h1, hklb, abs_nonneg (k : ℝ)]
  -- `w`
  obtain ⟨fm1, vm1⟩ := F32.of_decodes (w := wMOne32) (q := -1) (by decide +kernel)
  push_cast at vm1
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 5 / 256 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2.2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact abs_le.2 ⟨by linarith only [this.1], this.2⟩
    · exact ((hother hr1 z hzlo hzhi).1).trans (by norm_num)
  obtain ⟨fw, ew, -⟩ := fma_step32 fZ fR fm1 (B := 5 / 256) (by rw [vZ, vR, vm1]; exact hwsb)
    (by norm_num)
  rw [vZ, vR, vm1, show z * r + -1 = ws by rw [hwsd]; ring] at ew
  set w := ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits zw) (ExecFloat.Binary.ofNatBits
    (P.R.getD j 0).toNat) (d32 wMOne32)
  -- `|w| ≤ 5/256`: exact near `1`, small elsewhere
  have hz1q : r = 1 → |z - 1| ≤ 1 / 4 := by
    intro hr1
    have := (hone hr1).2.2 z hzlo hzhi
    exact abs_le.2 ⟨by linarith only [this.1], by linarith only [this.2]⟩
  have hone' : r = 1 → val w = ws := by
    intro hr1
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    rw [fma_val fw, vZ, vR, vm1, hR1, mul_one, show z + -1 = ws by rw [hwsd, hR1]; ring]
    refine roundAt_of_onGrid ?_
    rw [hwsd, hR1, mul_one]
    exact near1_sub_grid32 (by rw [← vZ]; exact onGrid_val fZ) (hz1q hr1)
  have hwm : -(9 / 512) ≤ val w ∧ val w ≤ 5 / 256 := by
    by_cases hr1 : r = 1
    · rw [hone' hr1, hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact (hone hr1).2.2 z hzlo hzhi
    · have h1 := (hother hr1 z hzlo hzhi).1
      have := abs_sub_abs_le_abs_sub (val w) ws
      have h2 : 1 / 2 ^ 24 * |ws| ≤ 1 / 2 ^ 24 * (1 / 256) :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
      have h3 : |val w| ≤ 1 / 255 := by linarith only [this, ew, h1, h2]
      exact ⟨by linarith only [(abs_le.1 h3).1], by linarith only [(abs_le.1 h3).2]⟩
  have hwb : |val w| ≤ 5 / 256 := abs_le.2 ⟨by linarith only [hwm.1], hwm.2⟩
  -- the tail
  obtain ⟨ft, et⟩ := lq32Tail_spec hI fw flo hwb (by
    have hk0 := abs_nonneg (k : ℝ); linarith only [hlob, hkb])
  set t := lq32Tail P w lo
  set cs := ([c0, c1, c2, c3] : List ℚ).map (fun q : ℚ => (q : ℝ))
  -- the approximation
  have hφ := p1Approx hL0 hI.poly (w := val w) hwm hwb (by norm_num : (5 : ℝ) / 256 < 1)
  set φ := 3 / 2 ^ 27 + (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * L) with hφd
  have hφ1 : φ ≤ 1 / 2 ^ 25 := by
    have : (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * L) ≤
        (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * (69 / 100)) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (mul_le_mul_of_nonneg_left hL1' (by norm_num))
    have h2 : (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * (69 / 100)) ≤ 1 / 2 ^ 27 := by norm_num
    rw [hφd]; linarith only [this, h2]
  -- `log_b x`
  have hdec := lq_decomp (L := L) hz0 hr0' (k := k) hzx
  set Y := Real.log (val x) / L with hYd
  have hsum := p1_sum (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) (Lb := Real.log 2 / L) (k := k)
    (CH := ch) (CL := cl) (Lh := lh) (Ll := ll) (lam := -Real.log r / L)
    (εC := |(k : ℝ)| / 2 ^ 40) (εT := 1 / 2 ^ 40) hL0 (by norm_num : (5 : ℝ) / 256 < 1) ew hwb
    hwsb hφ elo et
    (by rw [abs_mul, show (ch : ℝ) + cl - Real.log 2 / L = ch + cl - Real.log 2 / baseL b2 from rfl]
        have := mul_le_mul_of_nonneg_left hCL (abs_nonneg (k : ℝ))
        linarith only [this])
    hlam
  rw [← hdec] at hsum
  rw [← vs] at hsum
  set s := ExecFloat.Binary.fma kf (d32 P.wCH) (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)
  -- `|log x|`
  have hlz := abs_log_le hz7 hz141
  have hxk : val x = z * 2 ^ k := hzx.symm
  have hlx : Real.log (val x) = k * Real.log 2 + Real.log z := by
    rw [hxk, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set G := |Real.log (val x)| with hGd
  have hYG : |Y| = G / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hG0 : 0 ≤ G := abs_nonneg _
  have hGY : G ≤ |Y| := by
    rw [hYG, le_div_iff₀ hL0]; exact mul_le_of_le_one_right hG0 hL2'
  have hGmax : G ≤ 90 := by
    rw [hGd, hlx]
    have := abs_add_le ((k : ℝ) * Real.log 2) (Real.log z)
    rw [abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2)] at this
    have h2 := mul_le_mul_of_nonneg_right hkb (by linarith only [hl2] : (0 : ℝ) ≤ Real.log 2)
    linarith only [this, h2, hlz, hl2']
  have hYmax : |Y| ≤ 131 := by
    rw [hYG, div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hL1' (by norm_num : (0 : ℝ) ≤ 131)
    linarith only [this, hGmax]
  -- the last addition
  have hfin : ∀ E : ℝ, E ≤ 1 → |val s + val t - Y| ≤ E →
      Fin32 (s + t) ∧ |val (s + t) - (val s + val t)| ≤ 1 / 2 ^ 24 * |val s + val t| + 1 / 2 ^ 150 := by
    intro E hE1 hE
    have hb : |val s + val t| ≤ 132 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y; linarith only [this, hE, hE1, hYmax]
    have f := add_fin fs ft (big32 (by linarith only [hb]))
    refine ⟨f, ?_⟩
    have := halfUlp_le (val s + val t)
    have e := (ExecFloat.Binary.abs_toReal_add_sub_le f).trans this
    rw [uη32] at e; exact e
  have hfinal : |val (s + t) - Y| ≤ 2 * (1 / 2 ^ 24) * |Y| → |val (s + t) - Y| ≤ 2 * ulp Y := by
    intro h; have := ulp_ge Y
    rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this; linarith only [h, this]
  by_cases hsp : k = 0 ∧ r = 1
  · -- near `1`, `k = 0`
    obtain ⟨hk0, hr1⟩ := hsp
    obtain ⟨hlh0, hll0, -⟩ := hone hr1
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    have vs0 : val s = 0 := by rw [vs, hk0', hlh0]; push_cast; ring
    have vlo : val lo = 0 := by
      have hg : OnGrid (val kf * val (d32 P.wCL) + val (ExecFloat.Binary.ofNatBits
          (P.Ll.getD j 0).toNat : Binary32)) := by
        rw [hkv, vCL, vLl, hk0', hll0]
        simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
      rw [fma_exact flo hg, hkv, vCL, vLl, hk0', hll0]; push_cast; ring
    have vw := hone' hr1
    rw [vlo] at et
    have hxz : val x = z := by rw [hxk, hk0]; simp
    have hwsz : ws = z - 1 := by rw [hwsd, hR1, mul_one]
    have hYw : Y = Real.log (1 + val w) / L := by
      rw [hYd, hxz, vw, hwsz]; ring_nf
    have hsum0 : ∀ {B : ℝ}, |val t| ≤ B → B ≤ 2000 → Fin32 (s + t) ∧ val (s + t) = val t := by
      intro B hB hB1
      have f := add_fin fs ft (big32 (by rw [vs0, zero_add]; linarith only [hB, hB1]))
      refine ⟨f, ?_⟩
      rw [add_val f, vs0, zero_add]; exact roundAt_of_onGrid (onGrid_val ft)
    by_cases hz1 : z = 1
    · have hw0 : val w = 0 := by rw [vw, hwsz, hz1, sub_self]
      have hY0 : Y = 0 := by rw [hYw, hw0]; simp
      rw [hw0] at et
      simp only [zero_mul, add_zero, abs_zero, mul_zero, sub_zero] at et
      obtain ⟨f, hv⟩ := hsum0 (B := 1) (by linarith only [et]) (by norm_num)
      refine ⟨f, ?_⟩
      rw [hv, hY0, sub_zero]
      obtain ⟨c, hc, hu, -⟩ := ulp_spec (0 : ℝ)
      rw [hu]
      have : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
      rw [show (2 : ℝ) ^ (-149 : ℤ) = 2 / 2 ^ 150 by norm_num] at this
      linarith only [this, et]
    · have h24 : 1 / 2 ^ 24 ≤ |z - 1| :=
        near1_grid32 (by rw [← vZ]; exact onGrid_val fZ) (hz1q hr1) hz1
      have ht := lq32_one_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) rfl (by norm_num) hL1' hL2'
        hwb (by rw [vw, hwsz]; exact h24) hφ1 hφ (abs_log_one_add_ge32 hwb) et
      rw [← hYw] at ht
      obtain ⟨f, hv⟩ := hsum0 (B := 132) (by
        have h1 := abs_sub_abs_le_abs_sub (val t) Y
        have h2 := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 24))
        linarith only [h1, h2, ht]) (by norm_num)
      exact ⟨f, hfinal (by rw [hv]; exact ht)⟩
  · -- elsewhere: `|log x|` is at least `1/58`, and `|w|`, `|w*|` at most `0.23·|log x|`
    have hGb : 1 / 58 ≤ G ∧ 26 / 100 * |(k : ℝ)| ≤ G ∧ |val w| ≤ 23 / 100 * G ∧
        |ws| ≤ 23 / 100 * G := by
      by_cases hk0 : k = 0
      · have hr1 : r ≠ 1 := fun h => hsp ⟨hk0, h⟩
        have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
        obtain ⟨hws256, hfar⟩ := hother hr1 z hzlo hzhi
        have hGz : G = |Real.log z| := by rw [hGd, hlx, hk0', zero_mul, zero_add]
        have h58 := abs_log_far32 hz0 hfar
        have hw255 : |val w| ≤ 1 / 255 := by
          have := abs_sub_abs_le_abs_sub (val w) ws
          have h2 : 1 / 2 ^ 24 * |ws| ≤ 1 / 2 ^ 24 * (1 / 256) :=
            mul_le_mul_of_nonneg_left hws256 (by norm_num)
          linarith only [this, ew, hws256, h2]
        rw [hGz, hk0', abs_zero]
        exact ⟨h58, by linarith only [h58], by linarith only [hw255, h58],
          by linarith only [hws256, h58]⟩
      · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
        have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
        rw [abs_neg, sub_neg_eq_add, abs_mul,
          abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2), ← hlx] at h
        have := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (k : ℝ))
        exact ⟨by linarith only [h, this, hk1, hlz], by linarith only [h, this, hk1, hlz],
          by linarith only [h, this, hk1, hlz, hwb], by linarith only [h, this, hk1, hlz, hwsb]⟩
    obtain ⟨hG58, hGk, hwG, hwsG⟩ := hGb
    have hdivL : ∀ {a : ℝ}, a ≤ 23 / 100 * G → a / L ≤ 23 / 100 * |Y| := fun h => by
      rw [hYG, ← mul_div_assoc]; exact div_le_div_of_nonneg_right h hL0.le
    have hE := lq32_gen_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) (L := L) (Y := Y)
      (w := val w) (ws := ws) (lo := val lo) (kcl := k * cl + ll) (εC := |(k : ℝ)| / 2 ^ 40)
      (εT := 1 / 2 ^ 40) (P0 := hornR cs (val w)) rfl (by norm_num) (by norm_num) hL1' hL2'
      (by linarith only [hG58, hGY]) (hdivL hwG) (hdivL hwsG) hwb
      (by linarith only [hklb, hGk, hG58, hGY]) (by linarith only [hlob, hGk, hG58, hGY])
      (by linarith only [hGk, hGY, hG58]) (by linarith only [hG58, hGY]) hφ1 hφ
      (abs_log_one_add_le32 hwb)
    obtain ⟨f, hr⟩ := hfin _ (by
      have := mul_le_mul_of_nonneg_left hYmax (by norm_num : (0 : ℝ) ≤ 99 / 100 * (1 / 2 ^ 24))
      linarith only [this, hE]) hsum
    exact ⟨f, hfinal (p1_round (by norm_num) (by norm_num) (by norm_num) hsum hr
      (by linarith only [hE]))⟩

end Mathri.Log2
