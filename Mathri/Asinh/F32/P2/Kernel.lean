/-
The kernel of `asinhf_p2`, `acoshf_p2` and `atanhf_p2` (`Mathri.Asinh.a2Ker`): within `2u·log X`
of `log X`, `X = (vh + vl)·2^n`, on binary32 `1 ≤ vh < 2^126`, `|vl| ≤ vh/2^23`, `n ≤ 3` and
`X ≥ 1 + 2^-13` (`a2Ker_spec`), with no axiom.

With `vh = 2^k·z`, `K = k + n`, `1 + w* = z·R`, `V = vl·2^-k` and `c* = V·R`,

    log X = K·log 2 + λ + log(1 + w*) + log(1 + c*/(1 + w*)),

and the kernel of `logf_p1` with `lo2 ≈ lo + c*·(1 - w)` in place of `lo`
(`Mathri.Asinh.a2_lo2`):

* `R = 1`, `K = 0` (near `1`): `w = w* ≥ 2^-14`, `s = lo = 0`, the result is `t`
  (`Mathri.Asinh.a2_one_real`);
* otherwise as in `Mathri.Log2.lq32Fast_spec` (`Mathri.Asinh.a2_gen_bound`).
-/
module

public import Mathri.Asinh.F32.P2.Fn
import Mathri.F32.EFT
import Mathri.Log2.F32.P1.Red
import Mathri.Log2.F32.P1.Err
import Mathri.Asinh.F32.P2.Ops
import Mathri.Asinh.F32.P2.KerOps
import Mathri.Asinh.F32.P2.KerGen

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel, through its tail. -/
private theorem a2Ker_eq (P : LQ32Words) (vh vl : Binary32) (adj : BitVec 32) :
    a2Ker P vh vl adj =
      let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh)
      let kk := (ix + wAdd32) >>> 23
      let iw := (ix + wAdd32) >>> 16
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat :
        Binary32)
      let w := ExecFloat.Binary.fma z (lq32Tab P.R iw) (d32 wMOne32)
      let kf := cvtF ((kk + adj).setWidth 64) - d32 w128f
      let c := (vl * a2Sc kk) * lq32Tab P.R iw
      ExecFloat.Binary.fma kf (d32 P.wCH) (lq32Tab P.Lh iw) +
        lq32Tail P w (ExecFloat.Binary.fma (-w) c
          (ExecFloat.Binary.fma kf (d32 P.wCL) (lq32Tab P.Ll iw) + c)) := rfl

/-- `log X = K·log 2 + log z + log(1 + c*/(1 + w*))`. -/
private theorem a2_logX {vh vl z r V : ℝ} {k : ℤ} {n : ℕ} (hz : 0 < z) (hr : 0 < r)
    (hvh : z * 2 ^ k = vh) (hV : V = vl * 2 ^ (-k)) (hzV : 0 < z + V) :
    Real.log ((vh + vl) * 2 ^ n) =
      ((k + n : ℤ) : ℝ) * Real.log 2 + Real.log z + Real.log (1 + V * r / (1 + (z * r - 1))) := by
  have hp : (0 : ℝ) < 2 ^ k := zpow_pos (by norm_num) k
  have e1 : vh + vl = (z + V) * 2 ^ k := by
    rw [hV, ← hvh, add_mul, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero,
      mul_one]
  have e2 : (vh + vl) * 2 ^ n = (z + V) * 2 ^ (k + n : ℤ) := by
    rw [e1, zpow_add₀ (by norm_num), zpow_natCast]; ring
  have e3 : z + V = z * (1 + V * r / (1 + (z * r - 1))) := by
    field_simp
    ring
  have h1 : 0 < 1 + V * r / (1 + (z * r - 1)) := by
    have := e3 ▸ hzV; exact (pos_iff_pos_of_mul_pos this).1 hz |>.trans_le le_rfl
  rw [e2, Real.log_mul hzV.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, e3,
    Real.log_mul hz.ne' h1.ne']
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The kernel**: within `2u·log X` of `log X`. -/
theorem a2Ker_spec {P : LQ32Words} {ch cl c0 c1 c2 c3 : ℚ}
    (hI : LQ32Inst false P ch cl c0 c1 c2 c3) {vh vl : Binary32} {adj : BitVec 32} {n : ℕ}
    (hadj : adj.toNat = n) (hn : n ≤ 3) (fh : Fin32 vh) (fl : Fin32 vl)
    (h1 : 1 ≤ val vh) (h2 : val vh < 2 ^ (126 : ℤ)) (hl : |val vl| ≤ val vh / 2 ^ 23)
    (hX : 1 + 1 / 2 ^ 13 ≤ (val vh + val vl) * 2 ^ n) :
    Fin32 (a2Ker P vh vl adj) ∧
      |val (a2Ker P vh vl adj) - Real.log ((val vh + val vl) * 2 ^ n)| ≤
        2 * (1 / 2 ^ 24) * Real.log ((val vh + val vl) * 2 ^ n) := by
  obtain ⟨⟨fCH, vCH⟩, ⟨fCL, vCL⟩, -⟩ := hI.words
  obtain ⟨⟨nCH, hnCH⟩, hch0, hch1, hcl, hCL⟩ := lq32Base_spec hI.base
  rw [baseL_false, div_one] at hCL
  -- the reduction and the entry
  obtain ⟨hw1, hw2⟩ := word_of_val fh h1 h2
  have h1' : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits vh := by omega
  have h2' : ExecFloat.Binary.toNatBits vh < 0x7f800000 := by omega
  obtain ⟨-, hxv⟩ := f32_self h1' h2'
  obtain ⟨q, j, zw, -, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ :=
    lq32_red_word (ExecFloat.Binary.toNatBits vh) h1' h2'
  rw [← hxv] at hzx
  have hq : 128 ≤ q ∧ q ≤ 254 := by rw [a2_kk _ h2'] at hkk; omega
  obtain ⟨hRl, hLhl, hLll, hT⟩ := lq32Tab_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr32, ⟨nl, hnl⟩, hlh, hll, hlam, hone, hother⟩ := lq32Entry_spec hE
  rw [baseL_false] at hlam
  have hTab : ∀ T : List (BitVec 32), T.length = 128 →
      lq32Tab T ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 16) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold lq32Tab; rw [hTl, hjj]
  rw [a2Ker_eq]
  simp only []
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  obtain ⟨fZ, vZ⟩ := f32_word (a := zw) (by unfold wOff32 at hz1; omega)
    (by unfold wOff32 at hz2; omega)
  set z := Log2.wordAbs32 zw with hzd
  have hzlo : (zLo32 j : ℝ) ≤ z := by
    unfold zLo32; rw [← wordAbs32_eq]; exact wordAbs32_le hz1
  have hzhi : z ≤ (zHi32 j : ℝ) := by
    unfold zHi32; rw [← wordAbs32_eq]; exact wordAbs32_le hz2.le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `K`
  have hkn : (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23) + adj).toNat =
      q + n := by
    rw [BitVec.toNat_add, hkk, hadj]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨hkf, hkv0⟩ := a2_kf hkn (by omega)
  set K : ℤ := (q : ℤ) + n - 128 with hKd
  have hkv : val (cvtF ((((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23) +
      adj).setWidth 64) - d32 w128f) = K := by rw [hkv0, hKd]; push_cast; ring
  have hK0 : 0 ≤ K := by omega
  have hkb : |(K : ℝ)| ≤ 129 := by
    rw [← Int.cast_abs]
    have : |K| ≤ 129 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  set kf := cvtF ((((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23) +
      adj).setWidth 64) - d32 w128f
  -- `s = K·CH + Lh`, exact
  have hsg : OnGrid ((K : ℝ) * ch + lh) := by
    have e : (K : ℝ) * ch + lh = ((K * nCH + nl : ℤ) : ℝ) * 2 ^ (-16 : ℤ) := by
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
    have : |((K * nCH + nl : ℤ) : ℝ)| < 2 ^ 24 := by
      push_cast
      have h1 := abs_add_le ((K : ℝ) * nCH) nl
      rw [abs_mul] at h1
      have h2 := mul_le_mul hkb hn1 (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, hn2]
    exact_mod_cast this
  have hsb : |(K : ℝ) * ch + lh| ≤ 130 := by
    have := abs_add_le ((K : ℝ) * ch) lh
    rw [abs_mul, abs_of_nonneg hch0] at this
    have h2 := mul_le_mul hkb hch1 hch0 (by norm_num)
    linarith only [this, h2, hlh]
  have fs : Fin32 (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)) :=
    fma_fin hkf fCH fLh (big32 (by rw [hkv, vCH, vLh]; linarith only [hsb]))
  have vs : val (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)) = K * ch + lh := by
    rw [fma_exact fs (by rw [hkv, vCH, vLh]; exact hsg), hkv, vCH, vLh]
  -- `lo`
  have hklb : |(K : ℝ) * cl + ll| ≤ |(K : ℝ)| / 2 ^ 16 + 1 / 2 ^ 17 := by
    have := abs_add_le ((K : ℝ) * cl) ll
    rw [abs_mul] at this
    have h2 := mul_le_mul_of_nonneg_left hcl (abs_nonneg (K : ℝ))
    linarith only [this, h2, hll]
  obtain ⟨flo, elo, -⟩ := fma_step32 hkf fCL fLl (B := 1) (by
    rw [hkv, vCL, vLl]; linarith only [hklb, hkb]) (by norm_num)
  rw [hkv, vCL, vLl] at elo
  set lo := ExecFloat.Binary.fma kf (d32 P.wCL) (ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat)
  have hlob : |val lo| ≤ |(K : ℝ)| / 2 ^ 15 + 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val lo) (K * cl + ll)
    have h1 : 1 / 2 ^ 24 * |(K : ℝ) * cl + ll| ≤ |(K : ℝ)| / 2 ^ 16 + 1 / 2 ^ 17 := by
      have := mul_le_mul_of_nonneg_left hklb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
      have hk0 := abs_nonneg (K : ℝ)
      linarith only [this, hk0]
    linarith only [this, elo, h1, hklb, abs_nonneg (K : ℝ)]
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
  -- the low part
  set k : ℤ := (q : ℤ) - 128 with hkd
  obtain ⟨fsc, vsc⟩ := a2Sc_spec hkk hq.1 hq.2
  have hsc : (2 : ℝ) ^ ((128 : ℤ) - q) = 2 ^ (-k) := by rw [hkd, neg_sub]
  rw [hsc] at vsc
  set V := val vl * 2 ^ (-k) with hVd
  have hpk : (0 : ℝ) < 2 ^ (-k) := zpow_pos (by norm_num) _
  have hVz : |V| ≤ z / 2 ^ 23 := by
    rw [hVd, abs_mul, abs_of_pos hpk]
    have := mul_le_mul_of_nonneg_right hl hpk.le
    have e : val vh / 2 ^ 23 * 2 ^ (-k) = z / 2 ^ 23 := by
      rw [← hzx, mul_div_right_comm, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel,
        zpow_zero, mul_one]
    linarith only [this, e]
  have hV : |V| ≤ 1 / 2 ^ 22 := by linarith only [hVz, hz141]
  have hcs : |V * r| ≤ (1 + 5 / 256) / 2 ^ 23 := by
    rw [abs_mul, abs_of_pos hr0']
    have := mul_le_mul_of_nonneg_right hVz hr0'.le
    have e : z / 2 ^ 23 * r = (1 + ws) / 2 ^ 23 := by rw [hwsd]; ring
    linarith only [this, e, hwsb, (abs_le.1 hwsb).2]
  have fm : Fin32 (vl * a2Sc (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23))) :=
    mul_fin fl fsc (by rw [vsc]; exact big32 (by linarith only [hV]))
  have em : |val (vl * a2Sc (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23)))
      - V| ≤ 1 / 2 ^ 24 * |V| + 1 / 2 ^ 150 := by
    have := mul_err fm; rwa [uη32, vsc] at this
  have hlo64 : |val lo| ≤ 1 / 64 := by linarith only [hlob, hkb]
  obtain ⟨fl2, el2⟩ := a2_lo2 flo fw fm fR hlo64 hwb
    (by rw [vR, abs_of_pos hr0']; exact hr32) hV (by rw [vR]; linarith only [hcs]) em
  rw [vR] at el2
  set lo2 := ExecFloat.Binary.fma (-w) ((vl * a2Sc (((BitVec.ofNat 32
    (ExecFloat.Binary.toNatBits vh) + wAdd32) >>> 23))) * ExecFloat.Binary.ofNatBits
      (P.R.getD j 0).toNat) (lo + (vl * a2Sc (((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits vh) +
        wAdd32) >>> 23))) * ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat)
  have hlo2b : |val lo2| ≤ 1 := by
    have h0 := abs_sub_abs_le_abs_sub (val lo2) (val lo + V * r * (1 - val w))
    have h2 : |V * r * (1 - val w)| ≤ 1 / 2 ^ 20 := by
      rw [abs_mul]
      have : |1 - val w| ≤ 2 := by
        have := abs_sub (1 : ℝ) (val w); rw [abs_one] at this; linarith only [this, hwb]
      have := mul_le_mul hcs this (abs_nonneg _) (by norm_num)
      linarith only [this]
    have := abs_add_le (val lo) (V * r * (1 - val w))
    linarith only [h0, this, h2, el2, hlo64, abs_nonneg (val lo)]
  -- the tail
  obtain ⟨ft, et⟩ := lq32Tail_spec hI fw fl2 hwb hlo2b
  set t := lq32Tail P w lo2
  set cs := ([c0, c1, c2, c3] : List ℚ).map (fun q : ℚ => (q : ℝ))
  -- the approximation
  have hφ := p1Approx (by rw [baseL_false]; norm_num) hI.poly (w := val w) hwm hwb
    (by norm_num : (5 : ℝ) / 256 < 1)
  rw [baseL_false] at hφ
  have hφ1 : 3 / 2 ^ 27 + (5 / 256 : ℝ) ^ 8 / ((1 - 5 / 256) * 1) ≤ 1 / 2 ^ 25 := by norm_num
  -- `log X`
  have hvh : z * 2 ^ k = val vh := hzx
  have hzV : 0 < z + V := by
    have := (abs_le.1 hVz).1; linarith only [this, hz7]
  have hY := a2_logX (n := n) hz0 hr0' hvh hVd hzV
  have hKk : ((k + n : ℤ) : ℝ) = K := by rw [hkd, hKd]; push_cast; ring
  rw [hKk, ← hwsd] at hY
  set Y := Real.log ((val vh + val vl) * 2 ^ n) with hYd
  have hY0 : 0 ≤ Y := Real.log_nonneg (by linarith only [hX])
  have hfinal : |val (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) + t) - Y| ≤ 2 * (1 / 2 ^ 24) * |Y| →
      |val (ExecFloat.Binary.fma kf (d32 P.wCH)
      (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat) + t) - Y| ≤ 2 * (1 / 2 ^ 24) * Y := by
    rw [abs_of_nonneg hY0]; exact id
  set s := ExecFloat.Binary.fma kf (d32 P.wCH) (ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat)
  by_cases hsp : K = 0 ∧ r = 1
  · -- near `1`, `K = 0`
    obtain ⟨hK0', hr1⟩ := hsp
    obtain ⟨hlh0, hll0, -⟩ := hone hr1
    have hk0' : (K : ℝ) = 0 := by rw [hK0']; norm_num
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    have hk0 : k = 0 := by omega
    have hn0 : n = 0 := by omega
    have vs0 : val s = 0 := by rw [vs, hk0', hlh0]; push_cast; ring
    have vlo : val lo = 0 := by
      have hg : OnGrid (val kf * val (d32 P.wCL) + val (ExecFloat.Binary.ofNatBits
          (P.Ll.getD j 0).toNat : Binary32)) := by
        rw [hkv, vCL, vLl, hk0', hll0]
        simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
      rw [fma_exact flo hg, hkv, vCL, vLl, hk0', hll0]; push_cast; ring
    have vw := hone' hr1
    rw [vlo, abs_zero, mul_zero, zero_add] at el2
    rw [hR1, mul_one] at el2 hcs
    have hwsz : ws = z - 1 := by rw [hwsd, hR1, mul_one]
    have hvz : val vh = z := by rw [← hvh, hk0, zpow_zero, mul_one]
    have hVv : V = val vl := by rw [hVd, hk0, neg_zero, zpow_zero, mul_one]
    have hw14 : 1 / 2 ^ 14 ≤ val w := by
      rw [hn0, pow_zero, mul_one] at hX
      have := (abs_le.1 hl).2
      rw [vw, hwsz]; rw [hvz] at hX this
      linarith only [hX, this, hz141]
    have ht := a2_one_real (u := 1 / 2 ^ 24) (η := 1 / 2 ^ 150) (w := val w) (c := V)
      (lo2 := val lo2) (P0 := hornR cs (val w)) (Elo := 0 + 1 / 2 ^ 43) rfl
      (by norm_num) (by norm_num) hw14 hwm.2 (by linarith only [hcs]) hφ1
      (by rw [div_one] at hφ; exact hφ) el2 (by norm_num) et
    have hYw : Y = Real.log (1 + val w) + Real.log (1 + V / (1 + val w)) := by
      rw [hY, hk0', zero_mul, zero_add, vw, hwsz, hR1, mul_one]; ring_nf
    rw [← hYw] at ht
    have hY1 : Y ≤ 1 := by
      rw [hYw]
      have h3 := Real.log_le_sub_one_of_pos (by linarith only [hwm.1] : (0 : ℝ) < 1 + val w)
      obtain ⟨-, hc2⟩ := a2_lc (c := V) (by linarith only [hcs]) hwb
      have h4 := (abs_le.1 hc2).2
      linarith only [h3, h4, hwm.2]
    have htb : |val t| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub (val t) Y
      rw [abs_of_nonneg hY0] at h1
      linarith only [h1, ht.2, hY1, hY0]
    have f := add_fin fs ft (big32 (by rw [vs0, zero_add]; linarith only [htb]))
    refine ⟨f, ?_⟩
    rw [add_val f, vs0, zero_add, roundAt_of_onGrid (onGrid_val ft)]
    exact ht.2
  · -- elsewhere
    have hKi : (K : ℝ) = 0 ∨ 1 ≤ |(K : ℝ)| := by
      by_cases hk0 : K = 0
      · left; rw [hk0]; norm_num
      · right; rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hfar : (K : ℝ) = 0 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 57 ∨ 1 + 1 / 57 ≤ z) := by
      intro hk0
      have hr1 : r ≠ 1 := fun h => hsp ⟨by exact_mod_cast hk0, h⟩
      exact hother hr1 z hzlo hzhi
    obtain ⟨E, hsum, hE, hYm⟩ := a2_gen_case (K := K) (ch := ch) (cl := cl) (lh := lh) (ll := ll)
      (r := r) (z := z) (ws := ws) (w := val w) (lo := val lo) (lo2 := val lo2) (t := val t)
      (cs := V * r) (P0 := hornR cs (val w)) (φ := 3 / 2 ^ 27 + (5 / 256 : ℝ) ^ 8 /
        ((1 - 5 / 256) * 1)) hY (by rw [hwsd]; ring) hz7 hz141 hr0' hkb hKi hfar ew hwb hwsb hφ hφ1
      elo hklb hlob
      el2 (by linarith only [hcs]) et hCL hlam
    rw [← vs] at hsum
    have hb : |val s + val t| ≤ 92 := by
      have := abs_sub_abs_le_abs_sub (val s + val t) Y
      have h2 : E ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hYm (by norm_num : (0 : ℝ) ≤ 99 / 100 * (1 / 2 ^ 24))
        linarith only [this, hE]
      linarith only [this, hsum, h2, hYm]
    have f := add_fin fs ft (big32 (by linarith only [hb]))
    have hr : |val (s + t) - (val s + val t)| ≤ 1 / 2 ^ 24 * |val s + val t| + 1 / 2 ^ 150 := by
      rw [add_val f]; have := round_err (val s + val t); rwa [uη32] at this
    exact ⟨f, hfinal (p1_round (by norm_num) (by norm_num) (by norm_num) hsum hr hE)⟩

end Mathri.Asinh
