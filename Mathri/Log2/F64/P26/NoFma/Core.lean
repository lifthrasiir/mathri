/-
The fast path of the FMA-free binary64 `log2_p26` and `log_p26` (`Mathri.Log2.F64.P26.NoFma.Fn`):
within `2^p` ulp on every positive normal `x` (`lr64nFast_spec`), for an instance of the FMA
program (`Mathri.Log2.LR64Inst`) whose polynomial error `φ` also meets `2^12·u + 1.51·φ·L ≤ 2^p·u`.

The three cases of `Mathri.Log2.F64.PnCore` (`Mathri.Log2.lrn_one_real`, `lrn_far_real`,
`lrn_k_real`), each within `2^12·u·|log_b x| + 1.51·φ·L·|log_b x| + 16η`.
-/
module

public import Mathri.Log2.F64.P26.NoFma.Fn
public import Mathri.Log2.F64.P26.NoFma.Kernel
public import Mathri.Log2.F64.PnCore
import Mathri.Log2.F64.P26.NoFma.Err
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An instance's obligations hold for any program of its polynomial with the same coefficients. -/
theorem LR64Inst.ofQc {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p) (Q' : LRQ) (h : Q'.Qc = Q.Qc) : LR64Inst b2 P Q' c c0 φ p where
  dec := hI.dec
  base := hI.base
  tab := hI.tab
  φb := hI.φb
  poly := by rw [h]; exact hI.poly
  acc := hI.acc

/-- The fast path, through `a`. -/
private theorem lr64nFast_eq (P : LR64Words) (Q : LRQ) (x : Binary64) :
    lr64nFast P Q x =
      let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd) >>> 52
      let iw := (ix + wAdd) >>> 45
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat :
        Binary64)
      let w := z * l64Tab P.R iw - d64 wOne64
      w * w * Q.qf w (w * w) +
        lrnA P w ((cvt64F kk - d64 w1024) * d64 P.wC + l64Tab P.T iw) := rfl

/-- `a = w·C0 + s` (or `s + w` with `C0 = 1`): finite, within `2u·|w·C0| + u·|w·C0 + s| + 3η`. -/
private theorem lrnA_step {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
    (hadd : P.addA = true → c0 = 1) {w s : Binary64} (fw : Fin64 w) (fs : Fin64 s)
    (hw : |val w * c0| ≤ 1) (hb : |val w * c0 + val s| ≤ 1200) :
    Fin64 (lrnA P w s) ∧
      |val (lrnA P w s) - (val w * c0 + val s)| ≤
        2 / 2 ^ 53 * |val w * c0| + 1 / 2 ^ 53 * |val w * c0 + val s| + 3 * (1 / 2 ^ 1075) := by
  unfold lrnA
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← vc0] at hw hb ⊢
    obtain ⟨f, e⟩ := mul_add_two fw hc0 fs (B := 1200) (hw.trans (by norm_num)) hb (by norm_num)
    exact ⟨f, by linarith only [e]⟩
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd hA]; norm_num
    rw [h1, mul_one] at hb ⊢
    have f := add_fin fs fw (big4096 (by rw [add_comm]; linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val w)
    rw [← add_val f, add_comm (val s)] at this
    have h0 := abs_nonneg (val w)
    linarith only [this, h0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lr64nFast_spec {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p)
    (hacc : 4097 / 2 ^ 53 + 151 / 100 * φ * baseLUp b2 ≤ 2 ^ p / 2 ^ 53) {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lr64nFast P Q x) ∧
      |val (lr64nFast P Q x) - Real.log (val x) / baseL b2| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  obtain ⟨hCb, -, hC0, hC1, hadd, hc0b⟩ := lrBase_spec hI.base
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  set L := baseL b2 with hLd
  have hL0 : 0 < L := by linarith only [hL1']
  obtain ⟨hφ0', hφ1'⟩ := hI.φb
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hφ0'
  have hφ1 : (φ : ℝ) ≤ 1 / 2 ^ 20 := by have := (Rat.cast_le (K := ℝ)).2 hφ1'; push_cast at this; exact this
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  obtain ⟨hRl, hTl, hT⟩ := lrTab_spec hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr32, htb, hlam, hone, hother⟩ := lrEntry_spec hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  rw [lr64nFast_eq]
  simp only []
  rw [hTab _ hRl, hTab _ hTl, hzw]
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
  obtain ⟨fa, va⟩ := F64.of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hkb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hkf : Fin64 (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) -
      d64 w1024) :=
    sub_fin fkd fa (by
      rw [vkd, va, show ((q : ℝ) - 1024) = (k : ℝ) by rw [hkd]; push_cast; ring]
      exact hkb.trans (by norm_num))
  have hkv : val (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) -
      d64 w1024) = k := by
    rw [sub_exact hkf ?_, vkd, va]
    · rw [hkd]; push_cast; ring
    rw [vkd, va, show ((q : ℝ) - 1024) = (k : ℝ) by rw [hkd]; push_cast; ring]
    exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  set kf := cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - d64 w1024
  -- `s = RN(RN(k·C) + T)`
  have hkc : |(k : ℝ) * c| ≤ 1024 := by
    rw [abs_mul, abs_of_nonneg hC0]
    have := mul_le_mul hkb hC1 hC0 (by norm_num); linarith only [this]
  have hsb : |(k : ℝ) * c + t| ≤ 1025 := by
    have := abs_add_le ((k : ℝ) * c) t
    linarith only [this, hkc, htb]
  obtain ⟨fs, es⟩ := mul_add_two hkf fC fT (B := 1100) (by rw [hkv, vC]; linarith only [hkc])
    (by rw [hkv, vC, vT]; linarith only [hsb]) (by norm_num)
  rw [hkv, vC, vT] at es
  replace es : |val (kf * d64 P.wC + ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat) -
      ((k : ℝ) * c + t)| ≤ 2 / 2 ^ 53 * |(k : ℝ) * c| + 1 / 2 ^ 53 * |(k : ℝ) * c + t| +
        3 * (1 / 2 ^ 1075) := by linarith only [es]
  set s := kf * d64 P.wC + ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat
  have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
  have hs0 : k = 0 → val s = t := by
    intro hk0
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have fm : Fin64 (kf * d64 P.wC) := mul_fin hkf fC (by rw [hkv, vC, hk0', zero_mul, abs_zero]; positivity)
    have vm : val (kf * d64 P.wC) = 0 := by rw [mul_val fm, hkv, vC, hk0', zero_mul, r0]
    rw [add_val fs, vm, zero_add, roundAt_of_onGrid (onGrid_val fT), vT]
  -- `w = RN(RN(z·r) - 1)`
  obtain ⟨f1, v1⟩ := F64.of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  push_cast at v1
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 1 / 256 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact this.trans (by norm_num)
    · exact (hother hr1 z hzlo hzhi).1
  have hzr : |val (ExecFloat.Binary.ofNatBits zw : Binary64) *
      val (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64)| ≤ 2 := by
    rw [vZ, vR]
    have := abs_sub_abs_le_abs_sub (z * r) 1
    have e : z * r - 1 = ws := by rw [hwsd]
    rw [abs_one, e] at this; linarith only [this, hwsb]
  have h2 := hzr
  rw [vZ, vR] at h2
  obtain ⟨fp, ep, -⟩ := mul_step fZ fR hzr (by norm_num)
  rw [vZ, vR] at ep
  set pz := (ExecFloat.Binary.ofNatBits zw : Binary64) *
    ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat
  have hp1 : |val pz - 1| ≤ 1 / 128 := by
    have e : val pz - 1 = (val pz - z * r) + ws := by rw [hwsd]; ring
    rw [e]; have := abs_add_le (val pz - z * r) ws
    linarith only [this, ep, h2, hwsb]
  have fw : Fin64 (pz - d64 wOne64) := sub_fin fp f1 (big4096 (by rw [v1]; linarith only [hp1]))
  set w := pz - d64 wOne64
  have ew : |val w - ws| ≤ 3 / 2 ^ 53 := by
    have e1 := rn64 (val pz - val (d64 wOne64))
    rw [← sub_val fw, v1] at e1
    have e : val w - ws = (val w - (val pz - 1)) + (val pz - z * r) := by rw [hwsd]; ring
    rw [e]; have := abs_add_le (val w - (val pz - 1)) (val pz - z * r)
    linarith only [this, e1, ep, h2, hp1]
  have hone' : r = 1 → val w = ws := by
    intro hr1
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    have hz1' : |z - 1| ≤ 1 / 380 := (hone hr1).2 z hzlo hzhi
    have vp : val pz = z := by
      rw [mul_exact fp (by rw [vR, hR1, mul_one]; exact onGrid_val fZ), vZ, vR, hR1, mul_one]
    have gz : OnGrid z := by rw [← vZ]; exact onGrid_val fZ
    have g1 : OnGrid (val pz - val (d64 wOne64)) := by
      rw [vp, v1]; exact near1_sub_grid gz (hz1'.trans (by norm_num))
    rw [sub_exact fw g1, vp, v1, hwsd, hR1, mul_one]
  have hwb : |val w| ≤ 1 / 255 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    linarith only [this, ew, hwsb]
  -- `w2`, `q`
  obtain ⟨fw2, ew2, -⟩ := mul_step fw fw (B := 1) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fq, eq, hQ⟩ := Q.spec w (w * w) fw fw2 hwb ew2
  have hqb : |val (Q.qf w (w * w))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Q.qf w (w * w)))
      (hornR (Q.Qc.map (fun q : ℚ => (q : ℝ))) (val w))
    linarith only [this, eq, hQ]
  have hw2b : |val (w * w)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (w * w)) (val w * val w)
    have h1 : |val w * val w| ≤ 1 / 255 ^ 2 := by
      rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this]
    linarith only [this, ew2, h1]
  -- `a`
  have hsv : |val s| ≤ 1100 := by
    have := abs_sub_abs_le_abs_sub (val s) ((k : ℝ) * c + t)
    have h2 : (2 : ℝ) / 2 ^ 53 * |(k : ℝ) * c| + 1 / 2 ^ 53 * |(k : ℝ) * c + t| + 3 / 2 ^ 1075 ≤ 1 := by
      have h3 := mul_le_mul_of_nonneg_left hkc (by norm_num : (0 : ℝ) ≤ 2 / 2 ^ 53)
      have h4 := mul_le_mul_of_nonneg_left hsb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [h3, h4]
    linarith only [this, es, hsb, h2]
  have hc0r : |(c0 : ℝ)| ≤ 3 / 2 := hc0b
  have hwc : |val w * c0| ≤ 1 := by
    rw [abs_mul]; have := mul_le_mul hwb hc0r (abs_nonneg _) (by norm_num); linarith only [this]
  have hab : |val w * c0 + val s| ≤ 1200 := by
    have := abs_add_le (val w * c0) (val s); linarith only [this, hwc, hsv]
  obtain ⟨fA, eA⟩ := lrnA_step fC0 vC0 hadd fw fs hwc hab
  set a := lrnA P w s
  have hav : |val a| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s)
    have h2 : (2 : ℝ) / 2 ^ 53 * |val w * c0| + 1 / 2 ^ 53 * |val w * c0 + val s| +
        3 * (1 / 2 ^ 1075) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hab (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [this, hwc]
    linarith only [this, eA, hab, h2]
  -- `m`, `y`
  obtain ⟨fm, em, -⟩ := mul_step fw2 fq (B := 2) (by
    rw [abs_mul]; have := mul_le_mul hw2b hqb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  have hmb : |val (w * w * Q.qf w (w * w))| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * Q.qf w (w * w))) (val (w * w) * val (Q.qf w (w * w)))
    have h1 : |val (w * w) * val (Q.qf w (w * w))| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hw2b hqb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, em, h1, h2]
  have fy := add_fin fm fA (big4096 (by
    have := abs_add_le (val (w * w * Q.qf w (w * w))) (val a); linarith only [this, hmb, hav]))
  have ey := rn64 (val (w * w * Q.qf w (w * w)) + val a)
  rw [← add_val fy] at ey
  refine ⟨fy, ?_⟩
  set y := w * w * Q.qf w (w * w) + a
  -- `log_b x`
  have hdec := lq_decomp (L := L) hz0 hr0' (k := k) hzx
  set Y := Real.log (val x) / L with hYd
  rw [← hwsd] at hdec
  have hP := hI.poly (val w) hwb
  rw [← hLd] at hP
  simp only [List.map_cons, hornR] at hP
  have hlz := abs_log_le hz7 hz141
  have hlx : Real.log (val x) = k * Real.log 2 + Real.log z := by
    rw [← hzx, Real.log_mul hz0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hYG : |Y| = |Real.log (val x)| / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
  -- the bound on real numbers, in each case
  have hR : |val y - Y| ≤ 4096 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * (1 / 2 ^ 1075) ∧
      (Y ≠ 0 → 1 / 2 ^ 60 ≤ |Y|) := by
    by_cases hk0 : k = 0
    · have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hxz : val x = z := by rw [← hzx, hk0]; simp
      have hYz : Y = Real.log z / L := by rw [hYd, hxz]
      by_cases hr1 : r = 1
      · -- near `1`
        have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
        have ht0 : (t : ℝ) = 0 := by rw [(hone hr1).1]; norm_num
        have vw := hone' hr1
        have hwz : val w = z - 1 := by rw [vw, hwsd, hR1, mul_one]
        have hYw : Y = Real.log (1 + val w) / L := by rw [hYz, hwz]; ring_nf
        have hw380 : |val w| ≤ 1 / 380 := by rw [hwz]; exact (hone hr1).2 z hzlo hzhi
        have hsz : val s = 0 := by rw [hs0 hk0, ht0]
        refine ⟨lrn_one_real hη0 hL1' hL2' hYw hw380 hsz hc0r ew2 eq hQ eA em ey hφ0 hP, ?_⟩
        intro hY0
        have hw0 : val w ≠ 0 := fun h => hY0 (by rw [hYw, h]; simp)
        have hz1 : z ≠ 1 := fun h => hw0 (by rw [hwz, h, sub_self])
        have h53 : 1 / 2 ^ 53 ≤ |z - 1| :=
          near1_grid (by rw [← vZ]; exact onGrid_val fZ) (by linarith only [hz7]) hz1
        have := abs_log_one_add_ge380 hw380
        rw [← hwz] at h53
        rw [hYw, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        nlinarith only [this, h53, hL2', hL0]
      · -- off `1`
        obtain ⟨hws256, hfar⟩ := hother hr1 z hzlo hzhi
        have hlz386 : 1 / 386 ≤ |Real.log z| := by
          obtain ⟨l1, l2⟩ := Mathri.Real.log_bounds hz0
          rcases hfar with h | h
          · rw [abs_of_neg (by linarith only [l2, h])]; linarith only [l2, h]
          · have : 1 / z ≤ 385 / 386 := by rw [div_le_iff₀ hz0]; linarith only [h]
            rw [abs_of_pos (by linarith only [l1, this])]
            linarith only [l1, this]
        have hLY : L * |Y| = |Real.log z| := by
          rw [hYz, abs_div, abs_of_pos hL0]; field_simp
        have hY' : Y = -Real.log r / L + Real.log (1 + ws) / L := by rw [hdec, hk0']; ring
        refine ⟨lrn_far_real (T := (t : ℝ)) (lam := -Real.log r / L) hη0 hL1' hL2' hY'
          (by rw [hLY]; exact hlz386) ew hwb hws256 hlam (hs0 hk0) hc0r ew2 eq hQ eA em ey hφ0
          hφ1 hP, ?_⟩
        intro _
        have : |Real.log z| ≤ |Y| := by rw [← hLY]; exact mul_le_of_le_one_left (abs_nonneg _) hL2'
        linarith only [this, hlz386]
    · -- `k ≠ 0`
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have h := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.log 2) (-Real.log z)
      rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2),
        ← hlx] at h
      have hm := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (k : ℝ))
      have hG : 26 / 100 * |(k : ℝ)| ≤ |Y| := by
        rw [hYG, le_div_iff₀ hL0]
        have : 26 / 100 * |(k : ℝ)| * L ≤ 26 / 100 * |(k : ℝ)| :=
          mul_le_of_le_one_right (by positivity) hL2'
        linarith only [h, hm, hk1, hlz, this]
      have hY' : Y = (k : ℝ) * (Real.log 2 / L) + -Real.log r / L + Real.log (1 + ws) / L :=
        hdec
      have hCa : |(c : ℝ)| ≤ 1 := by rw [abs_of_nonneg hC0]; exact hC1
      refine ⟨lrn_k_real (C := (c : ℝ)) hη0 hη hL1' hY' hk1 hG ew hwb
        (hwsb.trans (by norm_num)) hlam htb hCb hCa hc0r es ew2 eq hQ eA em ey hφ0 hP, ?_⟩
      intro _; linarith only [hG, hk1]
  obtain ⟨hR1, hYm⟩ := hR
  -- `2^p` ulp
  have hLu : (L : ℝ) ≤ baseLUp b2 := baseL_le_up b2
  have hacc' : 4097 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2 ≤ 2 ^ p / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hacc; push_cast at this; exact this
  have hpz : (2 : ℝ) ^ (p : ℤ) = 2 ^ p := zpow_natCast 2 p
  rw [hpz]
  have hLup0 : (0 : ℝ) ≤ baseLUp b2 := by unfold baseLUp; split <;> norm_num
  have h2p : (4097 : ℝ) ≤ 2 ^ p := by
    have : 0 ≤ 151 / 100 * (φ : ℝ) * baseLUp b2 := by positivity
    have h3 : (4097 : ℝ) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53 := by linarith only [hacc', this]
    have := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
    field_simp at this; linarith only [this]
  by_cases hYz : Y = 0
  · rw [hYz, abs_zero, mul_zero, mul_zero, mul_zero] at hR1
    rw [hYz, sub_zero]
    obtain ⟨cc, hc, hu, -⟩ := ulp_spec (0 : ℝ)
    rw [hu]
    have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ cc := zpow_le_zpow_right₀ (by norm_num) hc
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = 2 / 2 ^ 1075 by norm_num] at h1
    have h5 : 4097 * (2 / 2 ^ 1075) ≤ (2 : ℝ) ^ p * 2 ^ cc :=
      mul_le_mul h2p h1 (by norm_num) (by positivity)
    simp only [sub_zero, zero_add] at hR1
    linarith only [hR1, h5]
  · have hYm' := hYm hYz
    have hul := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
    have hη10 : 16 * (1 / 2 ^ 1075 : ℝ) ≤ 1 / 2 ^ 53 * |Y| := by
      have : (16 : ℝ) * (1 / 2 ^ 1075) ≤ 1 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num
      linarith only [this, hYm']
    have hG0 := abs_nonneg Y
    have hφL : (φ : ℝ) * (L * |Y|) ≤ φ * baseLUp b2 * |Y| := by
      have := mul_le_mul_of_nonneg_right hLu hG0
      have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
    have htot : |val y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := by
      have := mul_le_mul_of_nonneg_right hacc' hG0
      have e : (4097 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2) * |Y| =
          4097 / 2 ^ 53 * |Y| + 151 / 100 * (φ * baseLUp b2 * |Y|) := by ring
      linarith only [hR1, hη10, hφL, this, e, hG0]
    have hp0 : (0 : ℝ) ≤ 2 ^ p := by positivity
    have := mul_le_mul_of_nonneg_left hul hp0
    have e : (2 : ℝ) ^ p / 2 ^ 53 * |Y| = 2 ^ p * (1 / 2 ^ 53 * |Y|) := by ring
    linarith only [htot, this, e]

end Mathri.Log2
