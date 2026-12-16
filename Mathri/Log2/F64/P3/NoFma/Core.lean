/-
The fast path of the FMA-free binary64 `log2_p3` and `log_p3` (`Mathri.Log2.F64.P3.NoFma.Fn`):
within `2^p` ulp on every positive normal `x` (`lr3nFast_spec`), for an instance of the FMA program
(`Mathri.Log2.LR64Inst`) in which `P.addA` marks base `e`, `|C0| ≥ 1/2`, and the polynomial error `φ`
also meets `7.1u + 1.51·φ·L ≤ 2^p·u`.

The three cases of `Mathri.Log2.F64.PnCore` (`Mathri.Log2.lr3_one_real`, `lr3_far_real`,
`lr3_k_real`), each within `7u·|log_b x| + 1.51·φ·L·|log_b x| + 16η` with `η = 2^-190`; at `x = 1`
every step is zero.
-/
module

public import Mathri.Log2.F64.P3.NoFma.Fn
public import Mathri.Log2.F64.NoFma.PnInst
import Mathri.Log2.F64.P3.NoFma.Err
import Mathri.Log2.F64.P3.NoFma.Tail
import Mathri.Log2.F64.P1.NoFma.Red
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path, through the tail. -/
private theorem lr3nFast_eq (P : LR64Words) (Q : LRQ) (x : Binary64) :
    lr3nFast P Q x =
      let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd) >>> 52
      let iw := (ix + wAdd) >>> 45
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat :
        Binary64)
      let r := l64Tab P.R iw
      let w := (hi z 27 * hi r 26 - d64 wOne64) + (hi z 27 * (r - hi r 26) + (z - hi z 27) * r)
      lr3nTail P w (cvt64F kk - d64 w1024) (l64Tab P.T iw) (w * w * Q.qf w (w * w)) := rfl

/-- A rounding within `u·|v| + 2^-1075` is within `u·|v| + 2^-190`. -/
private theorem weak190 {x X : ℝ} (h : |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 1075) :
    |x - X| ≤ 1 / 2 ^ 53 * |X| + 1 / 2 ^ 190 :=
  h.trans (by have : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 190 := by norm_num
              linarith only [this])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lr3nFast_spec {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p) (hAB : P.addA = !b2) (hc0l : 1 / 2 ≤ |c0|)
    (hacc : 71 / 10 / 2 ^ 53 + 151 / 100 * φ * baseLUp b2 ≤ 2 ^ p / 2 ^ 53) {x : Binary64}
    (hx : Fin64 x) (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lr3nFast P Q x) ∧
      |val (lr3nFast P Q x) - Real.log (val x) / baseL b2| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  obtain ⟨hCb, -, hC0, hC1, -, hc0b⟩ := lrBase_spec hI.base
  have hc0l' : 1 / 2 ≤ |(c0 : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).2 hc0l; push_cast at this; exact this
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
  rw [lr3nFast_eq]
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
  have hkbZ : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
  have hkb : |(k : ℝ)| ≤ 1024 := by rw [← Int.cast_abs]; exact_mod_cast hkbZ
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
  -- `w`, split
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 1 / 256 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact this.trans (by norm_num)
    · exact (hother hr1 z hzlo hzhi).1
  have hr6 : (6 : ℝ) / 10 ≤ r := by
    have h1 := (abs_le.1 hwsb).1
    have h2 := mul_nonneg (sub_nonneg.2 hz141) hr0'.le
    nlinarith only [h1, h2, hwsd]
  obtain ⟨fw, ew, hw0, hone'⟩ := lq64n_w fZ fR (by rw [vZ]; exact hz7)
    (by rw [vZ]; linarith only [hz141]) (by rw [vR]; exact hr6) (by rw [vR]; exact hr32)
    (by rw [vZ, vR]; linarith only [hwsb, hwsd])
  rw [vZ, vR] at ew hone'
  set w := (hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27 *
      hi (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) 26 - d64 wOne64) +
    (hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27 *
        ((ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) -
          hi (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64) 26) +
      ((ExecFloat.Binary.ofNatBits zw : Binary64) - hi (ExecFloat.Binary.ofNatBits zw : Binary64) 27) *
        (ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat : Binary64)) with hwd
  rw [← hwsd] at ew
  have hwb : |val w| ≤ 1 / 255 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    have h1 := mul_le_mul_of_nonneg_left hwsb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ew, hwsb, h1]
  -- `w2`, `q`, `m`
  obtain ⟨fw2, ew2, -⟩ := mul_step fw fw (B := 1) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fq, eq, hQ⟩ := Q.spec w (w * w) fw fw2 hwb ew2
  have hqb : |val (Q.qf w (w * w))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Q.qf w (w * w)))
      (hornR (Q.Qc.map (fun q : ℚ => (q : ℝ))) (val w))
    linarith only [this, eq, hQ]
  have hw2b : |val (w * w)| ≤ 1 / 60000 := by
    have := abs_sub_abs_le_abs_sub (val (w * w)) (val w * val w)
    have h1 : |val w * val w| ≤ 1 / 255 ^ 2 := by
      rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, ew2, h1, h2]
  have hw2q : |val (w * w) * val (Q.qf w (w * w))| ≤ 1 / 30000 := by
    rw [abs_mul]; have := mul_le_mul hw2b hqb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fm, em, -⟩ := mul_step fw2 fq hw2q (by norm_num)
  have hmb : |val (w * w * Q.qf w (w * w))| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val (w * w * Q.qf w (w * w)))
      (val (w * w) * val (Q.qf w (w * w)))
    have h2 := mul_le_mul_of_nonneg_left hw2q (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, em, hw2q, h2]
  set m := w * w * Q.qf w (w * w) with hmd
  -- the tail
  obtain ⟨fy, ⟨a, Es, ey, hEs0, hEs, ha⟩, hy0⟩ := lr3nTail_spec hAB fC vC fC0 vC0 hI.base hc0l' fw
    hkf fT fm hkv hkbZ hwb hw0 (by rw [vT]; exact htb) hmb
  rw [vT] at hEs ha hy0
  refine ⟨fy, ?_⟩
  set y := lr3nTail P w kf (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat) m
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
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 190 := by norm_num
  have hη : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 100 := by norm_num
  have ew2' := weak190 ew2
  have em' := weak190 em
  have ey' := weak190 ey
  have hM := lrn_m hη0 ew2' eq hQ em'
  have hc0r : |(c0 : ℝ)| ≤ 3 / 2 := hc0b
  -- the bound on real numbers, in each case
  have hR : |val y - Y| ≤ 7 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 16 * (1 / 2 ^ 190) ∧
      (Y ≠ 0 → 1 / 2 ^ 60 ≤ |Y|) ∧ (Y = 0 → val y = 0) := by
    by_cases hk0 : k = 0
    · have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
      have hxz : val x = z := by rw [← hzx, hk0]; simp
      have hYz : Y = Real.log z / L := by rw [hYd, hxz]
      rw [hEs0 hk0', hk0', zero_mul, zero_add, abs_zero, zero_div, mul_zero, add_zero, zero_add] at ha
      by_cases hr1 : r = 1
      · -- near `1`
        have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
        have ht0 : (t : ℝ) = 0 := by rw [(hone hr1).1]; norm_num
        have hwz : val w = z - 1 := hone' (by rw [hR1])
        have hYw : Y = Real.log (1 + val w) / L := by rw [hYz, hwz]; ring_nf
        have hw380 : |val w| ≤ 1 / 380 := by rw [hwz]; exact (hone hr1).2 z hzlo hzhi
        rw [ht0, add_zero] at ha
        refine ⟨lr3_one_real (M := |val m|) hη0 hL1' hL2' hYw hw380 hc0r ew2' eq hQ ha hM em'
          ey' hφ0 hP, ?_, ?_⟩
        · intro hY0
          have hw0 : val w ≠ 0 := fun h => hY0 (by rw [hYw, h]; simp)
          have hz1 : z ≠ 1 := fun h => hw0 (by rw [hwz, h, sub_self])
          have h53 : 1 / 2 ^ 53 ≤ |z - 1| :=
            near1_grid (by rw [← vZ]; exact onGrid_val fZ) (by linarith only [hz7]) hz1
          have := abs_log_one_add_ge380 hw380
          rw [← hwz] at h53
          rw [hYw, abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
          nlinarith only [this, h53, hL2', hL0]
        · intro hY0
          have hl0 : Real.log (1 + val w) = 0 := by
            rw [hYw, div_eq_zero_iff] at hY0
            exact hY0.resolve_right hL0.ne'
          have hpos : 0 < 1 + val w := by
            have := (abs_le.1 hw380).1; linarith only [this]
          have hvw : val w = 0 := by
            rcases Real.log_eq_zero.1 hl0 with h | h | h
            · linarith only [h, hpos]
            · linarith only [h]
            · linarith only [h, hpos]
          have r0 : Model.roundAt fmt (0 : ℝ) = 0 := roundAt_of_onGrid onGrid_zero
          have vw2 : val (w * w) = 0 := by rw [mul_val fw2, hvw, mul_zero, r0]
          have vm : val m = 0 := by rw [mul_val fm, vw2, zero_mul, r0]
          exact hy0 hvw hk0 ht0 vm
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
        have hYm : 1 / 386 ≤ |Y| := by
          have : |Real.log z| ≤ |Y| := by rw [← hLY]; exact mul_le_of_le_one_left (abs_nonneg _) hL2'
          linarith only [this, hlz386]
        refine ⟨lr3_far_real (T := (t : ℝ)) (lam := -Real.log r / L) (M := |val m|) hη0 hL1' hL2' hY'
          (by rw [hLY]; exact hlz386) ew hwb hws256 hlam ew2' eq hQ ha hM em' ey' hφ0 hφ1 hP,
          fun _ => by linarith only [hYm], fun hY0 => ?_⟩
        rw [hY0, abs_zero] at hYm; norm_num at hYm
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
      have hG1 : 26 / 100 ≤ |Y| := by linarith only [hG, hk1]
      refine ⟨lr3_k_real (C := (c : ℝ)) (M := |val m|) hη0 hη hL1' hY' hk1 hG ew hwb
        (hwsb.trans (by norm_num)) hlam htb hCb hc0r hEs ew2' eq hQ ha hM em' ey' hφ0 hP,
        fun _ => by linarith only [hG1], fun hY0 => ?_⟩
      rw [hY0, abs_zero] at hG1; norm_num at hG1
  obtain ⟨hR1, hYm, hY0⟩ := hR
  -- `2^p` ulp
  have hLu : (L : ℝ) ≤ baseLUp b2 := baseL_le_up b2
  have hacc' : 71 / 10 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2 ≤ 2 ^ p / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hacc; push_cast at this; exact this
  have hpz : (2 : ℝ) ^ (p : ℤ) = 2 ^ p := zpow_natCast 2 p
  rw [hpz]
  by_cases hYz : Y = 0
  · rw [hYz, hY0 hYz, sub_zero, abs_zero]
    obtain ⟨cc, -, hu, -⟩ := ulp_spec (0 : ℝ)
    rw [hu]; positivity
  · have hYm' := hYm hYz
    have hul := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
    have hη10 : 16 * (1 / 2 ^ 190 : ℝ) ≤ 1 / 10 / 2 ^ 53 * |Y| := by
      have : (16 : ℝ) * (1 / 2 ^ 190) ≤ 1 / 10 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num
      linarith only [this, hYm']
    have hG0 := abs_nonneg Y
    have hφL : (φ : ℝ) * (L * |Y|) ≤ φ * baseLUp b2 * |Y| := by
      have := mul_le_mul_of_nonneg_right hLu hG0
      have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
    have htot : |val y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := by
      have := mul_le_mul_of_nonneg_right hacc' hG0
      have e : (71 / 10 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2) * |Y| =
          71 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * baseLUp b2 * |Y|) := by ring
      linarith only [hR1, hη10, hφL, this, e, hG0]
    have hp0 : (0 : ℝ) ≤ 2 ^ p := by positivity
    have := mul_le_mul_of_nonneg_left hul hp0
    have e : (2 : ℝ) ^ p / 2 ^ 53 * |Y| = 2 ^ p * (1 / 2 ^ 53 * |Y|) := by ring
    linarith only [htot, this, e]

end Mathri.Log2
