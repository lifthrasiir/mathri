/-
The fast path of the FMA-free binary64 `log2_p26` and `log_p26` (`Mathri.Log2.F64.P26.NoFma.Fn`):
within `2^p` ulp on every positive normal `x` (`lr64nFast_spec`), for an instance of the FMA
program (`Mathri.Log2.LR64Inst`) whose polynomial error `φ` also meets `2^12·u + 1.51·φ·L ≤ 2^p·u`.

The binary steps; the bound on real numbers is `Mathri.Log2.lrn_bound`
(`Mathri.Log2.F64.P26.NoFma.Bound`).
-/
module

public import Mathri.Log2.F64.P26.NoFma.Fn
public import Mathri.Log2.F64.P26.NoFma.Kernel
public import Mathri.Log2.F64.NoFma.PnInst
import Mathri.Log2.F64.P26.NoFma.Bound
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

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
  have hP := hI.poly (val w) hwb
  rw [← hLd] at hP
  simp only [List.map_cons, hornR] at hP
  have hacc' : 4097 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2 ≤ 2 ^ p / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hacc; push_cast at this; exact this
  have hq1 : (r : ℝ) = 1 → r = 1 := fun h => by exact_mod_cast h
  exact lrn_bound hL1' hL2' (baseL_le_up b2) hzx hz7 hz141 (by rw [← vZ]; exact onGrid_val fZ) hr0'
    hwsd hwsb
    (fun h => ⟨by rw [(hone (hq1 h)).1]; norm_num, (hone (hq1 h)).2 z hzlo hzhi⟩)
    (fun h => hother (fun hr => h (by rw [hr]; norm_num)) z hzlo hzhi)
    htb hlam hCb hC0 hC1 hc0r ew hwb (fun h => hone' (hq1 h)) hs0 es ew2 eq hQ eA em ey hφ0 hφ1
    hP hacc'

end Mathri.Log2
