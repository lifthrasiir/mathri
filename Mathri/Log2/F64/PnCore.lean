/-
The fast path of the binary64 `log2_pN` and `log_pN` (`Mathri.Log2.F64.PnFn`): within `2^N` ulp on
every positive normal `x` (`lr64Fast_spec`), for an instance whose polynomial error `φ` meets
`6.4u + 1.51·φ·L ≤ 2^N·u` (`LR64Inst`).

With `x = 2^k·z`, `1 + w* = z·R`, `w = RN(w*)` and `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, three
cases (`Mathri.Log2.lr_one_real`, `lr_far_real`, `lr_k_real`), each within
`6.3u·|log_b x| + 1.51·φ·L·|log_b x| + 10η`:

* `R = 1`, `k = 0` (near `1`): `w = w*`, `s = T = 0`;
* `R ≠ 1`, `k = 0`: `s = T`, `|log z| ≥ 1/386` while `|w*| ≤ 1/256`;
* `k ≠ 0`: `|log x| ≥ 0.26·|k|`.
-/
module

public import Mathri.Log2.F64.PnFn
public import Mathri.Log2.F64.PnTable
public import Mathri.Log2.F64.PnErr
public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Log2.P1.Poly
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An upper bound of `log b`. -/
def baseLUp (b2 : Bool) : ℚ := if b2 then 6932 / 10000 else 1

theorem baseL_le_up (b2 : Bool) : baseL b2 ≤ baseLUp b2 := by
  cases b2
  · simp [baseL, baseLUp]
  · simp only [baseL, baseLUp, ↓reduceIte]; push_cast; exact Mathri.Real.log2_lt.le

/-- The obligations of an instance in base `b2`, for the bound `2^p` ulp: the words decode, the
constants (`lrBaseOK`), the tables (`lrTabOK`), the polynomial `C0 + w·Q(w)` within `φ·|w|` of
`log(1 + w)/(L·w)·w` on `|w| ≤ 1/255`, and `6.4u + 1.51·φ·L ≤ 2^p·u`. -/
structure LR64Inst (b2 : Bool) (P : LR64Words) (Q : LRQ) (c c0 φ : ℚ) (p : ℕ) : Prop where
  dec : (decodes P.wC c && decodes P.c0 c0) = true
  base : lrBaseOK b2 P.addA c c0 = true
  tab : lrTabOK b2 P.R P.T = true
  φb : 0 ≤ φ ∧ φ ≤ 1 / 2 ^ 20
  poly : ∀ w : ℝ, |w| ≤ 1 / 255 →
    |w * hornR ((c0 :: Q.Qc).map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / baseL b2| ≤ φ * |w|
  acc : 64 / 10 / 2 ^ 53 + 151 / 100 * φ * baseLUp b2 ≤ 2 ^ p / 2 ^ 53

/-- The polynomial obligation of `LR64Inst` from one on `[-1/255, 1/255]` against the series to
degree `N`, within `ε`: `φ ≥ ε + 255^-N/((254/255)·0.69)` covers the series' tail. -/
theorem lrPoly {b2 : Bool} {cs : List ℚ} {N : ℕ} {ε φ : ℝ}
    (hob : ∀ w ∈ Set.Icc (-(1 / 255) : ℝ) (1 / 255),
      |hornR (subCoefs (cs.map (fun q : ℚ => (q : ℝ))) (logCoefs (baseL b2) 0 N)) w| ≤ ε)
    (hφ : ε + (1 / 255) ^ N / (254 / 255 * (69 / 100)) ≤ φ) :
    ∀ w : ℝ, |w| ≤ 1 / 255 →
      |w * hornR (cs.map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / baseL b2| ≤ φ * |w| := by
  intro w hw
  obtain ⟨hL1, -⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1]
  have h := p1Approx hL0 hob (abs_le.1 hw |>.imp (by linarith only [·]) id |> fun h =>
    (⟨h.1, h.2⟩ : w ∈ Set.Icc _ _)) hw (by norm_num)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg w))
  have : (1 / 255 : ℝ) ^ N / ((1 - 1 / 255) * baseL b2) ≤ (1 / 255) ^ N / (254 / 255 * (69 / 100)) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by norm_num; linarith only [hL1])
  linarith only [this, hφ]

/-- The fast path, through `a`. -/
private theorem lr64Fast_eq (P : LR64Words) (Q : LRQ) (x : Binary64) :
    lr64Fast P Q x =
      let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let kk := (ix + wAdd) >>> 52
      let iw := (ix + wAdd) >>> 45
      let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 52)) + 0x4000000000000000#64)).toNat :
        Binary64)
      let w := ExecFloat.Binary.fma z (l64Tab P.R iw) (d64 wMOne64)
      ExecFloat.Binary.fma (w * w) (Q.qf w (w * w))
        (lrA P w (ExecFloat.Binary.fma (cvt64F kk - d64 w1024) (d64 P.wC) (l64Tab P.T iw))) := rfl

/-- `a = fma(w, C0, s)` (or `s + w` with `C0 = 1`): finite, one rounding. -/
private theorem lrA_step {P : LR64Words} {c0 : ℚ} (hc0 : Fin64 (d64 P.c0)) (vc0 : val (d64 P.c0) = c0)
    (hadd : P.addA = true → c0 = 1) {w s : Binary64} (fw : Fin64 w) (fs : Fin64 s)
    (hb : |val w * c0 + val s| ≤ 2000) :
    Fin64 (lrA P w s) ∧
      |val (lrA P w s) - (val w * c0 + val s)| ≤
        1 / 2 ^ 53 * |val w * c0 + val s| + 1 / 2 ^ 1075 := by
  unfold lrA
  cases hA : P.addA
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨f, e, -⟩ := fma_step fw hc0 fs (B := 2000) (by rw [vc0]; exact hb) le_rfl
    rw [vc0] at e; exact ⟨f, e⟩
  · simp only [↓reduceIte]
    have h1 : (c0 : ℝ) = 1 := by rw [hadd hA]; norm_num
    rw [h1, mul_one] at hb ⊢
    have f := add_fin fs fw (big4096 (by rw [add_comm]; linarith only [hb]))
    refine ⟨f, ?_⟩
    have := rn64 (val s + val w)
    rw [← add_val f, add_comm (val s)] at this; exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lr64Fast_spec {b2 : Bool} {P : LR64Words} {Q : LRQ} {c c0 φ : ℚ} {p : ℕ}
    (hI : LR64Inst b2 P Q c c0 φ p) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lr64Fast P Q x) ∧
      |val (lr64Fast P Q x) - Real.log (val x) / baseL b2| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  obtain ⟨hCb, hC2, hC0, hC1, hadd, hc0b⟩ := lrBase_spec hI.base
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
  obtain ⟨zl7, zh141, hr0, -, htb, hlam, hone, hother⟩ := lrEntry_spec hE
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  rw [lr64Fast_eq]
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
  -- `s = RN(k·C + T)`
  have hsb : |(k : ℝ) * c + t| ≤ 1025 := by
    have := abs_add_le ((k : ℝ) * c) t
    rw [abs_mul, abs_of_nonneg hC0] at this
    have h2 := mul_le_mul hkb hC1 hC0 (by norm_num)
    linarith only [this, h2, htb]
  obtain ⟨fs, es, -⟩ := fma_step hkf fC fT (B := 1025) (by rw [hkv, vC, vT]; exact hsb) (by norm_num)
  rw [hkv, vC, vT] at es
  set s := ExecFloat.Binary.fma kf (d64 P.wC) (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat)
  have hs0 : k = 0 → val s = t := by
    intro hk0
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hg : OnGrid (val kf * val (d64 P.wC) +
        val (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat : Binary64)) := by
      rw [hkv, vC, vT, hk0', zero_mul, zero_add, ← vT]; exact onGrid_val fT
    rw [fma_exact fs hg, hkv, vC, vT, hk0', zero_mul, zero_add]
  -- `w`
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  set ws := z * r - 1 with hwsd
  have hr0' : (0 : ℝ) < r := hr0
  have hwsb : |ws| ≤ 1 / 256 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2 z hzlo hzhi
      rw [hwsd, show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact this.trans (by norm_num)
    · exact (hother hr1 z hzlo hzhi).1
  obtain ⟨fw, ew, -⟩ := fma_step fZ fR fm1 (B := 1 / 256) (by rw [vZ, vR, vm1]; exact hwsb)
    (by norm_num)
  rw [vZ, vR, vm1, show z * r + -1 = ws by rw [hwsd]; ring] at ew
  set w := ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits zw) (ExecFloat.Binary.ofNatBits
    (P.R.getD j 0).toNat) (d64 wMOne64)
  have hone' : r = 1 → val w = ws := by
    intro hr1
    have hR1 : (r : ℝ) = 1 := by rw [hr1]; norm_num
    have hz1' : |z - 1| ≤ 1 / 380 := (hone hr1).2 z hzlo hzhi
    rw [fma_val fw, vZ, vR, vm1, hR1, mul_one, show z + -1 = ws by rw [hwsd, hR1]; ring]
    refine roundAt_of_onGrid ?_
    rw [hwsd, hR1, mul_one]
    exact near1_sub_grid (by rw [← vZ]; exact onGrid_val fZ) (hz1'.trans (by norm_num))
  have hwb : |val w| ≤ 1 / 255 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    have h2 : 1 / 2 ^ 53 * |ws| ≤ 1 / 2 ^ 53 * (1 / 256) := mul_le_mul_of_nonneg_left hwsb (by norm_num)
    linarith only [this, ew, hwsb, h2]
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
    linarith only [this, es, hsb]
  have hc0r : |(c0 : ℝ)| ≤ 3 / 2 := hc0b
  have hab : |val w * c0 + val s| ≤ 1200 := by
    have := fma_bound hwb hc0r hsv; linarith only [this]
  obtain ⟨fA, eA⟩ := lrA_step fC0 vC0 hadd fw fs (hab.trans (by norm_num))
  set a := lrA P w s
  have hav : |val a| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s); linarith only [this, eA, hab]
  -- `y`
  obtain ⟨fy, ey, -⟩ := fma_step fw2 fq fA (B := 1400) (by
    have := fma_bound hw2b hqb hav; linarith only [this]) (by norm_num)
  refine ⟨fy, ?_⟩
  set y := ExecFloat.Binary.fma (w * w) (Q.qf w (w * w)) a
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
  have hl2' := Real.log_two_lt_d9
  have hYG : |Y| = |Real.log (val x)| / L := by rw [hYd, abs_div, abs_of_pos hL0]
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
  -- the bound on real numbers, in each case
  have hR : |val y - Y| ≤ 63 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * (L * |Y|)) + 10 * (1 / 2 ^ 1075) ∧
      (Y = 0 → val w = 0) ∧ (Y ≠ 0 → 1 / 2 ^ 60 ≤ |Y|) := by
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
        refine ⟨lr_one_real hη0 hL1' hL2' hYw hw380 hsz ew2 eq hQ eA ey hφ0 hφ1 hP, ?_, ?_⟩
        · intro hY0
          by_contra hw0
          have hz1 : z ≠ 1 := fun h => hw0 (by rw [hwz, h, sub_self])
          have := abs_log_one_add_ge380 hw380
          have hl0 : Real.log (1 + val w) = 0 := by
            rw [hYw] at hY0; exact (div_eq_zero_iff.1 hY0).resolve_right hL0.ne'
          rw [hl0, abs_zero] at this
          have := abs_pos.2 hw0
          linarith
        · intro hY0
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
        have hwW : |val w| ≤ 1 / 255 := hwb
        refine ⟨lr_far_real (T := (t : ℝ)) (lam := -Real.log r / L) hη0 hL1' hL2' hY'
          (by rw [hLY]; exact hlz386) ew hwW hws256 hlam (hs0 hk0) ew2 eq hQ eA ey hφ0 hφ1 hP,
          ?_, ?_⟩
        · intro hY0; rw [hY0, abs_zero, mul_zero] at hLY; linarith only [hLY, hlz386]
        · intro _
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
      refine ⟨lr_k_real (C := (c : ℝ)) hη0 hL1' hY' hk1 hG ew hwb
        (hwsb.trans (by norm_num)) hlam htb hCb es ew2 eq hQ eA ey hφ0 hφ1 hP, ?_, ?_⟩
      · intro hY0; rw [hY0, abs_zero] at hG; linarith only [hG, hk1]
      · intro _; linarith only [hG, hk1]
  obtain ⟨hR1, hY0, hYm⟩ := hR
  -- `2^p` ulp
  have hacc := hI.acc
  have hLu : (L : ℝ) ≤ baseLUp b2 := baseL_le_up b2
  have hacc' : 64 / 10 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2 ≤ 2 ^ p / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hacc; push_cast at this; exact this
  have hpz : (2 : ℝ) ^ (p : ℤ) = 2 ^ p := zpow_natCast 2 p
  rw [hpz]
  by_cases hYz : Y = 0
  · rw [hYz, abs_zero, mul_zero, mul_zero, mul_zero] at hR1
    rw [hYz, sub_zero]
    obtain ⟨cc, hc, hu, -⟩ := ulp_spec (0 : ℝ)
    rw [hu]
    have h1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ cc := zpow_le_zpow_right₀ (by norm_num) hc
    rw [show (2 : ℝ) ^ (-1074 : ℤ) = 2 / 2 ^ 1075 by norm_num] at h1
    have h2 : (64 / 10 : ℝ) ≤ 2 ^ p := by
      have : 0 ≤ 151 / 100 * (φ : ℝ) * baseLUp b2 := by
        have : (0 : ℝ) ≤ baseLUp b2 := by unfold baseLUp; split <;> norm_num
        positivity
      have h3 : (64 / 10 : ℝ) / 2 ^ 53 ≤ 2 ^ p / 2 ^ 53 := by linarith only [hacc', this]
      have := mul_le_mul_of_nonneg_right h3 (by norm_num : (0 : ℝ) ≤ 2 ^ 53)
      field_simp at this; linarith only [this]
    have h5 : 64 / 10 * (2 / 2 ^ 1075) ≤ (2 : ℝ) ^ p * 2 ^ cc :=
      mul_le_mul h2 h1 (by norm_num) (by positivity)
    simp only [sub_zero, zero_add] at hR1
    linarith only [hR1, h5]
  · have hYm' := hYm hYz
    have hul := ulp_ge Y
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
    have hη10 : 10 * (1 / 2 ^ 1075 : ℝ) ≤ 1 / 10 / 2 ^ 53 * |Y| := by
      have : (10 : ℝ) * (1 / 2 ^ 1075) ≤ 1 / 10 / 2 ^ 53 * (1 / 2 ^ 60) := by norm_num
      linarith only [this, hYm']
    have hG0 := abs_nonneg Y
    have hφL : (φ : ℝ) * (L * |Y|) ≤ φ * baseLUp b2 * |Y| := by
      have := mul_le_mul_of_nonneg_right hLu hG0
      have := mul_le_mul_of_nonneg_left this hφ0; linarith only [this]
    have htot : |val y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| := by
      have := mul_le_mul_of_nonneg_right hacc' hG0
      have e : (64 / 10 / 2 ^ 53 + 151 / 100 * (φ : ℝ) * baseLUp b2) * |Y| =
          64 / 10 / 2 ^ 53 * |Y| + 151 / 100 * (φ * baseLUp b2 * |Y|) := by ring
      linarith only [hR1, hη10, hφL, this, e, hG0]
    have hp0 : (0 : ℝ) ≤ 2 ^ p := by positivity
    have := mul_le_mul_of_nonneg_left hul hp0
    have e : (2 : ℝ) ^ p / 2 ^ 53 * |Y| = 2 ^ p * (1 / 2 ^ 53 * |Y|) := by ring
    linarith only [htot, this, e]

end Mathri.Log2
