/-
The kernel of the lower tiers of the binary64 `log`, `log2` and `log10` (`p2`, `p20`), one pass in plain
binary64, in base `b` with `L = log b`:

    if x is positive and normal
      kk, j, z                                 x = 2^(kk - 1024)·z, 512 intervals (`Mathri.Log.F64.PnRed`)
      w  = fma(z, R[j], -1),  w2 = w·w         |w| ≤ 1/1010
      s  = fma(kk - 1024, C, T[j])             C = RN(log_b 2), T[j] = -log_b R[j] within 2^-61·|T[j]|
      a  = fma(w, C0, s)                       s + w in base e
      fma(w2, q, a)                            q ≈ C1 + C2·w + … (`Mathri.Log2.LRQ`)
    else slow(x)

`R[j]` is chosen among the numbers near the middle of the `1/z` so that `-log_b R[j]` is almost a
binary64: `T[j]` costs no error. For `k = 0` the roundings left are those of `y`, `a` and `w`, and for
`k ≠ 0` those of `y`, `a`, `s` and `C`: under `4u·|log_b x|` in all (`lnFast_spec`). `slow` is a whole
faithful function. The program needs FMA; no axiom.
-/
module

public import Mathri.Log.F64.PnFn
public import Mathri.Log.F64.PnRed
public import Mathri.Log.F64.CR.FastTable
public import Mathri.Log2.F64.PnFn
public import Mathri.Log.Spec
public import Mathri.Log2.Spec
import Mathri.Log.F64.PnReal
import Mathri.Log.F64.IN.Strict
import Mathri.Log.F64.CR.FastSpec
import Mathri.Log2.F64.P1.Kernel
import Mathri.Log2.F64.P1.Spec
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The error -/

/-- The obligations of an instance for the bound `2^p` ulp: the words decode, `C` is close to
`log 2/L`, the tables (`lnTabOK`), and the polynomial `w·(C0 + w·Q(w))` within `φ·|w|` of
`log(1 + w)/L` on `|w| ≤ 1/1000`. -/
structure LNInst (P : LR64Words) (Q : LRQ) (L : ℝ) (Llo Lhi c c0 φ : ℚ) (p : ℕ) : Prop where
  hL : (Llo : ℝ) ≤ L ∧ L ≤ Lhi
  dec : (decodes P.wC c && decodes P.c0 c0) = true
  base : (decide (69 / 100 ≤ Llo) && decide (Lhi ≤ 24 / 10) && decide (0 ≤ c) && decide (c ≤ 1) &&
    lfNear Llo Lhi c (-Mathri.Real.ln2Hi) (-Mathri.Real.ln2Lo) (27 / 100 / 2 ^ 53) &&
    (!P.addA || decide (c0 = 1)) && decide (|c0| ≤ 3 / 2) && decide (0 ≤ φ) &&
    decide (φ ≤ 1 / 2 ^ 20) && decide (31 / 10 / 2 ^ 53 + 102 / 100 * φ * Lhi ≤ 2 ^ p / 2 ^ 53) &&
    decide (39 / 10 / 2 ^ 53 + φ * Lhi / 100 ≤ 2 ^ p / 2 ^ 53)) = true
  tab : lnTabOK Llo Lhi P.R P.T = true
  poly : ∀ w : ℝ, |w| ≤ 1 / 1000 →
    |w * hornR ((c0 :: Q.Qc).map (fun q : ℚ => (q : ℝ))) w - Real.log (1 + w) / L| ≤ φ * |w|

/-- At `x = 1` the fast path gives `+0`. -/
def lnOneOK (P : LR64Words) (Q : LRQ) : Bool :=
  ExecFloat.Binary.toNatBits (lnFast P Q (d64 wOne64)) == 0

/-- **The bound**, on real numbers, from the roundings: `y` against `Y = log X/L`, by the cases of `k`. -/
private theorem ln_bound {L Lhi φ B z r t c c0 ws w w2 q Q s a y X Y : ℝ} {k : ℤ} (hL1 : 69 / 100 ≤ L)
    (hL2 : L ≤ 24 / 10) (hLhi : L ≤ Lhi) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1 / 2 ^ 20)
    (hac1 : 31 / 10 / 2 ^ 53 + 102 / 100 * φ * Lhi ≤ B) (hac2 : 39 / 10 / 2 ^ 53 + φ * Lhi / 100 ≤ B)
    (hcL : |c * L - Real.log 2| ≤ 27 / 100 / 2 ^ 53) (htb : |t| ≤ 1)
    (hln : |t * L + Real.log r| ≤ |t| / 2 ^ 61) (hz7 : 7 / 10 ≤ z) (hz141 : z ≤ 141 / 100)
    (hzx : z * 2 ^ k = X) (hwsd : ws = z * r - 1) (hwsb : |ws| ≤ 1 / 1010)
    (hcase : (r = 1 ∧ t = 0) ∨ (|ws| ≤ 101 / 100 * |Real.log z| ∧ 1 / 2100 ≤ |Real.log z|))
    (hs0 : (k : ℝ) = 0 → s = t) (es : |s - (k * c + t)| ≤ 1 / 2 ^ 53 * |(k : ℝ) * c + t| + 1 / 2 ^ 1075)
    (ew : |w - ws| ≤ 1 / 2 ^ 53 * |ws| + 1 / 2 ^ 1075) (hwb : |w| ≤ 1 / 1000)
    (ew2 : |w2 - w * w| ≤ 1 / 2 ^ 53 * |w * w| + 1 / 2 ^ 1075) (eq : |q - Q| ≤ 4 / 2 ^ 53) (hQ : |Q| ≤ 1)
    (eA : |a - (w * c0 + s)| ≤ 1 / 2 ^ 53 * |w * c0 + s| + 1 / 2 ^ 1075)
    (ey : |y - (w2 * q + a)| ≤ 1 / 2 ^ 53 * |w2 * q + a| + 1 / 2 ^ 1075)
    (hP : |w * (c0 + w * Q) - Real.log (1 + w) / L| ≤ φ * |w|)
    (hYS : Y = (k * Real.log 2 - Real.log r) / L + Real.log (1 + ws) / L)
    (hlY : L * |Y| = |Real.log X|) (hY54 : 1 / 2 ^ 54 ≤ L * |Y|) : |y - Y| ≤ B * |Y| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hwlog := ln_abs_le_log hwsb
  have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ 1 / 2 ^ 1075 := by norm_num
  have hG0 := abs_nonneg Y
  have hLY : L * |Y| ≤ 24 / 10 * |Y| := mul_le_mul_of_nonneg_right hL2 hG0
  have hww : |w| ≤ 1001 / 1000 * |ws| + 1 / 2 ^ 1075 := by
    have := abs_sub_abs_le_abs_sub w ws; linarith only [this, ew, abs_nonneg ws]
  have hpY : ∀ {β : ℝ}, β ≤ B → β * |Y| ≤ B * |Y| := fun h =>
    mul_le_mul_of_nonneg_right h hG0
  have hφL : (φ : ℝ) * (L * |Y|) ≤ φ * Lhi * |Y| := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLhi hG0) hφ0
    linarith only [this]
  by_cases hk0 : k = 0
  · -- `k = 0`: `|ws| ≤ 1.012·L·|Y|`, `s` within `2^-60·|Y|`
    have hk0' : (k : ℝ) = 0 := by rw [hk0]; norm_num
    have hxz : X = z := by rw [← hzx, hk0]; simp
    have hvs : s = t := hs0 hk0'
    have hw1 : |ws| ≤ 1011 / 1000 * (L * |Y|) := by
      rcases hcase with ⟨r1, -⟩ | ⟨h, -⟩
      · have : 1 + ws = X := by rw [hwsd, hxz, r1]; ring
        rw [this, ← hlY] at hwlog
        linarith only [hwlog, hY54]
      · rw [← hxz, ← hlY] at h; linarith only [h, hY54]
    have hσ : |s - (k * Real.log 2 - Real.log r) / L| ≤ 2 / 2 ^ 60 * |Y| := by
      rcases hcase with ⟨r1, t0⟩ | -
      · rw [hvs, hk0', t0, r1]; simp
      · have e : s - (k * Real.log 2 - Real.log r) / L = (t * L + Real.log r) / L := by
          rw [hvs, hk0']; field_simp; ring
        rw [e]
        exact ln_t_zero hL1 hln (by rw [hYS, hk0']; field_simp; ring) hwsb hw1 hY54
    have hwX : |ws| / L ≤ 1011 / 1000 * |Y| := by
      rw [div_le_iff₀ hL0]; linarith only [hw1]
    have hsum := ln_sum hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA ey hP
    have hφw : (φ : ℝ) * |w| ≤ 1013 / 1000 * (φ * Lhi * |Y|) + 1 / 2 ^ 1075 := by
      have h2 := mul_le_mul_of_nonneg_left hww hφ0
      have h3 := mul_le_mul_of_nonneg_left hw1 hφ0
      have h4 := mul_le_mul_of_nonneg_right hφ1 hη0
      have h5 : 0 ≤ (φ : ℝ) * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
      linarith only [h2, h3, h4, h5, hφL, hη0]
    have h0 : 0 ≤ (φ : ℝ) * Lhi * |Y| :=
      mul_nonneg (mul_nonneg hφ0 (hL0.le.trans hLhi)) hG0
    refine le_trans ?_ (hpY hac1)
    linarith only [hsum, hwX, hφw, h0, hY54, hLY, hη]
  · -- `k ≠ 0`: `L·|Y| ≥ 0.33·|k|`
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hG : 33 / 100 * |(k : ℝ)| ≤ L * |Y| := by
      rw [hlY]; exact ln_log_size hz7 hz141 hzx hk1
    have hlw := ln_ws_small hL0 hwsb
    have hσ := lnS_far hL1 hk1 hcL htb hln hYS hG hlw es
    have hsum := ln_sum hη0 hL1 hL2 hYS hσ ew hwb (hwsb.trans (by norm_num)) ew2 eq hQ eA ey hP
    have hw1 : |ws| ≤ 31 / 10000 * (L * |Y|) := by linarith only [hwsb, hG, hk1]
    have hwX : |ws| / L ≤ 31 / 10000 * |Y| := by rw [div_le_iff₀ hL0]; linarith only [hw1]
    have hφw : (φ : ℝ) * |w| ≤ 32 / 10000 * (φ * Lhi * |Y|) + 1 / 2 ^ 1075 := by
      have h2 := mul_le_mul_of_nonneg_left hww hφ0
      have h3 := mul_le_mul_of_nonneg_left hw1 hφ0
      have h4 := mul_le_mul_of_nonneg_right hφ1 hη0
      have h5 : 0 ≤ (φ : ℝ) * (L * |Y|) := mul_nonneg hφ0 (mul_nonneg hL0.le hG0)
      linarith only [h2, h3, h4, h5, hφL, hη0]
    have h0 : 0 ≤ (φ : ℝ) * Lhi * |Y| :=
      mul_nonneg (mul_nonneg hφ0 (hL0.le.trans hLhi)) hG0
    refine le_trans ?_ (hpY hac2)
    linarith only [hsum, hwX, hφw, h0, hY54, hLY, hη]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The fast path**: within `2^p` ulp of `log_b x` on every positive normal `x`. -/
theorem lnFast_spec {P : LR64Words} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q L Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {x : Binary64} (hx : Fin64 x)
    (hn : 2 ^ (-1022 : ℤ) ≤ val x) :
    Fin64 (lnFast P Q x) ∧
      |val (lnFast P Q x) - Real.log (val x) / L| ≤ 2 ^ (p : ℤ) * ulp (Real.log (val x) / L) := by
  by_cases hx1 : val x = 1
  · have h2 := beq_iff_eq.1 h1
    rw [← lf_eq_one hx hx1] at h2
    generalize lnFast P Q x = y at h2
    have h3 : y = d64 0 := by rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h2]
    obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    rw [h3, hx1, Real.log_one, zero_div]
    refine ⟨f, ?_⟩
    rw [show val (d64 0) = 0 by rw [v]; norm_num, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge 0))
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fC, vC⟩ := F64.of_decodes hdec.1
  obtain ⟨fC0, vC0⟩ := F64.of_decodes hdec.2
  have hb := hI.base
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL1, hL2⟩, hC0⟩, hC1⟩, hcn⟩, hadd⟩, hc0b⟩, hφ0⟩, hφ1⟩, hac1⟩, hac2⟩ := hb
  have cast : ∀ {a b : ℚ}, a ≤ b → (a : ℝ) ≤ b := fun h => by exact_mod_cast h
  replace hL1 := (cast hL1).trans' (by push_cast; exact le_rfl) |>.trans hI.hL.1
  replace hL2 := hI.hL.2.trans (cast hL2)
  replace hC0 := cast hC0; replace hC1 := cast hC1; replace hc0b := cast hc0b
  replace hφ0 := cast hφ0; replace hφ1 := cast hφ1; replace hac1 := cast hac1; replace hac2 := cast hac2
  push_cast at hL2 hC0 hC1 hc0b hφ0 hφ1 hac1 hac2
  have hadd' : P.addA = true → c0 = 1 := fun hA => by
    rcases hadd with h | h
    · rw [hA] at h; exact absurd h (by decide)
    · exact h
  have hL0 : 0 < L := by linarith only [hL1]
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  have hcL := lfNear_spec hcn hI.hL (a := -Real.log 2)
    ⟨by push_cast; linarith only [m2], by push_cast; linarith only [m1]⟩
  push_cast at hcL
  rw [← sub_eq_add_neg] at hcL
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := ln_red hx hn
  obtain ⟨hRl, hTl, hT⟩ := lnTab_spec hI.tab
  obtain ⟨r, t, fR, vR, fT, vT, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, htb, hln, hzr⟩ := lnEntry_spec hE hI.hL
  have hTab : ∀ T : List (BitVec 64), T.length = 512 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 43) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold lnFast
  simp only []
  rw [hTab _ hRl, hTab _ hTl, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff9 at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff9 at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  have hzg : OnGrid (wordAbs zw) := vZ ▸ onGrid_val fZ
  have hzlo : (zLo9 j : ℝ) ≤ wordAbs zw := by
    unfold zLo9; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff9 + j * 2 ^ 43) zw with h | h
    · exact (wordAbs_lt (by unfold wOff9; omega) h).le
    · rw [show zw = wOff9 + j * 2 ^ 43 by omega]
  have hzhi : wordAbs zw ≤ (zHi9 j : ℝ) := by
    unfold zHi9; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  set z := wordAbs zw
  obtain ⟨hwsb, hcase⟩ := hzr z hzlo hzhi
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz141 : z ≤ 141 / 100 := hzhi.trans zh141
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `kf`
  obtain ⟨hkf, hkv⟩ := lnKf_spec (kk := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)
    (by rw [hkk]; exact hq3)
  rw [hkk] at hkv
  set kf := lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd9) >>> 52)
  set k : ℤ := (q : ℤ) - 1024 with hkd
  have hkb : |(k : ℝ)| ≤ 1024 := by
    rw [← Int.cast_abs]
    have : |k| ≤ 1024 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  -- `s`
  have hsb : |(k : ℝ) * c + t| ≤ 1025 := by
    have := abs_add_le ((k : ℝ) * c) t
    rw [abs_mul, abs_of_nonneg hC0] at this
    have h2 := mul_le_mul hkb hC1 hC0 (by norm_num)
    linarith only [this, h2, htb]
  obtain ⟨fs, es, -⟩ := fma_step hkf fC fT (B := 1025) (by rw [hkv, vC, vT]; exact hsb) (by norm_num)
  have vs := fma_val fs
  rw [hkv, vC, vT] at es vs
  set s := ExecFloat.Binary.fma kf (d64 P.wC) (ExecFloat.Binary.ofNatBits (P.T.getD j 0).toNat)
  -- `w`
  obtain ⟨fm1, vm1⟩ := F64.of_decodes (w := wMOne64) (q := -1) (by decide +kernel)
  push_cast at vm1
  set ws := z * r - 1 with hwsd
  obtain ⟨fw, ew, -⟩ := fma_step fZ fR fm1 (B := 1 / 1010) (by
    rw [vZ, vR, vm1, ← sub_eq_add_neg]; exact hwsb) (by norm_num)
  rw [vZ, vR, vm1, ← sub_eq_add_neg, ← hwsd] at ew
  set w := ExecFloat.Binary.fma (ExecFloat.Binary.ofNatBits zw) (ExecFloat.Binary.ofNatBits
    (P.R.getD j 0).toNat) (d64 wMOne64)
  have hwb : |val w| ≤ 1 / 1000 := by
    have := abs_sub_abs_le_abs_sub (val w) ws
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [this, ew, hwsb, hη]
  -- `w2`, `q`
  obtain ⟨fw2, ew2, bw2⟩ := mul_step fw fw (B := 1 / 1000) (by
    rw [abs_mul]; have := mul_le_mul hwb hwb (abs_nonneg _) (by norm_num); linarith only [this])
    (by norm_num)
  obtain ⟨fq, eq, hQ⟩ := Q.spec w (w * w) fw fw2 (hwb.trans (by norm_num)) ew2
  have hqb : |val (Q.qf w (w * w))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (Q.qf w (w * w)))
      (hornR (Q.Qc.map (fun q : ℚ => (q : ℝ))) (val w))
    linarith only [this, eq, hQ]
  -- `a`
  have hsv : |val s| ≤ 1100 := by
    have := abs_sub_abs_le_abs_sub (val s) ((k : ℝ) * c + t)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith only [this, es, hsb, hη]
  have hab : |val w * c0 + val s| ≤ 1200 := by
    have := fma_bound hwb hc0b hsv; linarith only [this]
  obtain ⟨fA, eA⟩ := lnA_step fC0 vC0 hadd' fw fs (hab.trans (by norm_num))
  set a := lrA P w s
  have hav : |val a| ≤ 1300 := by
    have := abs_sub_abs_le_abs_sub (val a) (val w * c0 + val s)
    have hη : (1 : ℝ) / 2 ^ 1075 ≤ 1 := by norm_num
    linarith only [this, eA, hab, hη]
  -- `y`
  obtain ⟨fy, ey, -⟩ := fma_step fw2 fq fA (B := 1400) (by
    have := fma_bound bw2 hqb hav; linarith only [this]) (by norm_num)
  refine ⟨fy, ?_⟩
  set y := ExecFloat.Binary.fma (w * w) (Q.qf w (w * w)) a
  -- `log_b x`
  have hdecm := lq_decomp (L := L) hz0 hr0 (k := k) hzx
  rw [← hwsd] at hdecm
  set Y := Real.log (val x) / L with hYd
  have hYS : Y = (k * Real.log 2 - Real.log r) / L + Real.log (1 + ws) / L := by rw [hdecm]; ring
  have hP := hI.poly (val w) hwb
  simp only [List.map_cons, hornR] at hP
  have hlY : L * |Y| = |Real.log (val x)| := by
    rw [hYd, abs_div, abs_of_pos hL0]; field_simp
  -- the size of `log x`
  have hY54 : 1 / 2 ^ 54 ≤ L * |Y| := by
    rw [hlY]; exact abs_log_ge hx (lt_of_lt_of_le (two_zpow_pos _) hn) hx1
  -- the bound
  have hR : |val y - Y| ≤ 2 ^ p / 2 ^ 53 * |Y| :=
    ln_bound hL1 hL2 hI.hL.2 hφ0 hφ1 hac1 hac2 hcL htb hln hz7 hz141 hzx hwsd hwsb
      (hcase.imp_left fun h => ⟨by rw [h.1]; norm_num, by rw [h.2]; norm_num⟩) (fun h0 => by
    rw [vs, h0, zero_mul, zero_add, ← vT]; exact roundAt_of_onGrid (onGrid_val fT)) es ew hwb ew2 eq hQ
      eA ey hP hYS hlY hY54
  rw [zpow_natCast]
  have hul := ulp_ge Y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hul
  have := mul_le_mul_of_nonneg_left hul (by positivity : (0 : ℝ) ≤ 2 ^ p)
  refine hR.trans (le_trans (le_of_eq ?_) this)
  ring

/-- **The whole function**: within `2^p` ulp, given a faithful slow path. -/
theorem lnFn_spec {P : LR64Words} {Q : LRQ} {L : ℝ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q L Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {g : Fn1D}
    (hg : (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 (g.run x) ∧
      |val (g.run x) - Real.log (val x) / L| ≤ 2 ^ (0 : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 g.run) (name : String) :
    (∀ x : Binary64, Fin64 x → 0 < val x → Fin64 ((lnFn P Q g name).run x) ∧
      |val ((lnFn P Q g name).run x) - Real.log (val x) / L| ≤
        2 ^ (p : ℤ) * ulp (Real.log (val x) / L)) ∧
      Log2SpecEnds64 (lnFn P Q g name).run := by
  rw [show (lnFn P Q g name).run = lnF P Q g.run from funext (lnFn_run P Q g name)]
  refine ⟨fun x hx hpos => ?_, lq64G_ends _ hg.2⟩
  unfold lnF lq64G
  split_ifs with hc
  · exact lnFast_spec hI h1 hx (lq64_cond hc).2
  · obtain ⟨f, e⟩ := hg.1 x hx hpos
    refine ⟨f, e.trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
    · exact zpow_le_zpow_right₀ (by norm_num) (by positivity)
    · exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _)

/-- `lnFn_spec` in base `e`. -/
theorem lnFn_log {P : LR64Words} {Q : LRQ} {Llo Lhi c c0 φ : ℚ} {p : ℕ}
    (hI : LNInst P Q 1 Llo Lhi c c0 φ p) (h1 : lnOneOK P Q = true) {g : Fn1D}
    (hg : LogSpec64 g.run 0) (name : String) : LogSpec64 (lnFn P Q g name).run p := by
  unfold LogSpec64 at hg ⊢
  have h := lnFn_spec hI h1 (g := g) (by simpa only [div_one] using hg) name
  simpa only [div_one] using h

end Mathri.Log
