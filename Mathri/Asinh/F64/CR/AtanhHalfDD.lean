/-
`log(X + T)/2` for a double-double argument, the kernel of the fast path of the binary64 correctly
rounded `atanh`: that of `Mathri.Log.F64.CR.FastDD` in base `e²`. With `X = 2^k·z`, and `s`, `lo` of
`Mathri.Log.F64.CR.FastRed` from the tables of base `e²`:

    w  = fma(z/2, R, -1/2)          = (z·R - 1)/2, exact: `z/2` is the word of `z` less `2^52`
    d  = T·(2^(-k-1)·R)             ≈ (T/X)·(1 + v)/2, for v = 2w
    a  = lo + fma(-(w + w), d, d)

and the end of `Mathri.Asinh.F64.CR.AtanhHalfEnd` (`ahDD_spec`).
-/
module

public import Mathri.Asinh.F64.CR.AtanhHalfEnd
public import Mathri.Log.F64.CR.FastDD
import Mathri.Log.F64.CR.FastDDErr
import Mathri.Log2.F64.Red
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean model -/

/-- `-1/2`. -/
def wMHalf64 : Nat := 0xbfe0000000000000

/-- `z/2`. -/
def ahZ (X : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) - (lfK X <<< 52)) +
    0x3ff0000000000000#64)).toNat
def ahW (P : LFWords) (X : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ahZ X) (l64Tab P.R (lfI X)) (d64 wMHalf64)
/-- `2^(-k-1)`. -/
def ahSc (X : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits ((2046#64 - lfK X) <<< 52).toNat
def ahD (P : LFWords) (X T : Binary64) : Binary64 := T * (ahSc X * l64Tab P.R (lfI X))
/-- The rest `a`. -/
def ahA (P : LFWords) (X T : Binary64) : Binary64 :=
  lfLo P X + ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)

/-- The head `h` of the kernel. -/
def ahH (P : LFWords) (X : Binary64) : Binary64 := lfS P X + ahW P X

/-- The tail `l` of the kernel. -/
noncomputable def ahT (P : LFWords) (X T : Binary64) : Binary64 :=
  ahL P (ahW P X) (ahW P X * ahW P X) (((lfS P X - ahH P X) + ahW P X) + ahA P X T)

/-- The width `e` of the kernel. -/
def ahEE (P : LFWords) (X : Binary64) : Binary64 := ahE P (ahW P X * ahW P X) (ahH P X)

/-- `log(X + T)/2`, or `slow`. -/
noncomputable def ahDD (P : LFWords) (X T slow : Binary64) : Binary64 :=
  ahEnd P (ahW P X) (lfS P X) (ahA P X T) slow

/-! ## The error -/

/-- Half a binary64 that is not too small. -/
private theorem half_grid {x : ℝ} (hg : OnGrid x) (h : x = 0 ∨ 1 / 2 ^ 60 ≤ |x|) : OnGrid (x / 2) := by
  rcases h with h | h
  · rw [h, zero_div]; exact onGrid_zero
  obtain ⟨m, e, hm, hmb, -⟩ := hg
  have he : -114 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-115 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hmb.le
    have h3 := mul_le_mul h2 h1 (two_zpow_pos _).le (by norm_num)
    rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hm] at h3
    rw [show (2 : ℝ) ^ 53 * 2 ^ (-115 : ℤ) = 1 / 2 ^ 62 by norm_num] at h3
    have h4 := h.trans h3; norm_num at h4
  refine ⟨m, e - 1, ?_, hmb, by omega⟩
  rw [hm, zpow_sub_one₀ (by norm_num)]; ring

/-- `w = v/2` exactly. -/
theorem ahW_spec {P : LFWords} {L : ℝ} {X : Binary64} {k : ℤ} {r : ℝ} (h : LFRed P L X k r)
    (hx : Fin64 X) (hn : 2 ^ (-1022 : ℤ) ≤ val X) :
    Fin64 (ahW P X) ∧ val (ahW P X) = val (lfV P X) / 2 := by
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hn
  have hzlo : 2 ^ 52 * 2 ≤ zw := by unfold wOff at hz1; omega
  have hzhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  have ez : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X) - (lfK X <<< 52) +
      0x3ff0000000000000#64).toNat = zw - 2 ^ 52 := by
    unfold lfK
    rw [BitVec.toNat_add] at hzw ⊢
    simp only [BitVec.toNat_ofNat] at hzw ⊢
    omega
  obtain ⟨fz, vz⟩ := f64_word (a := zw - 2 ^ 52) (by omega) (by omega)
  have hhalf : wordAbs (zw - 2 ^ 52) = wordAbs zw / 2 := by
    unfold wordAbs
    rw [show (zw - 2 ^ 52) % 2 ^ 52 = zw % 2 ^ 52 by omega,
      show (zw - 2 ^ 52) / 2 ^ 52 = zw / 2 ^ 52 - 1 by omega,
      show ((zw / 2 ^ 52 - 1 : ℕ) : ℤ) - 1075 = ((zw / 2 ^ 52 : ℕ) : ℤ) - 1075 - 1 by omega,
      zpow_sub_one₀ (by norm_num)]
    ring
  have hqk : (q : ℤ) - 1024 = k := by
    have h1 := h.hk
    have h2 : (lfK X).toNat = q := hkk
    omega
  have hXz : val X * 2 ^ (-k) = wordAbs zw := by
    rw [← hzx, hqk, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
  obtain ⟨fm, vm⟩ := of_decodes (w := wMHalf64) (q := -1 / 2) (by decide +kernel)
  push_cast at vm
  have hZ : ahZ X = ExecFloat.Binary.ofNatBits (zw - 2 ^ 52) := by unfold ahZ; rw [ez]
  have hv : val (ahZ X) * val (l64Tab P.R (lfI X)) + val (d64 wMHalf64) = val (lfV P X) / 2 := by
    have := h.hX
    rw [hXz] at this
    rw [hZ, vz, hhalf, h.vR, vm]; linarith only [this]
  have fz' : Fin64 (ahZ X) := by rw [hZ]; exact fz
  have f : Fin64 (ahW P X) := fma_fin fz' h.fR fm (big64 (by
    rw [hv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [h.hv]))
  refine ⟨f, ?_⟩
  have f' := f
  unfold ahW at f' ⊢
  rw [fma_exact f' (by rw [hv]; exact half_grid (onGrid_val h.fv) h.v0), hv]

/-- The scale `2^(-k-1)`, for `kk = k + 1024`. -/
private theorem ahSc_spec {X : Binary64} {k : ℤ} (hk : (lfK X).toNat = k + 1024) (h1 : -1022 ≤ k)
    (h2 : k ≤ 1020) : Fin64 (ahSc X) ∧ val (ahSc X) = 2 ^ (-k - 1) := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (lfK X).toNat = q := ⟨_, rfl⟩
  have hw : ((2046#64 - lfK X) <<< 52).toNat = (2046 - q) * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hq]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    omega
  unfold ahSc
  rw [hw]
  obtain ⟨f, v⟩ := lf_word_fin (a := (2046 - q) * 2 ^ 52) (by omega) (by omega)
  exact ⟨f, by rw [v, lf_wordAbs_exp, show ((2046 - q : ℕ) : ℤ) - 1023 = -k - 1 by omega]⟩

/-- The tail `T` as the kernel sees it: `d1` is close to `log(1 + T/X)/2`. -/
private theorem ah_tail {P : LFWords} {X T : Binary64} {k : ℤ} {r Λ : ℝ} (h : LFRed P 2 X k r)
    (fX : Fin64 X) (fT : Fin64 T) (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X)
    (hY : |Real.log (val X + val T) - Λ| ≤ |Λ| / 2 ^ 71) :
    Fin64 (ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)) ∧
      |val (ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T))| ≤ 83 / 100 / 2 ^ 52 ∧
      |(k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X))) / 2 +
        val (ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)) - Λ / 2| ≤
          |Λ| / 2 ^ 72 + 1 / 2 ^ 102 + 13 / 8 / 2 ^ 53 * (val (lfV P X) * val (lfV P X)) := by
  have hv := h.hv
  have hr0 := h.hr0
  have hXp : 0 < val X := lt_of_lt_of_le (two_zpow_pos _) hX0
  obtain ⟨fw, vw⟩ := ahW_spec h fX hX0
  have hk : k ≤ 1020 := by
    by_contra hc
    have h1 : (2 : ℝ) ^ (-k) ≤ 2 ^ (-1021 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul hX1 h1 (two_zpow_pos _).le (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num), show (1020 : ℤ) + -1021 = -1 by norm_num,
      show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at h2
    linarith only [h2, h.hz.1]
  -- `sc·R`, exact
  obtain ⟨fsc, vsc⟩ := ahSc_spec h.hk h.hk1 hk
  have hr7 : 7 / 10 ≤ r := by
    have h1 := mul_le_mul_of_nonneg_right h.hz.2 hr0.le
    rw [h.hX] at h1; linarith only [h1, (abs_le.1 hv).1]
  have hsr : |val (ahSc X) * val (l64Tab P.R (lfI X))| ≤ 2 ^ (1023 : ℤ) := by
    have h2k : (2 : ℝ) ^ (-k - 1) ≤ 2 ^ (1022 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by linarith only [h.hk1])
    rw [vsc, h.vR, abs_of_pos (mul_pos (two_zpow_pos _) hr0)]
    refine (mul_le_mul h2k h.hr1 hr0.le (two_zpow_pos _).le).trans ?_
    rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have fsr := mul_fin fsc h.fR hsr
  have vsr : val (ahSc X * l64Tab P.R (lfI X)) = 2 ^ (-k) * r / 2 := by
    rw [mul_exact fsr ?_, vsc, h.vR, zpow_sub_one₀ (by norm_num)]
    · ring
    rw [vsc, h.vR]
    obtain ⟨m, e, hm, hmb, -⟩ := (h.vR ▸ onGrid_val h.fR : OnGrid r)
    have he : -53 ≤ e := by
      by_contra hc
      have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : |(m : ℝ)| ≤ 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hmb.le
      have h3 := mul_le_mul h2 h1 (two_zpow_pos _).le (by norm_num)
      rw [← abs_of_pos (two_zpow_pos e), ← abs_mul, ← hm, abs_of_pos hr0] at h3
      rw [show (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 by norm_num] at h3
      linarith only [hr7, h3]
    refine ⟨m, -k - 1 + e, ?_, hmb, by omega⟩
    rw [hm, zpow_add₀ (by norm_num)]; ring
  -- `T/X`
  set δ := val T / val X with hδd
  have hδ : |δ| ≤ 13 / 4 / 2 ^ 53 := by
    rw [hδd, abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; exact hT
  have hD : val T * (2 ^ (-k) * r / 2) * 2 = δ * (1 + val (lfV P X)) := by
    rw [← h.hX, hδd]; field_simp
  have hδ1 : 0 < 1 + δ := by linarith only [(abs_le.1 hδ).1]
  have hℓ : Real.log (val X + val T) = (k * Real.log 2 - Real.log r) + Real.log (1 + val (lfV P X)) +
      Real.log (1 + δ) := by
    rw [← h.hlog, ← Real.log_mul hXp.ne' hδ1.ne']
    congr 1; rw [hδd]; field_simp
  have h1v : |1 + val (lfV P X)| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.1 hv).1, (abs_le.1 hv).2]
  -- `d`, `d1`
  have bD : |δ * (1 + val (lfV P X))| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul hδ h1v (abs_nonneg _) (by positivity); linarith only [this]
  obtain ⟨fd, vd⟩ := mul_ok fT fsr (by
    rw [vsr]
    rw [← hD, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bD
    linarith only [bD])
  have rd : Rnd (val (ahD P X T) * 2) (δ * (1 + val (lfV P X))) :=
    rnd_scale vd (by norm_num) (by norm_num) (by rw [vsr]; exact hD)
  have bd : |val (ahD P X T)| ≤ 1 := by
    have := (rd.abs_le bD).2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; linarith only [this]
  have ww : val (ahW P X) + val (ahW P X) = val (lfV P X) := by rw [vw]; ring
  obtain ⟨fww, vww⟩ := add_ex fw fw (by rw [ww]; exact onGrid_val h.fv)
    (by rw [ww]; linarith only [hv])
  rw [ww] at vww
  have hm : (val (-(ahW P X + ahW P X)) * val (ahD P X T) + val (ahD P X T)) * 2 =
      -val (lfV P X) * (val (ahD P X T) * 2) + val (ahD P X T) * 2 := by
    rw [val_neg fww, vww]; ring
  have fd1 : Fin64 (ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)) := by
    refine fma_fin (neg_fin fww) fd fd (big64 ?_)
    have h1 := abs_add_le (val (-(ahW P X + ahW P X)) * val (ahD P X T)) (val (ahD P X T))
    rw [abs_mul, val_neg fww, abs_neg, vww] at h1
    have h2 := mul_le_mul hv bd (abs_nonneg _) (by norm_num)
    rw [val_neg fww, vww]
    linarith only [h1, h2, bd]
  have rd1 := rnd_scale (fma_val fd1) (by norm_num : (0 : ℝ) < 2) (by norm_num) hm
  obtain ⟨b1, hreal⟩ := dd_real (K := k * Real.log 2 - Real.log r) le_rfl hv hδ rfl rd rd1 hℓ hY
  refine ⟨fd1, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at b1; linarith only [b1]
  · set d1 := ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)
    rw [show (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X))) / 2 + val d1 - Λ / 2 =
      (k * Real.log 2 - Real.log r + Real.log (1 + val (lfV P X)) + val d1 * 2 - Λ) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hreal]

/-- What `ahOut_spec` asks for, on real numbers: `K = k·log 2 - log r`, `Λ` the logarithm, `g` the rest
of `log(1 + v)`. -/
private theorem ah_real {v s lo d1 a K g Λ : ℝ} (hv : |v| ≤ 23 / 4000) (hg : |g - v| ≤ 58 / 10000 * |v|)
    (hs : (s = 0 ∧ lo = 0 ∧ K = 0) ∨ (77 / 10000 ≤ |s| * 2 ∧ |lo| ≤ |s| / 2 ^ 30 ∧
      |(s + lo) * 2 - K| ≤ |s| / 2 ^ 76))
    (h26 : 1 / 2 ^ 26 ≤ |Λ|) (b1 : |d1| ≤ 83 / 100 / 2 ^ 52) (ra : Rnd a (lo + d1))
    (h : |(K + g) / 2 + d1 - Λ / 2| ≤ |Λ| / 2 ^ 72 + 1 / 2 ^ 102 + 13 / 8 / 2 ^ 53 * (v * v)) :
    1 / 2 ^ 60 ≤ |s + v / 2| ∧ |a| ≤ |s + v / 2| / 2 ^ 24 ∧
      |s + v / 2 + a + (g - v) / 2 - Λ / 2| ≤ 9 / 10 / 2 ^ 70 * |s + v / 2| + 13 / 8 / 2 ^ 53 * (v * v) := by
  have hvv : v * v ≤ 23 / 4000 * |v| := by
    rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hv (abs_nonneg v)
  have hv0 := abs_nonneg v
  -- `M` against `Λ`, and the head
  have key : 49 / 100 * |Λ| ≤ |s + v / 2| + 1 / 2 ^ 45 * |v| ∧ |lo| ≤ |s + v / 2| / 2 ^ 28 ∧
      |s + lo - K / 2| ≤ |s + v / 2| / 2 ^ 74 ∧ |v| ≤ 6 * |s + v / 2| := by
    rcases hs with ⟨s0, l0, k0⟩ | ⟨s1, l1, e1⟩
    · rw [k0, zero_add] at h
      rw [s0, l0, k0]
      simp only [zero_add, sub_zero, abs_zero, zero_div]
      have hM : |v / 2| = |v| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hM]
      refine ⟨?_, by positivity, by positivity, by linarith only [hv0]⟩
      have a1 := abs_sub (g / 2 + d1) (g / 2 + d1 - Λ / 2)
      rw [show g / 2 + d1 - (g / 2 + d1 - Λ / 2) = Λ / 2 by ring, abs_div Λ,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a1
      have a2 := abs_add_le (g / 2) d1
      rw [abs_div g, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a2
      have a3 := abs_sub_abs_le_abs_sub g v
      linarith only [a1, a2, a3, hg, h, b1, h26, hvv, hv0]
    · have hM : |s| / 4 ≤ |s + v / 2| := by
        have := abs_sub_abs_le_abs_sub s (-(v / 2))
        rw [abs_neg, sub_neg_eq_add, abs_div v, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        linarith only [this, s1, hv]
      have e2 : |s + lo - K / 2| ≤ |s| / 2 ^ 77 := by
        rw [show s + lo - K / 2 = ((s + lo) * 2 - K) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [e1]
      have hvM : |v| ≤ 6 * |s + v / 2| := by
        have h1 := abs_sub_abs_le_abs_sub (v / 2) (-s)
        have h2 := abs_sub_abs_le_abs_sub s (-(v / 2))
        rw [abs_neg, sub_neg_eq_add, abs_div v, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1 h2
        rw [add_comm (v / 2) s] at h1
        linarith only [h1, h2, s1, hv, hM]
      refine ⟨?_, by linarith only [hM, l1], by linarith only [hM, e2, abs_nonneg s], hvM⟩
      have e : Λ / 2 = (s + v / 2) + (g - v) / 2 + d1 + (lo - (s + lo - K / 2)) -
          ((K + g) / 2 + d1 - Λ / 2) := by ring
      have a1 := abs_sub ((s + v / 2) + (g - v) / 2 + d1 + (lo - (s + lo - K / 2)))
        ((K + g) / 2 + d1 - Λ / 2)
      rw [← e, abs_div Λ, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a1
      have a2 := abs_add_le ((s + v / 2) + (g - v) / 2 + d1) (lo - (s + lo - K / 2))
      have a3 := abs_add_le ((s + v / 2) + (g - v) / 2) d1
      have a4 := abs_add_le (s + v / 2) ((g - v) / 2)
      rw [abs_div (g - v), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at a4
      have a5 := abs_sub lo (s + lo - K / 2)
      linarith only [a1, a2, a3, a4, a5, hg, h, b1, h26, hvv, hvM, hM, e2, l1, hv0]
  obtain ⟨k1, k2, k3, k4⟩ := key
  have hM0 : 1 / 2 ^ 28 ≤ |s + v / 2| := by linarith only [k1, k4, h26]
  obtain ⟨ea, ba⟩ := ra.abs_le ((abs_add_le lo d1).trans (add_le_add k2 b1))
  refine ⟨by linarith only [hM0], by linarith only [ba, hM0], ?_⟩
  have e : s + v / 2 + a + (g - v) / 2 - Λ / 2 = (a - (lo + d1)) + (s + lo - K / 2) +
      ((K + g) / 2 + d1 - Λ / 2) := by ring
  rw [e]
  have a1 := abs_add_le ((a - (lo + d1)) + (s + lo - K / 2)) ((K + g) / 2 + d1 - Λ / 2)
  have a2 := abs_add_le (a - (lo + d1)) (s + lo - K / 2)
  linarith only [a1, a2, ea, k3, h, k1, k4, hM0]

/-- **The kernel** without its test: `h + l` near `Λ/2`, for `Λ` within `2^-71·|Λ|` of `log(X + T)`,
and `v²` against `|s + w|`. -/
theorem ahDD_near {P : LFWords} {Llo Lhi ch cl c0h c0l B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 2 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 2) (13 / 8) B φ cE p0 p1 p2 p3 p4 p5)
    (hH : AtanhHalfWords P cE p0 p1 p2 p3 p4 p5) {X T : Binary64} {Λ : ℝ} (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X) (h26 : 1 / 2 ^ 26 ≤ |Λ|)
    (hY : |Real.log (val X + val T) - Λ| ≤ |Λ| / 2 ^ 71) :
    LFKNear (ahH P X) (ahT P X T) (ahEE P X) cE B (val (lfV P X) * val (lfV P X))
      |val (lfS P X) + val (ahW P X)| (Λ / 2) ∧
      val (lfV P X) * val (lfV P X) ≤ 3392 / 100000 * |val (lfS P X) + val (ahW P X)| ∧
      1 / 2 ^ 60 ≤ |val (lfS P X) + val (ahW P X)| := by
  obtain ⟨k, r, h⟩ := lfRed_spec hI fX hX0
  obtain ⟨fw, vw⟩ := ahW_spec h fX hX0
  obtain ⟨fd1, b1, hreal⟩ := ah_tail h fX fT hX0 hX1 hT hY
  have hlo1 : |val (lfLo P X)| ≤ 1 := by
    rcases h.hs with ⟨-, l0, -⟩ | ⟨-, l1, -⟩
    · rw [l0]; norm_num
    · linarith only [l1, h.hsb]
  unfold ahT ahEE ahH ahA
  set d1 := ExecFloat.Binary.fma (-(ahW P X + ahW P X)) (ahD P X T) (ahD P X T)
  obtain ⟨fa, va⟩ := add_ok h.flo fd1 (by
    have := abs_add_le (val (lfLo P X)) (val d1); linarith only [this, hlo1, b1])
  have ra : Rnd (val (lfLo P X + d1)) (val (lfLo P X) + val d1) := by rw [Rnd, va]; exact rn_err _
  obtain ⟨c1, c2, c3⟩ := ah_real h.hv (log_rest h.hv)
    (h.hs.imp (fun h => ⟨h.1, h.2.1, h.2.2.1⟩) id) h26 b1 ra hreal
  rw [← vw] at c1 c2 c3
  refine ⟨ahOut_near hQ hH fw vw h.fs fa h.hv h.hsg h.hsb h.v0 c1 c2 (by
    rw [lfG]; push_cast; exact c3), ?_, c1⟩
  have w1 := mul_le_mul_of_nonneg_right h.hv (abs_nonneg (val (lfV P X)))
  rw [abs_mul_abs_self] at w1
  have w2 : |val (ahW P X)| = |val (lfV P X)| / 2 := by
    rw [vw, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rcases h.hs with ⟨s0, -, -, -⟩ | ⟨s1, -, -⟩
  · rw [s0, zero_add, w2]; linarith only [w1, abs_nonneg (val (lfV P X))]
  · have := abs_sub_abs_le_abs_sub (val (lfS P X)) (-val (ahW P X))
    rw [abs_neg, sub_neg_eq_add, w2] at this
    linarith only [this, s1, h.hv, w1]

/-- **The kernel**: where the test passes, `h + l` is `RN(Λ/2)`, for `Λ` within `2^-71·|Λ|` of
`log(X + T)`. -/
theorem ahDD_spec {P : LFWords} {Llo Lhi ch cl c0h c0l B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hI : LFInst P 2 Llo Lhi ch cl c0h c0l) (hQ : LFPoly P (lfG 2) (13 / 8) B φ cE p0 p1 p2 p3 p4 p5)
    (hH : AtanhHalfWords P cE p0 p1 p2 p3 p4 p5) {X T : Binary64} {Λ : ℝ} (fX : Fin64 X) (fT : Fin64 T)
    (hX0 : 2 ^ (-1022 : ℤ) ≤ val X) (hX1 : val X ≤ 2 ^ (1020 : ℤ))
    (hT : |val T| ≤ 13 / 4 / 2 ^ 53 * val X) (h26 : 1 / 2 ^ 26 ≤ |Λ|)
    (hY : |Real.log (val X + val T) - Λ| ≤ |Λ| / 2 ^ 71)
    (hs : ¬ 0 < (ahOut P (ahW P X) (lfS P X) (ahA P X T)).2.toNat) :
    Fin64 (ahOut P (ahW P X) (lfS P X) (ahA P X T)).1 ∧
      val (ahOut P (ahW P X) (lfS P X) (ahA P X T)).1 = Model.roundAt fmt (Λ / 2)  :=
  (ahDD_near hI hQ hH fX fT hX0 hX1 hT h26 hY).1.ziv (lf_eq_of_xor hs)

end Mathri.Asinh
