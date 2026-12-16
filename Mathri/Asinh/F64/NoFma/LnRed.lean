/-
The head of the FMA-free kernels of the binary64 `asinh`, `acosh` and `atanh` (`p1`, `p26`), as
`Mathri.Asinh.lnRed_spec` with each FMA a product and a sum (`lnHeadN_spec`):
`s = RN(RN(kf·CH) + Lh[j])` is still `K·CH + Lh` exactly, since `K·CH` and the sum lie on the grid
`2^-42` below `2^53` of its steps. The reduced argument `w` is each program's own; `ln_farN`
is `Mathri.Asinh.ln_far` for a `w` within `2u` of `w*`.
-/
module

public import Mathri.Log2.F64.P1.Kernel
public import Mathri.Asinh.F64.LnRed
import Mathri.Log2.Red
import Mathri.Log2.F64.Spec
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `s = RN(RN(kf·CH) + Lh)`. -/
def lnSN (P : LQ64Words) (th off : Binary64) : Binary64 := lnKf th off * d64 P.wCH + lnLh P th

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- **The head without FMA**: on a finite `th ≥ 1` and `off = 1024 - e`, `e ≤ 2`, with
`th = 2^k·z` and `K = k + e`: `kf = K`, `s = K·CH + Lh` exactly, the words `z`, `R`, `Ll`, and the
obligations of the entry `j`. -/
theorem lnHeadN_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th off : Binary64} (fth : Fin64 th)
    (foff : Fin64 off) {e : ℕ} (he : e ≤ 2) (hoff : val off = 1024 - e) (h1 : 1 ≤ val th) :
    ∃ (q : ℕ) (z r lh ll : ℝ),
      (lnKk th).toNat = q ∧ 1024 ≤ q ∧ q ≤ 2048 ∧
      7 / 10 ≤ z ∧ z ≤ 141 / 100 ∧ z * 2 ^ ((q : ℤ) - 1024) = val th ∧
      Fin64 (lnZ th) ∧ val (lnZ th) = z ∧
      0 < r ∧ r ≤ 3 / 2 ∧ |lh| ≤ 52 / 100 ∧ |ll| ≤ 1 / 2 ^ 43 ∧
      |lh + ll - -Real.log r| ≤ 1 / 2 ^ 94 ∧
      Fin64 (lnR P th) ∧ val (lnR P th) = r ∧ Fin64 (lnLl P th) ∧ val (lnLl P th) = ll ∧
      Fin64 (lnKf th off) ∧ val (lnKf th off) = (((q : ℤ) - 1024 + e : ℤ) : ℝ) ∧
      |((((q : ℤ) - 1024 + e : ℤ)) : ℝ)| ≤ 1100 ∧
      Fin64 (lnSN P th off) ∧ val (lnSN P th off) = (((q : ℤ) - 1024 + e : ℤ) : ℝ) * ch + lh ∧
      |z * r - 1| ≤ 1 / 54 ∧
      (r = 1 → lh = 0 ∧ ll = 0 ∧ -(1 / 69) ≤ z * r - 1 ∧ z * r - 1 ≤ 1 / 54) ∧
      (r ≠ 1 → |z * r - 1| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z)) := by
  obtain ⟨⟨fCH, vCH⟩, -, -⟩ := hI.words
  obtain ⟨⟨nCH, hnCH⟩, hch0, hch1, -, -⟩ := lq64Base_spec hI.base
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val th :=
    le_trans (by rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num) h1
  -- the reduction and the entry
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red fth hn
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr15, ⟨nl, hnl⟩, hlh, hll, hlam, hone, hother⟩ := lq64Entry_spec hE
  rw [baseL_false, div_one] at hlam
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T (lnIw th) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab lnIw lnU; rw [hTl, hjj]
  have eR : lnR P th = ExecFloat.Binary.ofNatBits (P.R.getD j 0).toNat := hTab _ hRl
  have eLh : lnLh P th = ExecFloat.Binary.ofNatBits (P.Lh.getD j 0).toNat := hTab _ hLhl
  have eLl : lnLl P th = ExecFloat.Binary.ofNatBits (P.Ll.getD j 0).toNat := hTab _ hLll
  have eZ : lnZ th = ExecFloat.Binary.ofNatBits zw := by unfold lnZ lnKk lnU; rw [hzw]
  have hkk' : (lnKk th).toNat = q := hkk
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
  -- `q`, `K = q - 1024 + e`
  have hq1024 : 1024 ≤ q := by
    by_contra hc
    have : (2 : ℝ) ^ ((q : ℤ) - 1024) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_left this hz0.le
    rw [hzx] at h2
    norm_num at h2
    linarith only [h2, h1, hz141]
  have hkn : (lnKk th).toNat < 2 ^ 53 := by rw [hkk']; omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  rw [hkk'] at vkd
  set K : ℤ := (q : ℤ) - 1024 + e with hKd
  have hKb : |(K : ℝ)| ≤ 1100 := by
    rw [← Int.cast_abs]
    have : |K| ≤ 1100 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hKq : (q : ℝ) - (1024 - e) = (K : ℝ) := by rw [hKd]; push_cast; ring
  have hkf : Fin64 (lnKf th off) :=
    sub_fin fkd foff (by rw [vkd, hoff, hKq]; exact hKb.trans (by norm_num))
  have hkv : val (lnKf th off) = K := by
    unfold lnKf
    rw [sub_exact hkf ?_, vkd, hoff, hKq]
    rw [vkd, hoff, hKq]
    exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  -- `s = K·CH + Lh`, exact: the product is exact, and so is the sum
  have hn1 : |(nCH : ℝ)| ≤ 2 ^ 42 := by
    have : (nCH : ℝ) = ch * 2 ^ 42 := by rw [hnCH]; field_simp
    rw [this, abs_of_nonneg (mul_nonneg hch0 (by norm_num))]
    have := mul_le_mul_of_nonneg_right hch1 (by norm_num : (0 : ℝ) ≤ 2 ^ 42); linarith only [this]
  have hKn : |((K * nCH : ℤ) : ℝ)| < 2 ^ 53 := by
    push_cast
    rw [abs_mul]
    have h2 := mul_le_mul hKb hn1 (abs_nonneg _) (by norm_num)
    linarith only [h2]
  have hpg : OnGrid ((K : ℝ) * ch) := by
    refine ⟨K * nCH, -42, ?_, by exact_mod_cast hKn, by norm_num⟩
    rw [hnCH]; push_cast
    rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
  have hpb : |(K : ℝ) * ch| ≤ 1100 := by
    rw [abs_mul, abs_of_nonneg hch0]
    have := mul_le_mul hKb hch1 hch0 (by norm_num); linarith only [this]
  have fp : Fin64 (lnKf th off * d64 P.wCH) :=
    mul_fin hkf fCH (by rw [hkv, vCH]; exact hpb.trans (by norm_num))
  have vp : val (lnKf th off * d64 P.wCH) = K * ch := by
    rw [mul_exact fp (by rw [hkv, vCH]; exact hpg), hkv, vCH]
  have hsg : OnGrid ((K : ℝ) * ch + lh) := by
    refine ⟨K * nCH + nl, -42, ?_, ?_, by norm_num⟩
    · rw [hnCH, hnl]; push_cast
      rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring
    · have hn2 : |(nl : ℝ)| ≤ 52 / 100 * 2 ^ 42 := by
        have : (nl : ℝ) = lh * 2 ^ 42 := by rw [hnl]; field_simp
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 42)]
        exact mul_le_mul_of_nonneg_right hlh (by norm_num)
      have : |((K * nCH + nl : ℤ) : ℝ)| < 2 ^ 53 := by
        push_cast
        have h1 := abs_add_le ((K : ℝ) * nCH) nl
        rw [abs_mul] at h1
        have h2 := mul_le_mul hKb hn1 (abs_nonneg _) (by norm_num)
        linarith only [h1, h2, hn2]
      exact_mod_cast this
  have hsb : |(K : ℝ) * ch + lh| ≤ 1101 := by
    have := abs_add_le ((K : ℝ) * ch) lh; linarith only [this, hpb, hlh]
  have fs : Fin64 (lnSN P th off) := by
    unfold lnSN; rw [eLh]
    exact add_fin fp fLh (by rw [vp, vLh]; exact hsb.trans (by norm_num))
  have vs : val (lnSN P th off) = K * ch + lh := by
    have fs' := fs
    unfold lnSN at fs' ⊢; rw [eLh] at fs' ⊢
    rw [add_exact fs' (by rw [vp, vLh]; exact hsg), vp, vLh]
  -- `w* = z·R - 1`
  have hwsb : |z * r - 1| ≤ 1 / 54 := by
    by_cases hr1 : r = 1
    · have := (hone hr1).2.2 z hzlo hzhi
      rw [show (r : ℝ) = 1 by rw [hr1]; norm_num, mul_one]
      exact abs_le.2 ⟨by linarith only [this.1], this.2⟩
    · exact ((hother hr1 z hzlo hzhi).1).trans (by norm_num)
  refine ⟨q, z, r, lh, ll, hkk', hq1024, hq3, hz7, hz141, hzx, by rw [eZ]; exact fZ,
    by rw [eZ]; exact vZ, hr0, hr15, hlh, hll, hlam, by rw [eR]; exact fR, by rw [eR]; exact vR,
    by rw [eLl]; exact fLl, by rw [eLl]; exact vLl, hkf, hkv, hKb, fs, vs, hwsb,
    fun hr1 => ?_, fun hr1 => ?_⟩
  · have hq : r = 1 := by exact_mod_cast hr1
    have := (hone hq).2.2 z hzlo hzhi
    rw [hr1, mul_one]
    exact ⟨by rw [(hone hq).1]; simp, by rw [(hone hq).2.1]; simp, this.1, this.2⟩
  · have hq : r ≠ 1 := fun h => hr1 (by rw [h]; simp)
    exact ⟨(hother hq z hzlo hzhi).1, (hother hq z hzlo hzhi).2⟩

/-- **Away from `1`**, as `Mathri.Asinh.ln_far` with `w` within `2u` of `w*`. -/
theorem ln_farN {K : ℤ} {z ws w : ℝ} (hz0 : 0 < z) (hlzb : |Real.log z| ≤ 43 / 100)
    (hwb : |w| ≤ 1 / 54) (hwsb : |ws| ≤ 1 / 54) (ew : |w - ws| ≤ 2 / 2 ^ 53)
    (hfar : K = 0 → |ws| ≤ 1 / 256 ∧ (z ≤ 1 - 1 / 70 ∨ 1 + 1 / 70 ≤ z)) :
    1 / 71 ≤ |(K : ℝ) * Real.log 2 + Real.log z| ∧
      26 / 100 * |(K : ℝ)| ≤ |(K : ℝ) * Real.log 2 + Real.log z| ∧
      |w| ≤ 28 / 100 * |(K : ℝ) * Real.log 2 + Real.log z| ∧
      |ws| ≤ 28 / 100 * |(K : ℝ) * Real.log 2 + Real.log z| := by
  have hl2 := Real.log_two_gt_d9
  set G := |(K : ℝ) * Real.log 2 + Real.log z| with hGd
  by_cases hk0 : K = 0
  · have hk0' : (K : ℝ) = 0 := by rw [hk0]; norm_num
    obtain ⟨hws256, hfar⟩ := hfar hk0
    have hGz : G = |Real.log z| := by rw [hGd, hk0', zero_mul, zero_add]
    have h71 := abs_log_far hz0 hfar
    have hw255 : |w| ≤ 1 / 255 := by
      have := abs_sub_abs_le_abs_sub w ws
      linarith only [this, ew, hws256]
    rw [hGz, hk0', abs_zero]
    exact ⟨h71, by linarith only [h71], by linarith only [hw255, h71],
      by linarith only [hws256, h71]⟩
  · have hk1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h := abs_sub_abs_le_abs_sub ((K : ℝ) * Real.log 2) (-Real.log z)
    rw [abs_neg, sub_neg_eq_add, abs_mul,
      abs_of_pos (by linarith only [hl2] : (0 : ℝ) < Real.log 2), ← hGd] at h
    have := mul_le_mul_of_nonneg_left hl2.le (abs_nonneg (K : ℝ))
    exact ⟨by linarith only [h, this, hk1, hlzb], by linarith only [h, this, hk1, hlzb],
      by linarith only [h, this, hk1, hlzb, hwb], by linarith only [h, this, hk1, hlzb, hwsb]⟩

end Mathri.Asinh
