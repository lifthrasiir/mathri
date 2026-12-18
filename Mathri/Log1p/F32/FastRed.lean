/-
Shared division-free reduction of the binary32 `log1p` kernels (`p0` and `cr`) in any rounding mode:
for a binary32 `x` with `-1 < x` and `2^-25 ≤ |x|`,

    z  = 1 + (double)x                        (exact for x < 2^52; within 2^-52 rel for x ≥ 2^52)
    uz = bits(z),  ur = uz + 2^44
    e  = (ur >> 52) - 1023,   j = (ur >> 45) & 127
    m  = ofBits((uz + 1023·2^52) - (ur & 0xfff0000000000000))   (z = 2^e·m,  m ∈ [1-1/512, 2-1/256))
    tj = ofBits(0x3ff0000000000000 | (ur & 0x000fe00000000000)) (= 1 + j/128)
    r  = (m - tj)·IT[j]                       (m - tj exact by Sterbenz; |r - ρ| ≤ 2·2^-52·|ρ|)
    kd = cvt64(ur >> 52) - 1023               (= e, exact)

With `e = 0, j = 0`, `m - tj = x` and `r = x` are exact, and `A = kd·L2H + LH[j] = 0`,
`a2 = kd·L2L + LL[j] = 0`. Otherwise `|log(z)| ≥ 1/257`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.RedM
public import Mathri.Asinh.F32.CR.CellPoly.Tab
public import Mathri.Log1p.F32.Arg
import Mathri.F32.Grid
import Mathri.F64.Bits
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.Log1p.Real

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Asinh Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Constants for the bit-field split of `z = 1 + (double)x`. -/
def wHalfStep : BitVec 64 := 0x0000100000000000#64
def wExpMask  : BitVec 64 := 0xfff0000000000000#64
def wIdxMask  : BitVec 64 := 0x000fe00000000000#64
def wBias64   : BitVec 64 := 0x3ff0000000000000#64

/-! ## Lean model of the reduction -/

section
variable (m : Mode)

noncomputable def lpZ (x : Binary32) : Binary64 :=
  add64M m (f64w wOne64) (extM m x)

noncomputable def lpUz (x : Binary32) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lpZ m x))

noncomputable def lpUr (uz : BitVec 64) : BitVec 64 :=
  uz + wHalfStep

noncomputable def lpM (uz ur : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((uz + wBias64) - (ur &&& wExpMask)).toNat

noncomputable def lpTj (ur : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (wBias64 ||| (ur &&& wIdxMask)).toNat

noncomputable def lpKd (ur : BitVec 64) : Binary64 :=
  sub64M m (cvt64M m (ur >>> 52)) (f64w w1023)

noncomputable def lpRed (W : CPWords) (uz ur : BitVec 64) : Binary64 :=
  mul64M m (sub64M m (lpM uz ur) (lpTj ur)) (cpTab W.IT ur)

end

/-! ## Step 1: `z = 1 + (double)x` -/

/-- For binary32 `x` with `-1 < x < 2^52` and `2^-25 ≤ |x|`, `1 + x` lies on the binary64 grid. -/
private theorem one_add_onGrid {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (hlt : F32.val x < 2 ^ 52) :
    OnGrid (1 + F32.val x) := by
  have hg := F32.onGrid_val hx
  by_cases hA : |F32.val x| < 2 ^ 4
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-25) (by
      rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; exact ht)
    have h48 : (1 : ℝ) + F32.val x = (((2 ^ 48 + n : ℤ) : ℝ)) * (2 : ℝ) ^ (-48 : ℤ) := by
      rw [hn]; push_cast; norm_num; ring
    have hbd : |(1 : ℝ) + F32.val x| < 17 := by
      have := abs_lt.1 hA; rw [abs_lt]; constructor <;> linarith only [h1, this.2]
    have hn_lt : |(2 ^ 48 + n : ℤ)| < 2 ^ 53 := by
      have hreal : |((2 ^ 48 + n : ℤ) : ℝ)| < (2 ^ 53 : ℝ) := by
        have hpos : (0 : ℝ) < 2 ^ (-48 : ℤ) := by positivity
        rw [h48, abs_mul, abs_of_pos hpos] at hbd
        have : (17 : ℝ) < 2 ^ 53 * 2 ^ (-48 : ℤ) := by norm_num
        nlinarith only [hbd, this, hpos]
      rw [← Int.cast_abs] at hreal; exact_mod_cast hreal
    rw [h48]
    exact onGrid_of_int (2 ^ 48 + n) (-48) hn_lt (by norm_num)
  · push Not at hA
    by_cases hB : |F32.val x| < 2 ^ 28
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le hg 4 (by
        rw [show (2 : ℝ) ^ (4 : ℤ) = 2 ^ 4 by norm_num]; exact hA)
      have h19 : (1 : ℝ) + F32.val x = (((2 ^ 19 + n : ℤ) : ℝ)) * (2 : ℝ) ^ (-19 : ℤ) := by
        rw [hn]; push_cast; norm_num; ring
      have hbd : |(1 : ℝ) + F32.val x| < 2 ^ 29 := by
        have := abs_le.1 hB.le; rw [abs_lt]; constructor <;> linarith only [h1, this.2]
      have hn_lt : |(2 ^ 19 + n : ℤ)| < 2 ^ 53 := by
        have hreal : |((2 ^ 19 + n : ℤ) : ℝ)| < (2 ^ 53 : ℝ) := by
          have hpos : (0 : ℝ) < 2 ^ (-19 : ℤ) := by positivity
          rw [h19, abs_mul, abs_of_pos hpos] at hbd
          have : (2 : ℝ) ^ 29 < 2 ^ 53 * 2 ^ (-19 : ℤ) := by norm_num
          nlinarith only [hbd, this, hpos]
        rw [← Int.cast_abs] at hreal; exact_mod_cast hreal
      rw [h19]
      exact onGrid_of_int (2 ^ 19 + n) (-19) hn_lt (by norm_num)
    · push Not at hB
      obtain ⟨n, hn⟩ := F32.exists_int_of_le hg 28 (by
        rw [show (2 : ℝ) ^ (28 : ℤ) = 2 ^ 28 by norm_num]; exact hB)
      have h0 : (1 : ℝ) + F32.val x = (((1 + n * 32 : ℤ) : ℝ)) * (2 : ℝ) ^ (0 : ℤ) := by
        rw [hn]; push_cast; norm_num
      have hbd : |(1 : ℝ) + F32.val x| < 2 ^ 53 := by
        rw [abs_lt]; constructor <;> linarith only [h1, hlt]
      have hn_lt : |(1 + n * 32 : ℤ)| < 2 ^ 53 := by
        have hreal : |((1 + n * 32 : ℤ) : ℝ)| < (2 ^ 53 : ℝ) := by
          rw [h0, zpow_zero, mul_one] at hbd; exact hbd
        rw [← Int.cast_abs] at hreal; exact_mod_cast hreal
      rw [h0]
      exact onGrid_of_int (1 + n * 32) 0 hn_lt (by norm_num)

/-- `|log(b) - log(a)| ≤ 2 * |b - a| / a` when `|b - a| ≤ a / 4` and `0 < a`. -/
private theorem log_rel_err {a b : ℝ} (ha : 0 < a) (hd : |b - a| ≤ a / 4) :
    |Real.log b - Real.log a| ≤ 2 * |b - a| / a := by
  have hba : 0 < b := by have := (abs_le.1 hd).1; linarith only [this, ha]
  set δ := (b - a) / a
  have hδ : |δ| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]; linarith only [hd]
  have h1 : b / a = 1 + δ := by rw [show δ = (b - a) / a from rfl]; field_simp; ring
  have hsub : Real.log b - Real.log a = Real.log (1 + δ) := by
    rw [← Real.log_div hba.ne' ha.ne', h1]
  rw [hsub]
  have hser := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith only [hδ]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at hser
  have h2 : |Real.log (1 + δ) - δ| ≤ |δ| ^ 2 / (1 - |δ|) := by
    rwa [show -δ + Real.log (1 + δ) = Real.log (1 + δ) - δ by ring] at hser
  have h3 : |Real.log (1 + δ)| ≤ |δ| + |δ| ^ 2 / (1 - |δ|) := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ; linarith only [this, h2]
  have h4 : |δ| ^ 2 / (1 - |δ|) ≤ |δ| := by
    rw [div_le_iff₀ (by linarith only [hδ])]
    have hδ0 := abs_nonneg δ
    nlinarith only [hδ, hδ0]
  have h5 : |δ| = |b - a| / a := by rw [show δ = (b - a) / a from rfl, abs_div, abs_of_pos ha]
  have h6 : 2 * |δ| = 2 * |b - a| / a := by rw [h5]; ring
  linarith only [h3, h4, h6]

/-- **`z = 1 + (double)x` in any mode**: finite, in `[2^-24, 2^129)`, exact for `x < 2^52`,
and `log(z)` is within `2^-56·|log(1 + x)|` of `log(1 + x)`. -/
theorem lpZ_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) :
    Fin64 (lpZ m x) ∧ 1 / 2 ^ 24 ≤ val (lpZ m x) ∧ val (lpZ m x) < 2 ^ 129 ∧
      (F32.val x < 2 ^ 52 → val (lpZ m x) = 1 + F32.val x) ∧
      |Real.log (val (lpZ m x)) - Real.log (1 + F32.val x)| ≤
        |Real.log (1 + F32.val x)| / 2 ^ 56 := by
  obtain ⟨f1, v1⟩ := wOne64_spec
  obtain ⟨fX, vX⟩ := extM_spec m hx
  have hg := gt_neg_one hx h1
  have hm := F32.abs_val_le_max hx
  have hM : F32.maxR ≤ 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  have hxhi : F32.val x ≤ 2 ^ 128 := le_trans (le_abs_self _) (hm.trans hM)
  have h1x : 1 / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [hg]
  have hsum : |val (f64w wOne64) + val (extM m x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [v1, vX, abs_of_pos (by linarith only [h1x])]
    have : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [hxhi, this]
  obtain ⟨fz, vz⟩ := addM_spec m f1 fX hsum
  rw [v1, vX] at vz
  have hgLo : OnGrid (1 / 2 ^ 24) := onGrid_pow 24 (by norm_num)
  have hgHi : OnGrid ((2 : ℝ) ^ 128 + 2 ^ 77) := by
    have := onGrid_of_int (2 ^ 51 + 1) 77 (by norm_num) (by norm_num)
    convert this using 1; norm_num
  obtain ⟨bz1, bz2⟩ := roundAtM_between m hgLo hgHi (z := 1 + F32.val x) h1x
    (by linarith only [hxhi])
  have hlo : 1 / 2 ^ 24 ≤ val (lpZ m x) := by unfold lpZ; rw [vz]; exact bz1
  have hhi : val (lpZ m x) < 2 ^ 129 := by
    unfold lpZ; rw [vz]; exact lt_of_le_of_lt bz2 (by norm_num)
  have hex : F32.val x < 2 ^ 52 → val (lpZ m x) = 1 + F32.val x := fun hlt => by
    unfold lpZ; rw [vz, roundAtM_of_onGrid m (one_add_onGrid hx h1 ht hlt)]
  refine ⟨fz, hlo, hhi, hex, ?_⟩
  by_cases hlt : F32.val x < 2 ^ 52
  · rw [hex hlt, sub_self, abs_zero]; positivity
  · push Not at hlt
    have herr' : |val (lpZ m x) - (1 + F32.val x)| ≤ (1 + F32.val x) * (1001 / 1000 / 2 ^ 52) := by
      have h := roundAtM_err m (1 + F32.val x)
      have hu' : 2 * F64.u = 1 / 2 ^ 52 := by norm_num
      have hη' : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
      have habs : |1 + F32.val x| = 1 + F32.val x := abs_of_pos (by linarith only [h1x])
      rw [habs, hu', ← vz] at h
      change |val (lpZ m x) - (1 + F32.val x)| ≤ 1 / 2 ^ 52 * (1 + F32.val x) + 2 * η at h
      linarith only [h, hη', hlt]
    have hlr := log_rel_err (a := 1 + F32.val x) (b := val (lpZ m x))
      (by linarith only [h1x]) (by linarith only [herr', h1x])
    have hlr' : |Real.log (val (lpZ m x)) - Real.log (1 + F32.val x)| ≤ 2002 / 1000 / 2 ^ 52 := by
      refine hlr.trans ?_
      rw [div_le_iff₀ (by linarith only [h1x])]; linarith only [herr']
    have hlog : 36 ≤ |Real.log (1 + F32.val x)| := by
      have hl2 : (693 / 1000 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h52 : (2 : ℝ) ^ 52 ≤ 1 + F32.val x := by linarith only [hlt]
      have hle : Real.log ((2 : ℝ) ^ 52) ≤ Real.log (1 + F32.val x) :=
        Real.log_le_log (by positivity) h52
      rw [Real.log_pow] at hle
      have hpos : 36 ≤ Real.log (1 + F32.val x) := by push_cast at hle; linarith only [hl2, hle]
      exact hpos.trans (le_abs_self _)
    -- `2002 / 1000 / 2^52 ≤ 36 / 2^56` (since `2.002 * 16 = 32.032 ≤ 36`)
    have hc : (2002 / 1000 / 2 ^ 52 : ℝ) ≤ 36 / 2 ^ 56 := by norm_num
    linarith only [hlr', hlog, hc]

/-! ## Step 2: Bit-field split of `z ∈ [2^-24, 2^129)` -/

private theorem and_expMask (w : ℕ) (hw : w < 2 ^ 63) :
    w &&& 0xfff0000000000000 = w / 2 ^ 52 * 2 ^ 52 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (0xfff0000000000000 : ℕ) = 2 ^ 52 * (2 ^ 12 - 1) by norm_num,
    Nat.mul_comm (w / 2 ^ 52), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h1 : 52 ≤ i
  · by_cases h2 : i < 64
    · simp [h1, show i - 52 < 12 by omega]
    · have : w.testBit i = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, this, show ¬ i - 52 < 12 by omega]
  · simp [h1]

private theorem and_idxMask (w : ℕ) :
    w &&& 0x000fe00000000000 = (w / 2 ^ 45 % 128) * 2 ^ 45 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, show (0x000fe00000000000 : ℕ) = 2 ^ 45 * (2 ^ 7 - 1) by norm_num,
    Nat.mul_comm (w / 2 ^ 45 % 128), Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, show (128 : ℕ) = 2 ^ 7 by norm_num, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h1 : 45 ≤ i
  · by_cases h2 : i - 45 < 7
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

private theorem or_bias_idx (j : ℕ) (hj : j < 128) :
    (0x3ff0000000000000 : ℕ) ||| (j * 2 ^ 45) = 1023 * 2 ^ 52 + j * 2 ^ 45 := by
  have h1 : (0x3ff0000000000000 : ℕ) = 2 ^ 52 * 1023 := by norm_num
  have h2 : 1023 * 2 ^ 52 + j * 2 ^ 45 = 2 ^ 45 * (1023 * 128 + j) := by ring
  rw [h1, h2, Nat.mul_comm j (2 ^ 45)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul]
  by_cases h45 : 45 ≤ i
  · by_cases h52 : 52 ≤ i
    · rw [show i - 45 = (i - 52) + 7 by omega, Nat.testBit_add, Nat.testBit_add,
        show j / 2 ^ 7 = 0 by omega, show (1023 * 128 + j) / 2 ^ 7 = 1023 by omega]
      simp [h45, h52]
    · simp only [h45, h52]
      have hlt : i - 45 < 7 := by omega
      have hmod := Nat.testBit_mod_two_pow (1023 * 128 + j) 7 (i - 45)
      rw [show 2 ^ 7 = 128 by norm_num, show (1023 * 128 + j) % 128 = j by omega] at hmod
      simpa [hlt] using hmod
  · have h52 : ¬ 52 ≤ i := by omega
    simp [h45, h52]

/-- Normal binary64 word decomposition for `z ∈ [2^-24, 2^129)`. -/
private theorem lp_word {z : Binary64} (fz : Fin64 z) (hlo : 1 / 2 ^ 24 ≤ val z)
    (hhi : val z < 2 ^ 129) :
    let w := ExecFloat.Binary.toNatBits z
    let E := w / 2 ^ 52
    let F := w % 2 ^ 52
    999 ≤ E ∧ E ≤ 1151 ∧ w = E * 2 ^ 52 + F ∧
      val z = ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  set w := ExecFloat.Binary.toNatBits z with hwd
  have hw : w < 2 ^ 64 := toNatBits_lt64 z
  have hE0 : w / 2 ^ 52 % 2048 ≠ 0 := by
    intro he
    have hs := val_of_word_sub z he
    rw [← hwd] at hs
    have hf : ((w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 52 := by exact_mod_cast Nat.mod_lt _ (by norm_num)
    have : |val z| < 1 / 2 ^ 24 := by
      rw [hs, abs_mul, abs_mul, abs_of_pos (two_zpow_pos _)]
      have hsg : |(if w / 2 ^ 63 = 1 then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
      rw [hsg, one_mul, abs_of_nonneg (by positivity)]
      calc ((w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) ≤ 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
            mul_le_mul_of_nonneg_right hf.le (two_zpow_pos _).le
        _ < 1 / 2 ^ 24 := by norm_num
    rw [abs_lt] at this; linarith only [this.2, hlo]
  have hv := val_of_word z fz hE0
  rw [← hwd] at hv
  have hpos : 0 < ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((w / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by positivity
  have hs : w / 2 ^ 63 ≠ 1 := by
    intro hs; simp only [hs, ↓reduceIte] at hv; linarith only [hv, hpos, hlo]
  simp only [hs, ↓reduceIte, one_mul] at hv
  have hw63 : w < 2 ^ 63 := by omega
  have hEe : w / 2 ^ 52 % 2048 = w / 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  rw [hEe] at hv
  set E := w / 2 ^ 52
  have hF : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num)
    exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53)
  have hF0 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 ^ 52 ≤ 2 ^ 52 + w % 2 ^ 52)
  have hE1 : 999 ≤ E := by
    by_contra hc
    have : (2 : ℝ) ^ ((E : ℤ) - 1075) ≤ 2 ^ (-77 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : val z < 1 / 2 ^ 24 := by
      rw [hv]
      calc _ ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (-77 : ℤ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ < 2 ^ 53 * 2 ^ (-77 : ℤ) := mul_lt_mul_of_pos_right hF (two_zpow_pos _)
        _ = 1 / 2 ^ 24 := by norm_num
    linarith only [this, hlo]
  have hE2 : E ≤ 1151 := by
    by_contra hc
    have : (2 : ℝ) ^ (77 : ℤ) ≤ 2 ^ ((E : ℤ) - 1075) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ 129 ≤ val z := by
      rw [hv]
      calc (2 : ℝ) ^ 129 = 2 ^ 52 * 2 ^ (77 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hF0 this (by positivity) (by positivity)
    linarith only [this, hhi]
  exact ⟨hE1, hE2, by omega, hv⟩

/-- Exact real value of a positive normal binary64 built from `(E, F)`. -/
private theorem ofNatBits_normal_val (E F : ℕ) (hE1 : 1 ≤ E) (hE2 : E < 2047) (hF : F < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + F) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + F) : Binary64) =
        ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  have hlt : E * 2 ^ 52 + F < 2 ^ 64 := by omega
  have hw : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + F) : Binary64) =
      E * 2 ^ 52 + F := ExecFloat.Binary.toNatBits_ofNatBits_of_lt (E * 2 ^ 52 + F) hlt
  set b : Binary64 := ExecFloat.Binary.ofNatBits (E * 2 ^ 52 + F)
  have hdiv : (E * 2 ^ 52 + F) / 2 ^ 52 = E := by omega
  have hmod : (E * 2 ^ 52 + F) % 2 ^ 52 = F := by omega
  have hs : (E * 2 ^ 52 + F) / 2 ^ 63 = 0 := by omega
  have hEne : ExecFloat.Binary.toNatBits b / 2 ^ 52 % 2048 ≠ 0 := by
    rw [hw, hdiv, Nat.mod_eq_of_lt (by omega)]; omega
  have fb : Fin64 b := fin_ofNatBits (E * 2 ^ 52 + F) hlt (by rw [hdiv, Nat.mod_eq_of_lt (by omega)]; omega)
  have vb := val_of_word b fb hEne
  rw [hw, hdiv, hmod, hs, Nat.mod_eq_of_lt (by omega)] at vb
  simp only [Nat.zero_ne_one, ↓reduceIte, one_mul] at vb
  exact ⟨fb, vb⟩

/-- `kd = cvt64(ur >>> 52) - 1023` equals `e` exactly for `eb ∈ [999, 1152]`. -/
private theorem lpKd_spec (m : Mode) {ur : BitVec 64} {eb : ℕ}
    (hsh : (ur >>> 52).toNat = eb) (hlo : 999 ≤ eb) (hhi : eb ≤ 1152) :
    Fin64 (lpKd m ur) ∧ val (lpKd m ur) = (eb : ℝ) - 1023 := by
  have hcvt0 := cvt64M_spec m (ur >>> 52)
  have hint : (ur >>> 52).toInt = (eb : ℤ) := by
    rw [BitVec.toInt_eq_toNat_cond, hsh, ite_eq_left_iff]; intro h; omega
  have hcvt : Fin64 (cvt64M m (ur >>> 52)) ∧ val (cvt64M m (ur >>> 52)) = (eb : ℝ) := by
    refine ⟨hcvt0.1, ?_⟩
    rw [hcvt0.2, hint]
    have hg : OnGrid ((eb : ℤ) : ℝ) := by
      have := onGrid_of_int (eb : ℤ) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
      rwa [zpow_zero, mul_one] at this
    rw [roundAtM_of_onGrid m hg]; norm_cast
  obtain ⟨f1023, v1023⟩ : Fin64 (f64w w1023) ∧ val (f64w w1023) = 1023 := by
    obtain ⟨f, v⟩ := of_decodes (w := w1023) (q := 1023) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hbd : |val (cvt64M m (ur >>> 52)) - val (f64w w1023)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hcvt.2, v1023]
    have h1 : (999 : ℝ) ≤ eb := by exact_mod_cast hlo
    have h2 : (eb : ℝ) ≤ 1152 := by exact_mod_cast hhi
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hg : OnGrid (val (cvt64M m (ur >>> 52)) - val (f64w w1023)) := by
    rw [hcvt.2, v1023]
    have := onGrid_of_int ((eb : ℤ) - 1023) 0 (by rw [abs_lt]; constructor <;> omega) (by norm_num)
    convert this using 1; push_cast; rw [zpow_zero, mul_one]
  obtain ⟨fk, vk⟩ := subM_exact m hcvt.1 f1023 hbd hg
  rw [hcvt.2, v1023] at vk
  exact ⟨fk, vk⟩

/-- **The bit-field split of `z ∈ [2^-24, 2^129)`**:
produces `e ∈ [-24, 129]` and `j < 128` with `z = 2^e · m`, `tj = 1 + j/128`,
`|m - tj| ≤ 1/256`, `m ∈ [1 - 1/512, 2 - 1/256)`. -/
theorem lpBits_spec {z : Binary64} (fz : Fin64 z) (hlo : 1 / 2 ^ 24 ≤ val z)
    (hhi : val z < 2 ^ 129) :
    let uz := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)
    let ur := lpUr uz
    ∃ (e : ℤ) (j : ℕ), -24 ≤ e ∧ e ≤ 129 ∧ j < 128 ∧
      (ur >>> 52).toNat = (e + 1023).toNat ∧
      (((ur >>> 45).setWidth 32 &&& 127#32 : BitVec 32)).toNat = j ∧
      Fin64 (lpM uz ur) ∧ Fin64 (lpTj ur) ∧
      val (lpTj ur) = 1 + (j : ℝ) / 128 ∧
      val z = (2 : ℝ) ^ e * val (lpM uz ur) ∧
      -(1 / 256 : ℝ) ≤ val (lpM uz ur) - val (lpTj ur) ∧
      val (lpM uz ur) - val (lpTj ur) ≤ 1 / 256 ∧
      (e ≠ 0 ∨ j ≠ 0 → 1 / 513 ≤ |Real.log (val z)|) := by
  intro uz ur
  obtain ⟨hE1, hE2, hwE, hvz⟩ := lp_word fz hlo hhi
  set w := ExecFloat.Binary.toNatBits z with hwd
  set E := w / 2 ^ 52
  set F := w % 2 ^ 52
  have hFlt : F < 2 ^ 52 := Nat.mod_lt w (by norm_num)
  have hw63 : w < 2 ^ 63 := by omega
  have huz : uz.toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hur : ur.toNat = w + 2 ^ 44 := by
    show (uz + wHalfStep).toNat = _
    rw [BitVec.toNat_add, huz, show wHalfStep.toNat = 2 ^ 44 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hur63 : ur.toNat < 2 ^ 63 := by omega
  -- Case split on whether `F + 2^44` carries into the exponent
  set Er := ur.toNat / 2 ^ 52
  set J := (ur.toNat / 2 ^ 45) % 128
  have hJlt : J < 128 := Nat.mod_lt _ (by norm_num)
  have hEr_rng : Er = E ∧ F < 2 ^ 52 - 2 ^ 44 ∨ Er = E + 1 ∧ 2 ^ 52 - 2 ^ 44 ≤ F ∧ J = 0 := by
    by_cases hc : F < 2 ^ 52 - 2 ^ 44
    · left; exact ⟨by omega, hc⟩
    · right
      have h1 : Er = E + 1 := by omega
      have h2 : ur.toNat / 2 ^ 45 = (E + 1) * 128 := by omega
      exact ⟨h1, by omega, by rw [show J = ur.toNat / 2 ^ 45 % 128 from rfl, h2]; omega⟩
  have hEr_lo : 999 ≤ Er := by rcases hEr_rng with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hEr_hi : Er ≤ 1152 := by rcases hEr_rng with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  set e : ℤ := (Er : ℤ) - 1023
  have he_lo : -24 ≤ e := by omega
  have he_hi : e ≤ 129 := by omega
  have hsh : (ur >>> 52).toNat = (e + 1023).toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change Er = (e + 1023).toNat; omega
  have hidx : (((ur >>> 45).setWidth 32 &&& 127#32 : BitVec 32)).toNat = J := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, show (127#32).toNat = 2 ^ 7 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
  -- `tj`
  have htw : (wBias64 ||| (ur &&& wIdxMask)).toNat = 1023 * 2 ^ 52 + J * 2 ^ 45 := by
    rw [BitVec.toNat_or, BitVec.toNat_and, show wBias64.toNat = 0x3ff0000000000000 from rfl,
      show wIdxMask.toNat = 0x000fe00000000000 from rfl, and_idxMask]
    exact or_bias_idx J hJlt
  obtain ⟨ftj, vtj⟩ := ofNatBits_normal_val 1023 (J * 2 ^ 45) (by norm_num) (by norm_num) (by omega)
  have ftj' : Fin64 (lpTj ur) := by unfold lpTj; rwa [htw]
  have vtj' : val (lpTj ur) = 1 + (J : ℝ) / 128 := by
    unfold lpTj; rw [htw, vtj]; push_cast; norm_num; ring
  -- `m`: exponent is `Em = 1023 + E - Er` (either `1023` or `1022`), fraction is `F`
  set Em := 1023 + E - Er
  have hEm_val : (Em = 1023 ∧ Er = E ∧ F < 2 ^ 52 - 2 ^ 44) ∨
      (Em = 1022 ∧ Er = E + 1 ∧ 2 ^ 52 - 2 ^ 44 ≤ F ∧ J = 0) := by
    rcases hEr_rng with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left; exact ⟨by omega, h1, h2⟩
    · right; exact ⟨by omega, h1, h2, h3⟩
  have hmw : ((uz + wBias64) - (ur &&& wExpMask)).toNat = Em * 2 ^ 52 + F := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_and, huz,
      show wBias64.toNat = 1023 * 2 ^ 52 from rfl,
      show wExpMask.toNat = 0xfff0000000000000 from rfl, and_expMask ur.toNat hur63]
    have h1 : (w + 1023 * 2 ^ 52) % 2 ^ 64 = w + 1023 * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have hge : Er * 2 ^ 52 ≤ w + 1023 * 2 ^ 52 := by
      rcases hEm_val with ⟨_, h, _⟩ | ⟨_, h, _, _⟩ <;> omega
    have hsub : (2 ^ 64 - Er * 2 ^ 52 + (w + 1023 * 2 ^ 52)) % 2 ^ 64 =
        w + 1023 * 2 ^ 52 - Er * 2 ^ 52 := by
      have : 2 ^ 64 - Er * 2 ^ 52 + (w + 1023 * 2 ^ 52) =
          (w + 1023 * 2 ^ 52 - Er * 2 ^ 52) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub]
    rcases hEm_val with ⟨h1', h2', _⟩ | ⟨h1', h2', _, _⟩ <;> omega
  obtain ⟨fm, vm⟩ := ofNatBits_normal_val Em F (by rcases hEm_val with ⟨h, _⟩ | ⟨h, _⟩ <;> omega)
    (by rcases hEm_val with ⟨h, _⟩ | ⟨h, _⟩ <;> omega) hFlt
  have fm' : Fin64 (lpM uz ur) := by unfold lpM; rwa [hmw]
  have vm' : val (lpM uz ur) = ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((Em : ℤ) - 1075) := by
    unfold lpM; rw [hmw, vm]
  -- `val z = 2^e * val m`
  have hvzm : val z = (2 : ℝ) ^ e * val (lpM uz ur) := by
    have hexp : (E : ℤ) - 1075 = e + ((Em : ℤ) - 1075) := by
      rcases hEm_val with ⟨h1', h2', _⟩ | ⟨h1', h2', _, _⟩ <;> omega
    rw [hvz, vm', mul_left_comm, ← zpow_add₀ (by norm_num), hexp]
  -- `|val m - val tj| ≤ 1/256`
  have hdiff : -(1 / 256 : ℝ) ≤ val (lpM uz ur) - val (lpTj ur) ∧
      val (lpM uz ur) - val (lpTj ur) ≤ 1 / 256 := by
    rw [vm', vtj']
    rcases hEm_val with ⟨hEm1, hEr1, hFhi⟩ | ⟨hEm1, hEr1, hFlo, hJ0⟩
    · rw [hEm1]
      have h1 : (J : ℕ) * 2 ^ 45 ≤ F + 2 ^ 44 := by
        have : ur.toNat % 2 ^ 52 = F + 2 ^ 44 := by omega
        have : J = (F + 2 ^ 44) / 2 ^ 45 := by omega
        omega
      have h2 : F + 2 ^ 44 < (J + 1) * 2 ^ 45 := by
        have : J = (F + 2 ^ 44) / 2 ^ 45 := by omega
        omega
      have h1r : ((J : ℝ)) * 2 ^ 45 ≤ (F : ℝ) + 2 ^ 44 := by exact_mod_cast h1
      have h2r : (F : ℝ) + 2 ^ 44 < ((J : ℝ) + 1) * 2 ^ 45 := by exact_mod_cast h2
      have hpow : (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 := by norm_num
      push_cast; rw [hpow]
      constructor <;> linarith only [h1r, h2r]
    · rw [hEm1, hJ0]
      have hFlo' : (2 ^ 52 - 2 ^ 44 : ℝ) ≤ (F : ℝ) := by
        have : (2 ^ 52 - 2 ^ 44 : ℕ) ≤ F := hFlo
        have h' : ((2 ^ 52 - 2 ^ 44 : ℕ) : ℝ) ≤ F := by exact_mod_cast this
        norm_num at h' ⊢; exact h'
      have hFlt' : (F : ℝ) < 2 ^ 52 := by exact_mod_cast hFlt
      have hpow : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      push_cast; rw [hpow]
      constructor <;> linarith only [hFlo', hFlt']
  -- `(e ≠ 0 ∨ j ≠ 0) → 1/513 ≤ |log(val z)|`
  have hsep : e ≠ 0 ∨ J ≠ 0 → 1 / 513 ≤ |Real.log (val z)| := by
    intro hne
    have hzp : 0 < val z := lt_of_lt_of_le (by norm_num) hlo
    have hj0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hj127 : (J : ℝ) ≤ 127 := by exact_mod_cast (show J ≤ 127 by omega)
    have hmlo : 1 - 1 / 256 ≤ val (lpM uz ur) := by linarith only [hdiff.1, vtj', hj0]
    have hmhi : val (lpM uz ur) ≤ 2 := by linarith only [hdiff.2, vtj', hj127]
    rcases lt_trichotomy e 0 with hneg | hzero | hpos
    · -- `e ≤ -1`: `val z ≤ 1 - 1/512`, so `log(val z) ≤ val z - 1 ≤ -1/512`
      have hzle : val z ≤ 1 - 1 / 512 := by
        rcases eq_or_lt_of_le (show e ≤ -1 by omega) with he1 | he2
        · -- `e = -1`, so `Er = 1022`
          rcases hEm_val with ⟨hEm1, hEr1, hFhi⟩ | ⟨hEm1, hEr1, _, hJ0⟩
          · have hEeq : E = 1022 := by omega
            rw [hvz, hEeq]
            have hFhi' : (F : ℝ) ≤ 2 ^ 52 - 2 ^ 44 := by
              have : F ≤ 2 ^ 52 - 2 ^ 44 := by omega
              have h' : (F : ℝ) ≤ ((2 ^ 52 - 2 ^ 44 : ℕ) : ℝ) := by exact_mod_cast this
              norm_num at h' ⊢; exact h'
            have hpow : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
            push_cast; rw [hpow]; linarith only [hFhi']
          · have hmlt : val (lpM uz ur) ≤ 1 + 1 / 256 := by rw [vtj', hJ0] at hdiff; norm_num at hdiff; linarith only [hdiff.2]
            have : (2 : ℝ) ^ e = 1 / 2 := by rw [he1]; norm_num
            rw [hvzm, this]; linarith only [hmlt]
        · have h2e : (2 : ℝ) ^ e ≤ 1 / 4 := by
            calc (2 : ℝ) ^ e ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
              _ = 1 / 4 := by norm_num
          have hm0 : 0 ≤ val (lpM uz ur) := by linarith only [hmlo]
          rw [hvzm]; nlinarith only [h2e, hmhi, hm0]
      have hlog := Real.log_le_sub_one_of_pos hzp
      have hln : Real.log (val z) ≤ -(1 / 513) := by linarith only [hlog, hzle]
      rw [abs_of_nonpos (by linarith only [hln])]; linarith only [hln]
    · -- `e = 0`, so `J ≥ 1`
      have hJ1 : 1 ≤ J := by rcases hne with h | h; exact absurd hzero h; omega
      have hJ1r : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
      have hzge : 1 + 1 / 256 ≤ val z := by
        rw [hvzm, hzero, zpow_zero, one_mul]; linarith only [hdiff.1, vtj', hJ1r]
      have hlog := Real.one_sub_inv_le_log_of_pos hzp
      have hinv : (val z)⁻¹ ≤ (1 + 1 / 256 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hzge
      have hlp : 1 / 513 ≤ Real.log (val z) := by norm_num at hinv; linarith only [hlog, hinv]
      exact hlp.trans (le_abs_self _)
    · -- `e ≥ 1`: `val z ≥ 2 * (1 - 1/256) ≥ 1 + 1/256`
      have h2e : (2 : ℝ) ≤ 2 ^ e := by
        calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
          _ ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hzge : 1 + 1 / 256 ≤ val z := by rw [hvzm]; nlinarith only [h2e, hmlo]
      have hlog := Real.one_sub_inv_le_log_of_pos hzp
      have hinv : (val z)⁻¹ ≤ (1 + 1 / 256 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hzge
      have hlp : 1 / 513 ≤ Real.log (val z) := by norm_num at hinv; linarith only [hlog, hinv]
      exact hlp.trans (le_abs_self _)
  exact ⟨e, J, he_lo, he_hi, hJlt, hsh, hidx, fm', ftj', vtj', hvzm, hdiff.1, hdiff.2, hsep⟩

/-! ## Step 3: `r = (m - tj) * IT[j]` and exact `A = kd * L2H + LH[j]` -/

/-- **The shared division-free reduction in any mode.** -/
theorem lpFastRed_spec (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {z : Binary64} (fz : Fin64 z)
    (hlo : 1 / 2 ^ 24 ≤ val z) (hhi : val z < 2 ^ 129) :
    let uz := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)
    let ur := lpUr uz
    ∃ (e : ℤ) (j : ℕ) (ρ : ℝ), -24 ≤ e ∧ e ≤ 129 ∧ j < 128 ∧
      Fin64 (lpKd m ur) ∧ val (lpKd m ur) = (e : ℝ) ∧
      cpTab W.LH ur = ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat ∧
      cpTab W.LL ur = ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat ∧
      val z = (2 : ℝ) ^ e * (1 + (j : ℝ) / 128) * (1 + ρ) ∧
      |ρ| ≤ 1 / 256 ∧
      (e = 0 ∧ j = 0 → val (lpRed m W uz ur) = ρ) ∧
      Fin64 (lpRed m W uz ur) ∧
      |val (lpRed m W uz ur) - ρ| ≤ 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 ∧
      (e ≠ 0 ∨ j ≠ 0 → 1 / 513 ≤ |Real.log (val z)|) := by
  intro uz ur
  obtain ⟨e, j, he1, he2, hj, hsh, hidx, fm, ftj, vtj, hvzm, hd1, hd2, hsep⟩ :=
    lpBits_spec fz hlo hhi
  have heb_lo : 999 ≤ (e + 1023).toNat := by omega
  have heb_hi : (e + 1023).toNat ≤ 1152 := by omega
  obtain ⟨fkd, vkd⟩ := lpKd_spec m hsh heb_lo heb_hi
  have vkd' : val (lpKd m ur) = (e : ℝ) := by
    rw [vkd]
    have : (((e + 1023).toNat : ℤ) : ℝ) = (e : ℝ) + 1023 := by
      have h : ((e + 1023).toNat : ℤ) = e + 1023 := Int.toNat_of_nonneg (by omega)
      rw [h]; push_cast; ring
    push_cast at this ⊢; linarith only [this]
  have eIT : cpTab W.IT ur = _ := cpTab_eq hF.lenIT hidx hj
  have eLH : cpTab W.LH ur = _ := cpTab_eq hF.lenLH hidx hj
  have eLL : cpTab W.LL ur = _ := cpTab_eq hF.lenLL hidx hj
  obtain ⟨fIT, -, -, E⟩ := hF.tab j hj
  -- `d = m - tj` is exact by Sterbenz
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj127 : (j : ℝ) ≤ 127 := by exact_mod_cast (show j ≤ 127 by omega)
  have htj1 : 1 ≤ val (lpTj ur) := by rw [vtj]; linarith only [hj0]
  have htj2 : val (lpTj ur) < 2 := by rw [vtj]; linarith only [hj127]
  have hst1 : val (lpM uz ur) ≤ 2 * val (lpTj ur) := by linarith only [hd2, htj1]
  have hst2 : val (lpTj ur) ≤ 2 * val (lpM uz ur) := by linarith only [hd1, htj1]
  have hdg : OnGrid (val (lpM uz ur) - val (lpTj ur)) := by
    have := sterbenz (onGrid_val fm) (onGrid_val ftj) hst1 hst2
    rw [← this]; exact onGrid_roundAt _
  have hdb : |val (lpM uz ur) - val (lpTj ur)| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_le]; constructor <;> linarith only [hd1, hd2]
  obtain ⟨fd, vd⟩ := subM_exact m fm ftj hdb hdg
  -- `ρ = (m - tj) / tj`
  set tjR : ℝ := 1 + (j : ℝ) / 128
  have htjR : 1 ≤ tjR := by dsimp only [tjR]; linarith only [hj0]
  have htjR0 : 0 < tjR := by linarith only [htjR]
  set ρ : ℝ := (val (lpM uz ur) - tjR) / tjR
  have hρ_eq : val (lpM uz ur) = tjR * (1 + ρ) := by
    rw [show ρ = (val (lpM uz ur) - tjR) / tjR from rfl]; field_simp; ring
  have hvzρ : val z = (2 : ℝ) ^ e * tjR * (1 + ρ) := by rw [hvzm, hρ_eq]; ring
  have hρ_bd : |ρ| ≤ 1 / 256 := by
    rw [show ρ = (val (lpM uz ur) - tjR) / tjR from rfl, abs_div, abs_of_pos htjR0,
      div_le_iff₀ htjR0, ← vtj]
    have hda : |val (lpM uz ur) - val (lpTj ur)| ≤ 1 / 256 := abs_le.2 ⟨hd1, hd2⟩
    linarith only [hda, htj1, vtj]
  -- `r = d * IT[j]`
  set d := sub64M m (lpM uz ur) (lpTj ur)
  set itB : Binary64 := ExecFloat.Binary.ofNatBits (W.IT.getD j 0).toNat
  set it := val itB
  have hd_eq : val d = tjR * ρ := by rw [vd, vtj, hρ_eq]; ring
  have hdit : |val d * it - ρ| ≤ |ρ| / 2 ^ 53 := by
    have e1 : val d * it - ρ = (tjR * it - 1) * ρ := by rw [hd_eq]; ring
    rw [e1, abs_mul]
    calc |tjR * it - 1| * |ρ| ≤ (1 / 2 ^ 53) * |ρ| :=
          mul_le_mul_of_nonneg_right E.itE (abs_nonneg _)
      _ = |ρ| / 2 ^ 53 := by ring
  have hdit_abs : |val d * it| ≤ |ρ| + |ρ| / 2 ^ 53 := by
    have := abs_le_of_sub hdit; linarith only [this]
  obtain ⟨fr, er, -⟩ := mulS m fd fIT (S := |ρ| + |ρ| / 2 ^ 53) hdit_abs
    (by linarith only [hρ_bd, abs_nonneg ρ])
  have hdef : lpRed m W uz ur = mul64M m d itB := by unfold lpRed; rw [eIT]
  have hex0 : e = 0 ∧ j = 0 → val (lpRed m W uz ur) = ρ := by
    rintro ⟨he0, hj0'⟩
    obtain ⟨hit1, -, -⟩ := E.zero hj0'
    have htj0 : tjR = 1 := by simp [tjR, hj0']
    have hdv : val d * it = ρ := by rw [hd_eq, htj0, hit1]; ring
    have hmul : val (mul64M m d itB) = val d * it := by
      have hg : OnGrid (val d * it) := by
        have : val d * it = val d := by rw [hit1, mul_one]
        rw [this]; exact onGrid_val fd
      have hb : |val d * it| ≤ 2 ^ (1023 : ℤ) := by
        rw [hdv]; exact hρ_bd.trans (by norm_num)
      exact (mulM_exact m fd fIT hb hg).2
    rw [hdef, hmul, hdv]
  have hrer : |val (lpRed m W uz ur) - ρ| ≤ 16 / 10 * |ρ| / 2 ^ 52 + 1 / 2 ^ 1000 := by
    rw [hdef]
    have h1 := abs_sub_le (val (mul64M m d itB)) (val d * it) ρ
    have hρ0 := abs_nonneg ρ
    linarith only [h1, er, hdit, hρ0]
  exact ⟨e, j, ρ, he1, he2, hj, fkd, vkd', eLH, eLL, hvzρ, hρ_bd, hex0, hdef ▸ fr, hrer, hsep⟩

/-- `A = kd·L2H + LH[j]` is exact for signed `e ∈ [-24, 129]`. -/
theorem lp_A_signed (m : Mode) {kd h l : Binary64} {e : ℤ} (fkd : Fin64 kd) (vkd : val kd = e)
    (he1 : -24 ≤ e) (he2 : e ≤ 129)
    (fh : Fin64 h) (hh : ∃ n : ℤ, val h = n / 2 ^ 44) (hh1 : |val h| ≤ 1)
    (fl : Fin64 l) (hl : ∃ n : ℤ, val l = n / 2 ^ 44) (hl1 : |val l| ≤ 1) :
    Fin64 (add64M m (mul64M m kd h) l) ∧
      val (add64M m (mul64M m kd h) l) = (e : ℝ) * val h + val l := by
  obtain ⟨n2, h2n⟩ := hh
  obtain ⟨nl, hnl⟩ := hl
  have he_abs : |(e : ℝ)| ≤ 129 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  have he_absZ : |e| ≤ 129 := abs_le.2 ⟨by omega, he2⟩
  have int44 : ∀ {x : ℝ} {n : ℤ}, x = n / 2 ^ 44 → |x| ≤ 1 → |n| ≤ 2 ^ 44 := by
    intro x n hx hb
    have h1 : |(n : ℝ)| ≤ (2 ^ 44 : ℝ) := by
      rw [hx, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 44), div_le_one (by norm_num)] at hb
      exact hb
    rw [← Int.cast_abs] at h1; exact_mod_cast h1
  have hn2 := int44 h2n hh1
  have hnl' := int44 hnl hl1
  have hen : |e * n2| ≤ 129 * 2 ^ 44 := by
    rw [abs_mul]; push_cast at hn2
    nlinarith only [he_absZ, hn2, abs_nonneg e, abs_nonneg n2]
  have e1 : val kd * val h = ((e * n2 : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
    rw [vkd, h2n]; push_cast; ring
  obtain ⟨fm1, vm1⟩ := mulM_exact m fkd fh (by
      rw [vkd, abs_mul]
      calc |(e : ℝ)| * |val h| ≤ 129 * 1 := mul_le_mul he_abs hh1 (abs_nonneg _) (by norm_num)
        _ ≤ 2 ^ (1023 : ℤ) := by norm_num)
    (by rw [e1]; exact onGrid_of_int _ _ (by push_cast at hen ⊢; omega) (by norm_num))
  rw [vkd] at vm1
  have e2 : (e : ℝ) * val h + val l = ((e * n2 + nl : ℤ) : ℝ) * 2 ^ (-44 : ℤ) := by
    rw [h2n, hnl]; push_cast; ring
  obtain ⟨fA, vA⟩ := addE m fm1 fl (by
      rw [vm1]
      have h1 := abs_add_le ((e : ℝ) * val h) (val l)
      have h2 : |(e : ℝ) * val h| ≤ 129 * 1 := by
        rw [abs_mul]; exact mul_le_mul he_abs hh1 (abs_nonneg _) (by norm_num)
      linarith only [h1, h2, hl1])
    (by
      rw [vm1, e2]
      have := abs_add_le (e * n2) nl
      exact onGrid_of_int _ _ (by push_cast at hen hnl' ⊢; omega) (by norm_num))
  rw [vm1] at vA
  exact ⟨fA, vA⟩

/-- `a2 = kd·L2L + LL[j]` for signed `e ∈ [-24, 129]`: within `2^-87`, and `0` when `e = 0, l = 0`. -/
theorem lp_a2_signed (m : Mode) {kd h l : Binary64} {e : ℤ} (fkd : Fin64 kd) (vkd : val kd = e)
    (he1 : -24 ≤ e) (he2 : e ≤ 129)
    (fh : Fin64 h) (hh1 : |val h| ≤ 1 / 2 ^ 44) (fl : Fin64 l) (hl1 : |val l| ≤ 1 / 2 ^ 44) :
    Fin64 (add64M m (mul64M m kd h) l) ∧
      |val (add64M m (mul64M m kd h) l) - ((e : ℝ) * val h + val l)| ≤ 1 / 2 ^ 87 ∧
      |val (add64M m (mul64M m kd h) l)| ≤ 134 / 2 ^ 44 ∧
      (e = 0 ∧ val l = 0 → val (add64M m (mul64M m kd h) l) = 0) := by
  have he_abs : |(e : ℝ)| ≤ 129 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  have hel : |(e : ℝ) * val h| ≤ 129 / 2 ^ 44 := by
    rw [abs_mul]
    calc |(e : ℝ)| * |val h| ≤ 129 * (1 / 2 ^ 44) := mul_le_mul he_abs hh1 (abs_nonneg _) (by norm_num)
      _ = 129 / 2 ^ 44 := by ring
  obtain ⟨fm2, em2, bm2⟩ := mulS m fkd fh (S := 129 / 2 ^ 44) (by rw [vkd]; exact hel) (by norm_num)
  rw [vkd] at em2
  have hm2ll : |val (mul64M m kd h) + val l| ≤ 132 / 2 ^ 44 := by
    have := abs_add_le (val (mul64M m kd h)) (val l)
    have b : (129 : ℝ) / 2 ^ 44 + 129 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 131 / 2 ^ 44 := by norm_num
    linarith only [this, bm2, hl1, b]
  obtain ⟨fa2, ea2, ba2⟩ := addS m fm2 fl hm2ll (by norm_num)
  refine ⟨fa2, ?_, ?_, ?_⟩
  · have t := abs_sub_le (val (add64M m (mul64M m kd h) l)) (val (mul64M m kd h) + val l)
      ((e : ℝ) * val h + val l)
    have e' : |val (mul64M m kd h) + val l - ((e : ℝ) * val h + val l)| =
        |val (mul64M m kd h) - (e : ℝ) * val h| := by congr 1; ring
    rw [e'] at t
    have b : (132 : ℝ) / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 + (129 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000) ≤
        1 / 2 ^ 87 := by norm_num
    linarith only [t, ea2, em2, b]
  · have b : (132 : ℝ) / 2 ^ 44 + 132 / 2 ^ 44 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 134 / 2 ^ 44 := by norm_num
    linarith only [ba2, b]
  · rintro ⟨he0, hl0⟩
    have hm0 : val (mul64M m kd h) = 0 := by
      have hv : val kd * val h = 0 := by rw [vkd, he0]; simp
      have ⟨_, v⟩ := mulM_exact m fkd fh (by rw [hv]; norm_num) (by rw [hv]; exact onGrid_zero)
      rw [v, hv]
    have ha0 : val (mul64M m kd h) + val l = 0 := by rw [hm0, hl0, add_zero]
    have ⟨_, v⟩ := addM_exact m fm2 fl (by rw [ha0]; norm_num) (by rw [ha0]; exact onGrid_zero)
    rw [v, ha0]

end Mathri.Log1p

