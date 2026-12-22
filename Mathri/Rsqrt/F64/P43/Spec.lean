/-
`mathri_rsqrt_p43` within `2^43` ulp of `1/√x` in round-to-nearest (`fn_spec`): the Newton step
of `Mathri.Rsqrt.F64.P43.Core` on the finite positive `x`, scaled by `2^108` below `2^-1000`.
-/
module

public import Mathri.Rsqrt.F64.P43.Core
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.EndsZ
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Rsqrt.F64.P43

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The magnitude of a finite word with a nonzero exponent field. -/
theorem abs_word {x : Binary64} (hx : Fin64 x) (h0 : 2 ^ 52
    ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [abs_val_word hx]; unfold wordVal; rw [ite_eq_right (not_lt.2 h0)]

/-- A finite `xs ≥ 2^-1000` has a word between `26·2^23` and `0x7ff0000000000000`. -/
theorem xs_range {xs : Binary64} (hxs : Fin64 xs) (hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ val xs) :
    23 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits xs ∧ ExecFloat.Binary.toNatBits xs
        < 0x7ff0000000000000 := by
  have hWl := toNatBits_lt64 xs
  have hpos : 0 < val xs := lt_of_lt_of_le (two_zpow_pos _) hlo
  obtain ⟨-, h2, -, -⟩ := val_word_sign xs hxs
  have hs31 : ExecFloat.Binary.toNatBits xs < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hfw := (fin_iff_word64 xs).1 hxs
  refine ⟨?_, by omega⟩
  by_contra hlt
  have hlt' : ExecFloat.Binary.toNatBits xs < 23 * 2 ^ 52 := not_le.1 hlt
  by_cases h0 : ExecFloat.Binary.toNatBits xs % 2 ^ 63 < 2 ^ 52
  · have := abs_val_lt_of_word h0
    rw [abs_of_pos hpos] at this
    have h126 : (2 : ℝ) ^ (-1022 : ℤ) < 2 ^ (-1000 : ℤ) := zpow_lt_zpow_right₀ (by norm_num)
        (by norm_num)
    linarith only [this, hlo, h126]
  · have hv := abs_word hxs (not_lt.1 h0)
    rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
    have hb := (wordAbs_bounds (ExecFloat.Binary.toNatBits xs)).2
    have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits xs / 2 ^ 52 : ℕ) : ℤ) - 1022)
        ≤ 2 ^ (-1000 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [← hv] at hb
    exact absurd hlo (not_le.2 (lt_of_lt_of_le hb h3))

/-- The value of a finite positive `x` from its word: below `2^-1000` iff the word is below
`23·2^52`. -/
theorem val_of_word {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    (ExecFloat.Binary.toNatBits x < 23 * 2 ^ 52 → val x < 2 ^ (-1000 : ℤ)) ∧
      (23 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x → (2 : ℝ) ^ (-1000 : ℤ) ≤ val x) := by
  have hWl := toNatBits_lt64 x
  obtain ⟨-, h2, -, -⟩ := val_word_sign x hx
  have hs31 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  constructor
  · intro hlt
    by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · have := abs_val_lt_of_word h0
      rw [abs_of_pos hpos] at this
      exact this.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    · have hv := abs_word hx (not_lt.1 h0)
      rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
      have hb := (wordAbs_bounds (ExecFloat.Binary.toNatBits x)).2
      have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1022)
          ≤ 2 ^ (-1000 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [← hv] at hb
      exact lt_of_lt_of_le hb h3
  · intro hge
    have hv := abs_word hx (by omega)
    rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
    have hb := (wordAbs_bounds (ExecFloat.Binary.toNatBits x)).1
    have h3 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ)
        - 1023) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [← hv] at hb
    exact h3.trans hb

/-- `2^k/√(X·2^(2k))` is `1/√X`. -/
theorem rsqrtR_scale (X : ℝ) (hX : 0 < X) (k : ℕ) :
    (2 : ℝ) ^ k * Mathri.Rsqrt.rsqrtR (X * 2 ^ (2 * k)) = Mathri.Rsqrt.rsqrtR X := by
  unfold Mathri.Rsqrt.rsqrtR
  have : Real.sqrt (X * 2 ^ (2 * k)) = Real.sqrt X * 2 ^ k := by
    rw [Real.sqrt_mul hX.le, pow_mul', Real.sqrt_sq (by positivity)]
  rw [this, mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ k), mul_assoc, mul_inv_cancel₀
      (by positivity),
    mul_one]

/-- **The kernel is within `2^-10` of `1/√x`** (relatively) on a finite `x > 0`. -/
theorem p43K_err {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (p43K .nearest x) ∧
      |val (p43K .nearest x) - Mathri.Rsqrt.rsqrtR (val x)| ≤ 1 / 2 ^ 10
          * Mathri.Rsqrt.rsqrtR (val x) := by
  have hWl := toNatBits_lt64 x
  obtain ⟨-, h2, -, h4⟩ := val_word_sign x hx
  have hs31 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hfw := (fin_iff_word64 x).1 hx
  obtain ⟨hv1, hv2⟩ := val_of_word hx hpos
  obtain ⟨hlo149, hhi⟩ := Mathri.Rsqrt.F64.val_range hx hpos
  obtain ⟨hone_f, hone_v⟩ := const_val 1023 0 oneW (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [oneW])
  have hone : val (ExecFloat.Binary.ofNatBits oneW : Binary64) = 2 ^ 0 := by rw [hone_v]; norm_num
  by_cases hc : ExecFloat.Binary.toNatBits x < 23 * 2 ^ 52
  · have hcd : decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
      = true := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl, decide_eq_true_eq]
      have : thrW.toNat = 23 * 2 ^ 52 := rfl
      omega
    have e1 : p43K .nearest x = coreK .nearest (x * (ExecFloat.Binary.ofNatBits sc108W : Binary64))
        (ExecFloat.Binary.ofNatBits sc54W) := by
      simp only [p43K, hcd, ite_true]; rfl
    obtain ⟨hs48_f, hs48_v⟩ := const_val 1131 0 sc108W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sc108W])
    obtain ⟨hs24_f, hs24_v⟩ := const_val 1077 0 sc54W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sc54W])
    have hs108 : val (ExecFloat.Binary.ofNatBits sc108W : Binary64) = 2 ^ 108 := by
      rw [hs48_v]; norm_num
    have hs24 : val (ExecFloat.Binary.ofNatBits sc54W : Binary64) = 2 ^ 54 := by
      rw [hs24_v]; norm_num
    have hxv := hv1 hc
    obtain ⟨hxsF, hxsv⟩ := mul_pow2 hx hs48_f 108 hs108 (by
      rw [abs_of_pos hpos]
      have : val x * 2 ^ 108 ≤ 2 ^ (-1000 : ℤ) * 2 ^ 108 :=
        mul_le_mul_of_nonneg_right hxv.le (by positivity)
      refine this.trans ?_; norm_num)
    have hge : (2 : ℝ) ^ (-1000 : ℤ) ≤ val (x * (ExecFloat.Binary.ofNatBits sc108W : Binary64))
        := by
      rw [hxsv]
      have : (2 : ℝ) ^ (-1074 : ℤ) * 2 ^ 108 ≤ val x * 2 ^ 108 :=
        mul_le_mul_of_nonneg_right hlo149 (by positivity)
      refine le_trans ?_ this; norm_num
    obtain ⟨hr1, hr2⟩ := xs_range hxsF hge
    obtain ⟨hzF, hze⟩ := core_err (k := 54) (by norm_num) hxsF hr1 hr2 hs24_f hs24
    rw [e1]
    refine ⟨hzF, ?_⟩
    have hsc := rsqrtR_scale (val x) hpos 54
    rw [hxsv, show (108 : ℕ) = 2 * 54 from rfl] at hze
    rw [show (2 : ℝ) ^ (108 : ℕ) = 2 ^ (2 * 54) by norm_num] at hze
    rw [hsc] at hze
    exact hze
  · have hcd : decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
      = false := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl, decide_eq_false_iff_not, not_lt]
      have : thrW.toNat = 23 * 2 ^ 52 := rfl
      omega
    have e1 : p43K .nearest x = coreK .nearest (x * (ExecFloat.Binary.ofNatBits oneW : Binary64))
        (ExecFloat.Binary.ofNatBits oneW) := by
      simp only [p43K, hcd]; rfl
    have hxv := hv2 (not_lt.1 hc)
    have hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 ≤ 2046 := by omega
    have hle : val x ≤ 9007199254740991 * 2 ^ 971 := by
      have hv := abs_word hx (by omega)
      rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
      unfold wordAbs at hv
      rw [hv]
      have h1 : ((2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52 : ℕ) : ℝ) ≤ 9007199254740991 := by
        exact_mod_cast (by omega : 2 ^ 52 + ExecFloat.Binary.toNatBits x % 2 ^ 52
            ≤ 9007199254740991)
      have h2 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1075) ≤ 2 ^ 971 := by
        have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 52 : ℕ) : ℤ) - 1075)
            ≤ 2 ^ (971 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      exact mul_le_mul h1 h2 (two_zpow_pos _).le (by norm_num)
    obtain ⟨hxsF, hxsv⟩ := mul_pow2 hx hone_f 0 hone (by
      rw [abs_of_pos hpos]; simpa using hle)
    have hge : (2 : ℝ) ^ (-1000 : ℤ) ≤ val (x * (ExecFloat.Binary.ofNatBits oneW : Binary64)) := by
      rw [hxsv, pow_zero, mul_one]
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hxv
    obtain ⟨hr1, hr2⟩ := xs_range hxsF hge
    obtain ⟨hzF, hze⟩ := core_err (k := 0) (by norm_num) hxsF hr1 hr2 hone_f hone
    rw [e1]
    refine ⟨hzF, ?_⟩
    rw [hxsv] at hze
    simpa using hze

/-- **`mathri_rsqrtf_p14` in round-to-nearest.** -/
theorem fn_spec : RsqrtSpec64 fn.run 43 := by
  have e : fn.run = rsShell64 (p43K .nearest) := by
    funext x; rw [← Fn1D.runM_nearest]; exact fn_runM _ x
  rw [e]
  refine rsShell64_spec _ 43 fun x hx hpos => ?_
  obtain ⟨hf, he⟩ := p43K_err hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hr : 0 ≤ Mathri.Rsqrt.rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have := ulp_ge (Mathri.Rsqrt.rsqrtR (val x))
  rw [abs_of_nonneg hr] at this
  have e14 : (2 : ℝ) ^ (43 : ℤ) = 8796093022208 := by norm_num
  have e24 : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
  rw [e14]
  rw [e24] at this
  nlinarith only [this, hr]

end Mathri.Rsqrt.F64.P43
