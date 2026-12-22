/-
`mathri_rsqrtf_p14` within `2^14` ulp of `1/√x` in round-to-nearest (`fn_spec`): the Newton step
of `Mathri.Rsqrt.F32.P14.Core` on the finite positive `x`, scaled by `2^48` below `2^-100`.
-/
module

public import Mathri.Rsqrt.F32.P14.Core

@[expose] public section

namespace Mathri.Rsqrt.F32.P14

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A finite `xs ≥ 2^-101` has a word between `26·2^23` and `0x7f800000`. -/
theorem xs_range {xs : Binary32} (hxs : Fin32 xs) (hlo : (2 : ℝ) ^ (-101 : ℤ) ≤ val xs) :
    26 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits xs ∧ ExecFloat.Binary.toNatBits xs < 0x7f800000 := by
  have hWl := bits32_lt xs
  have hpos : 0 < val xs := lt_of_lt_of_le (two_zpow_pos _) hlo
  obtain ⟨-, h2, -, -⟩ := val_word_sign xs hxs
  have hs31 : ExecFloat.Binary.toNatBits xs < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hfw := (fin_iff_word xs).1 hxs
  refine ⟨?_, by omega⟩
  by_contra hlt
  have hlt' : ExecFloat.Binary.toNatBits xs < 26 * 2 ^ 23 := not_le.1 hlt
  by_cases h0 : ExecFloat.Binary.toNatBits xs % 2 ^ 31 < 2 ^ 23
  · have := abs_val_lt_of_word32 h0
    rw [abs_of_pos hpos] at this
    have h126 : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-101 : ℤ) := zpow_lt_zpow_right₀ (by norm_num)
        (by norm_num)
    linarith only [this, hlo, h126]
  · have hv := abs_val_word hxs (not_lt.1 h0)
    rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
    have hb := (wordAbs32_bounds (ExecFloat.Binary.toNatBits xs)).2
    have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits xs / 2 ^ 23 : ℕ) : ℤ) - 126)
        ≤ 2 ^ (-101 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [← hv] at hb
    exact absurd hlo (not_le.2 (lt_of_lt_of_le hb h3))

/-- The value of a finite positive `x` from its word: below `2^-100` iff the word is below
`27·2^23`. -/
theorem val_of_word {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) :
    (ExecFloat.Binary.toNatBits x < 27 * 2 ^ 23 → val x < 2 ^ (-100 : ℤ)) ∧
      (27 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits x → (2 : ℝ) ^ (-100 : ℤ) ≤ val x) := by
  have hWl := bits32_lt x
  obtain ⟨-, h2, -, -⟩ := val_word_sign x hx
  have hs31 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  constructor
  · intro hlt
    by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
    · have := abs_val_lt_of_word32 h0
      rw [abs_of_pos hpos] at this
      exact this.trans (zpow_lt_zpow_right₀ (by norm_num) (by norm_num))
    · have hv := abs_val_word hx (not_lt.1 h0)
      rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
      have hb := (wordAbs32_bounds (ExecFloat.Binary.toNatBits x)).2
      have h3 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ) - 126)
          ≤ 2 ^ (-100 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [← hv] at hb
      exact lt_of_lt_of_le hb h3
  · intro hge
    have hv := abs_val_word hx (by omega)
    rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
    have hb := (wordAbs32_bounds (ExecFloat.Binary.toNatBits x)).1
    have h3 : (2 : ℝ) ^ (-100 : ℤ) ≤ 2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ)
        - 127) :=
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
theorem p14K_err {x : Binary32} (hx : Fin32 x) (hpos : 0 < val x) :
    Fin32 (p14K .nearest x) ∧
      |val (p14K .nearest x) - Mathri.Rsqrt.rsqrtR (val x)| ≤ 1 / 2 ^ 10
          * Mathri.Rsqrt.rsqrtR (val x) := by
  have hWl := bits32_lt x
  obtain ⟨-, h2, -, h4⟩ := val_word_sign x hx
  have hs31 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hfw := (fin_iff_word x).1 hx
  obtain ⟨hv1, hv2⟩ := val_of_word hx hpos
  obtain ⟨hlo149, hhi⟩ := Mathri.Rsqrt.F32.val_range hx hpos
  obtain ⟨hone_f, hone_v⟩ := const_val 127 0 oneW (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [oneW])
  have hone : val (ExecFloat.Binary.ofNatBits oneW : Binary32) = 2 ^ 0 := by rw [hone_v]; norm_num
  by_cases hc : ExecFloat.Binary.toNatBits x < 27 * 2 ^ 23
  · have hcd : decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
      = true := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl, decide_eq_true_eq]
      have : thrW.toNat = 27 * 2 ^ 23 := rfl
      omega
    have e1 : p14K .nearest x = coreK .nearest (x * (ExecFloat.Binary.ofNatBits sc48W : Binary32))
        (ExecFloat.Binary.ofNatBits sc24W) := by
      simp only [p14K, hcd, ite_true]; rfl
    obtain ⟨hs48_f, hs48_v⟩ := const_val 175 0 sc48W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sc48W])
    obtain ⟨hs24_f, hs24_v⟩ := const_val 151 0 sc24W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [sc24W])
    have hs48 : val (ExecFloat.Binary.ofNatBits sc48W : Binary32) = 2 ^ 48 := by
      rw [hs48_v]; norm_num
    have hs24 : val (ExecFloat.Binary.ofNatBits sc24W : Binary32) = 2 ^ 24 := by
      rw [hs24_v]; norm_num
    have hxv := hv1 hc
    obtain ⟨hxsF, hxsv⟩ := mul_pow2 hx hs48_f 48 hs48 (by
      rw [abs_of_pos hpos]
      have : val x * 2 ^ 48 ≤ 2 ^ (-100 : ℤ) * 2 ^ 48 :=
        mul_le_mul_of_nonneg_right hxv.le (by positivity)
      refine this.trans ?_; norm_num)
    have hge : (2 : ℝ) ^ (-101 : ℤ) ≤ val (x * (ExecFloat.Binary.ofNatBits sc48W : Binary32)) := by
      rw [hxsv]
      have : (1 : ℝ) / 2 ^ 149 * 2 ^ 48 ≤ val x * 2 ^ 48 :=
        mul_le_mul_of_nonneg_right hlo149 (by positivity)
      refine le_trans ?_ this; norm_num
    obtain ⟨hr1, hr2⟩ := xs_range hxsF hge
    obtain ⟨hzF, hze⟩ := core_err (k := 24) (by norm_num) hxsF hr1 hr2 hs24_f hs24
    rw [e1]
    refine ⟨hzF, ?_⟩
    have hsc := rsqrtR_scale (val x) hpos 24
    rw [hxsv, show (48 : ℕ) = 2 * 24 from rfl] at hze
    rw [show (2 : ℝ) ^ (48 : ℕ) = 2 ^ (2 * 24) by norm_num] at hze
    rw [hsc] at hze
    exact hze
  · have hcd : decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < thrW.toNat)
      = false := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl, decide_eq_false_iff_not, not_lt]
      have : thrW.toNat = 27 * 2 ^ 23 := rfl
      omega
    have e1 : p14K .nearest x = coreK .nearest (x * (ExecFloat.Binary.ofNatBits oneW : Binary32))
        (ExecFloat.Binary.ofNatBits oneW) := by
      simp only [p14K, hcd]; rfl
    have hxv := hv2 (not_lt.1 hc)
    have hle : val x ≤ 16777215 * 2 ^ 104 := by
      have hv := abs_val_word hx (by omega)
      rw [abs_of_pos hpos, Nat.mod_eq_of_lt hs31] at hv
      unfold wordAbs32 at hv
      rw [hv]
      have h1 : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) ≤ 16777215 := by
        exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 16777215)
      have h2 : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ) - 150) ≤ 2 ^ 104 := by
        have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 : ℕ) : ℤ) - 150)
            ≤ 2 ^ (104 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      exact mul_le_mul h1 h2 (two_zpow_pos _).le (by norm_num)
    obtain ⟨hxsF, hxsv⟩ := mul_pow2 hx hone_f 0 hone (by
      rw [abs_of_pos hpos]; simpa using hle)
    have hge : (2 : ℝ) ^ (-101 : ℤ) ≤ val (x * (ExecFloat.Binary.ofNatBits oneW : Binary32)) := by
      rw [hxsv, pow_zero, mul_one]
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hxv
    obtain ⟨hr1, hr2⟩ := xs_range hxsF hge
    obtain ⟨hzF, hze⟩ := core_err (k := 0) (by norm_num) hxsF hr1 hr2 hone_f hone
    rw [e1]
    refine ⟨hzF, ?_⟩
    rw [hxsv] at hze
    simpa using hze

/-- **`mathri_rsqrtf_p14` in round-to-nearest.** -/
theorem fn_spec : RsqrtSpec32 fn.run 14 := by
  have e : fn.run = rsShellF (p14K .nearest) := by
    funext x; rw [← Fn1.runM_nearest]; exact fn_runM _ x
  rw [e]
  refine rsShellF_spec _ 14 fun x hx hpos => ?_
  obtain ⟨hf, he⟩ := p14K_err hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hr : 0 ≤ Mathri.Rsqrt.rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have := ulp_ge (Mathri.Rsqrt.rsqrtR (val x))
  rw [abs_of_nonneg hr] at this
  have e14 : (2 : ℝ) ^ (14 : ℤ) = 16384 := by norm_num
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e14]
  rw [e24] at this
  nlinarith only [this, hr]

end Mathri.Rsqrt.F32.P14
