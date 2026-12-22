/-
The error of the Newton step of `mathri_rsqrtf_p14` (`coreK`) in round-to-nearest, on a normal
`xs` between `2^-101` and `2^128`: the result is within `2^-10` relatively of `2^k/√xs`, for
the scale `2^k`, `k ≤ 24` (`core_err`). The seed is that of `Mathri.Rsqrt.F32.Seed`, the step is
`Mathri.Rsqrt.step_err`, the roundings `Mathri.Rsqrt.chain1`..`chain3`.
-/
module

public import Mathri.Rsqrt.F32.P14.Fn
public import Mathri.Rsqrt.F32.Ops
import Mathri.Rsqrt.Seed
import Mathri.Rsqrt.Step
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Rsqrt.F32.P14

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A constant word `E·2^23 + F` (`0 < E < 255`): finite, with its value. -/
theorem const_val (E F w : ℕ) (hE0 : 0 < E) (hE : E < 255) (hF : F < 2 ^ 23) (hw : w = E * 2 ^ 23
    + F) :
    Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary32) = ((2 ^ 23 + F : ℕ) : ℝ) * 2 ^ ((E : ℤ)
          - 150) := by
  have := val32_ofNatBits_normal false E F hE0 hE hF
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, one_mul] at this
  rw [hw]
  exact this

/-- A product of finite `a`, `b` with `|ab| ≤ 2^127` is finite, within `u|ab| + η` of `ab`. -/
theorem mul_ok {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hr : |val a * val b| ≤ 2 ^ 127) :
    Fin32 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 24 * |val a * val b| + 1 / 2 ^ 150 := by
  have hf := mul_fin ha hb (by exact_mod_cast hr)
  refine ⟨hf, ?_⟩
  have := mul_err hf
  rw [u_eq, η_eq] at this
  norm_num at this ⊢
  linarith only [this]

/-- The product by a power of two is exact,
    as long as it does not exceed the largest finite value. -/
theorem mul_pow2 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (k : ℕ) (hbv : val b = 2 ^ k)
    (hr : |val a| * 2 ^ k ≤ 16777215 * 2 ^ 104) : Fin32 (a * b) ∧ val (a * b) = val a * 2 ^ k := by
  have hr' : |val a * val b| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [posMax_eq, abs_mul, hbv, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    norm_num; norm_num at hr; exact hr
  have hf : Fin32 (a * b) := by
    unfold Fin32 ExecFloat.Binary.isFinite
    rw [ExecFloat.Binary.toModel_hMul]
    refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee ha hb ?_
    rw [← abs_mul]; exact hr'
  refine ⟨hf, ?_⟩
  rw [mul_val hf, hbv, roundAt_of_onGrid]
  obtain ⟨m, e, hx, hm, he⟩ := onGrid_val ha
  refine ⟨m, e + k, ?_, hm, by omega⟩
  rw [hx, zpow_add₀ (by norm_num), zpow_natCast]; ring

/-- The seed word of a normal word. -/
theorem seed_word (W : ℕ) (hW : W < 2 ^ 32) (hlo : W / 2 ≤ 0x5f37642f) :
    (magicW - (BitVec.ofNat 32 W >>> 1)).toNat = 0x5f37642f - W / 2 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW,
    Nat.shiftRight_eq_div_pow]
  have : magicW.toNat = 0x5f37642f := rfl
  rw [this]
  omega

/-- The seed of the word `W` of a normal `xs` between `2^-101` and `2^128`: a finite positive `y`
with `xs·y²` in `[0.932, 1.07]`. -/
theorem seed_vals (W : ℕ) (h1 : 26 * 2 ^ 23 ≤ W) (h2 : W < 0x7f800000) :
    Fin32 (ExecFloat.Binary.ofNatBits (0x5f37642f - W / 2) : Binary32) ∧
      233 / 250 ≤ wordAbs32 W * val (ExecFloat.Binary.ofNatBits (0x5f37642f - W
          / 2) : Binary32) ^ 2 ∧
      wordAbs32 W * val (ExecFloat.Binary.ofNatBits (0x5f37642f - W / 2) : Binary32) ^ 2 ≤ 107
          / 100 ∧
      0 < val (ExecFloat.Binary.ofNatBits (0x5f37642f - W / 2) : Binary32) := by
  have hW : W = W / 2 ^ 23 * 2 ^ 23 + W % 2 ^ 23 := by omega
  have hE1 : 1 ≤ W / 2 ^ 23 := by omega
  have hE2 : W / 2 ^ 23 ≤ 254 := by omega
  have hm : W % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  obtain ⟨c1, c2, c3, c4⟩ := Mathri.Rsqrt.seed_u0 23 127 190 (le_refl _) (by norm_num) (by norm_num)
    (W / 2 ^ 23) (W % 2 ^ 23) hE1 (by omega) hm
  rw [← hW] at c1 c2 c3 c4
  have hseed : Mathri.Rsqrt.seedMagic 23 190 = 0x5f37642f := by decide +kernel
  rw [hseed] at c1 c2 c3 c4
  set Wy := 0x5f37642f - W / 2 with hWy
  have hy := val32_ofNatBits_normal false (Wy / 2 ^ 23) (Wy % 2 ^ 23) (by omega) (by omega)
    (Nat.mod_lt _ (by norm_num))
  have hwy : (if false = true then 2 ^ 31 else 0) + Wy / 2 ^ 23 * 2 ^ 23 + Wy % 2 ^ 23 = Wy := by
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; omega
  rw [hwy] at hy
  obtain ⟨hf, hv⟩ := hy
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hv
  have hvy : val (ExecFloat.Binary.ofNatBits Wy : Binary32) = wordAbs32 Wy := by
    rw [hv]; rfl
  have hnv : ∀ E m : ℕ, Mathri.Rsqrt.normVal 23 127 E m = ((2 ^ 23 + m : ℕ) : ℝ) * 2 ^ ((E : ℤ)
      - 150) := by
    intro E m; unfold Mathri.Rsqrt.normVal
    rw [show ((E : ℤ) - ((127 : ℕ) : ℤ) - ((23 : ℕ) : ℤ)) = (E : ℤ) - 150 by push_cast; ring]
  have hxv : wordAbs32 W = Mathri.Rsqrt.normVal 23 127 (W / 2 ^ 23) (W % 2 ^ 23) := by
    rw [hnv]; rfl
  have hwv : wordAbs32 Wy = Mathri.Rsqrt.normVal 23 127 (Wy / 2 ^ 23) (Wy % 2 ^ 23) := by
    rw [hnv]; rfl
  refine ⟨hf, ?_, ?_, ?_⟩
  · rw [hvy, hxv, hwv]; exact c3
  · rw [hvy, hxv, hwv]; exact c4
  · rw [hvy]; exact lt_of_lt_of_le (two_zpow_pos _) (wordAbs32_bounds Wy).1

/-- **The Newton step is within `2^-10` of `2^k/√xs`** (relatively), for a normal `xs` between
`2^-101` and `2^128` and a scale `2^k`, `k ≤ 24`. -/
theorem core_err {xs sc2 : Binary32} {k : ℕ} (hk : k ≤ 24) (hxs : Fin32 xs)
    (hW1 : 26 * 2 ^ 23 ≤ ExecFloat.Binary.toNatBits xs) (hW2 : ExecFloat.Binary.toNatBits xs
        < 0x7f800000)
    (hs2 : Fin32 sc2) (hs2v : val sc2 = 2 ^ k) :
    Fin32 (coreK .nearest xs sc2) ∧
      |val (coreK .nearest xs sc2) - 2 ^ k * Mathri.Rsqrt.rsqrtR (val xs)| ≤
        1 / 2 ^ 10 * (2 ^ k * Mathri.Rsqrt.rsqrtR (val xs)) := by
  have hWl := bits32_lt xs
  have hs31 : ExecFloat.Binary.toNatBits xs < 2 ^ 31 := by omega
  have hX0 : val xs = wordAbs32 (ExecFloat.Binary.toNatBits xs) := by
    have := abs_val_word hxs (by omega)
    rw [Nat.mod_eq_of_lt hs31] at this
    obtain ⟨h1, -, -, -⟩ := val_word_sign xs hxs
    rw [← this, abs_of_nonneg (h1 hs31)]
  have hEb := wordAbs32_bounds (ExecFloat.Binary.toNatBits xs)
  have hXlo : (2 : ℝ) ^ (-101 : ℤ) ≤ val xs := by
    rw [hX0]
    refine le_trans ?_ hEb.1
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hXhi : val xs < 2 ^ 128 := by
    rw [hX0]
    refine lt_of_lt_of_le hEb.2 ?_
    have : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits xs / 2 ^ 23 : ℕ) : ℤ) - 126) ≤ 2 ^ (128 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  obtain ⟨hyf, hu1, hu2, hy0⟩ := seed_vals _ hW1 hW2
  rw [← hX0] at hu1 hu2
  have hcore : coreK .nearest xs sc2 =
      ((ExecFloat.Binary.ofNatBits (0x5f37642f - ExecFloat.Binary.toNatBits xs / 2) : Binary32)
          * sc2) *
        ((ExecFloat.Binary.ofNatBits c1W : Binary32) -
          (((xs * (ExecFloat.Binary.ofNatBits halfW : Binary32)) *
            (ExecFloat.Binary.ofNatBits (0x5f37642f - ExecFloat.Binary.toNatBits xs
                / 2) : Binary32)) *
            (ExecFloat.Binary.ofNatBits (0x5f37642f - ExecFloat.Binary.toNatBits xs
                / 2) : Binary32))) := by
    unfold coreK
    rw [seed_word _ hWl (by omega)]
    rfl
  rw [hcore]
  set X := val xs with hXdef
  set y := ExecFloat.Binary.ofNatBits (0x5f37642f - ExecFloat.Binary.toNatBits xs / 2) with hydef
  set yv := val y with hyv
  have hX0' : 0 < X := lt_of_lt_of_le (by positivity) hXlo
  have hXlo' : (1 : ℝ) / 2 ^ 101 ≤ X := by
    have : (2 : ℝ) ^ (-101 : ℤ) = 1 / 2 ^ 101 := by norm_num
    rwa [this] at hXlo
  -- ranges of the seed
  have hy51 : yv ≤ 2 ^ 51 := by
    have h1 : 1 / 2 ^ 101 * yv ^ 2 ≤ X * yv ^ 2 := mul_le_mul_of_nonneg_right hXlo' (sq_nonneg _)
    have h2 : yv ^ 2 ≤ (2 ^ 51) ^ 2 := by norm_num at h1 ⊢; linarith only [h1, hu2]
    exact le_of_sq_le_sq h2 (by positivity)
  have hXy : X * yv ≤ 2 ^ 65 := by
    have h1 : (X * yv) ^ 2 = X * (X * yv ^ 2) := by ring
    have h2 : X * (X * yv ^ 2) ≤ 2 ^ 128 * (107 / 100) :=
      mul_le_mul hXhi.le hu2 (by positivity) (by positivity)
    have h3 : (X * yv) ^ 2 ≤ (2 ^ 65) ^ 2 := by norm_num at h2 ⊢; linarith only [h1, h2]
    exact le_of_sq_le_sq h3 (by positivity)
  -- the constants
  obtain ⟨hhalf_f, hhalf_v⟩ := const_val 126 0 halfW (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [halfW])
  obtain ⟨hc1_f, hc1_v⟩ := const_val 127 4201712 c1W (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [c1W])
  have hhalf : val (ExecFloat.Binary.ofNatBits halfW : Binary32) = 1 / 2 := by
    rw [hhalf_v]; norm_num
  have hc1 : val (ExecFloat.Binary.ofNatBits c1W : Binary32) = 3 / 2 + 7408 / 8388608 := by
    rw [hc1_v]; norm_num
  set hf := (ExecFloat.Binary.ofNatBits halfW : Binary32) with hhf
  set cf := (ExecFloat.Binary.ofNatBits c1W : Binary32) with hcf
  -- h
  have hXh : |val xs * val hf| ≤ 2 ^ 127 := by
    rw [hhalf, ← hXdef, abs_of_pos (by positivity)]; norm_num; linarith only [hXhi]
  obtain ⟨hhF, hhE⟩ := mul_ok hxs hhalf_f hXh
  rw [hhalf] at hhE
  set h := xs * hf with hh
  have e0 : |val h - X / 2| ≤ 1 / 2 ^ 24 * |X / 2| + 1 / 2 ^ 150 := by
    have : X * (1 / 2) = X / 2 := by ring
    rw [this] at hhE; exact hhE
  have hhv : |val h| ≤ X := by
    have := (abs_le.1 e0)
    rw [abs_of_pos (by positivity : (0 : ℝ) < X / 2)] at this
    have hη : (1 : ℝ) / 2 ^ 150 ≤ X / 4 := by
      have : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 101 / 4 := by norm_num
      linarith only [this, hXlo']
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hη, hX0']
  have hyp : 0 < yv := hy0
  -- t1
  have ht1r : |val h * yv| ≤ 2 ^ 127 := by
    rw [abs_mul, abs_of_pos hyp]
    calc |val h| * yv ≤ X * yv := mul_le_mul_of_nonneg_right hhv hyp.le
      _ ≤ 2 ^ 65 := hXy
      _ ≤ 2 ^ 127 := by norm_num
  obtain ⟨ht1F, e1⟩ := mul_ok hhF hyf ht1r
  set t1 := h * y with ht1
  -- chain
  have c1b : |val t1 * yv - X * yv ^ 2 / 2| ≤ 11 / 10 * (1 / 2 ^ 24) :=
    Mathri.Rsqrt.chain1 (Y := 2 ^ 51) (by positivity) (by norm_num) (by positivity) (by norm_num)
      (by norm_num) hyp hy51 hX0' hu1 hu2 e0 e1
  have hP1 : 233 / 500 ≤ X * yv ^ 2 / 2 := by linarith only [hu1]
  have hP2 : X * yv ^ 2 / 2 ≤ 107 / 200 := by linarith only [hu2]
  have ht1y : |val t1 * yv| ≤ 2 ^ 127 := by
    have h1 := (abs_le.1 c1b).2
    have h2 := (abs_le.1 c1b).1
    rw [abs_le]; constructor <;> norm_num <;> linarith only [h1, h2, hP1, hP2]
  obtain ⟨ht2F, e2⟩ := mul_ok ht1F hyf ht1y
  set t2 := t1 * y with ht2
  obtain ⟨c2b, c2c⟩ := Mathri.Rsqrt.chain2 (c1 := val cf) (by positivity) (by norm_num)
    (by norm_num) (by rw [hc1]; norm_num) (by rw [hc1]; norm_num) hP1 hP2 c1b e2
  -- r
  have hr1 : |val cf - val t2| ≤ 2 ^ 127 := by
    refine c2c.trans ?_; norm_num
  have hrF := sub_fin hc1_f ht2F hr1
  have e3 : |val (cf - t2) - (val cf - val t2)| ≤ 1 / 2 ^ 24 * |val cf - val t2| + 1 / 2 ^ 150 := by
    rw [sub_val hrF]
    have := round_err (val cf - val t2)
    rw [u_eq, η_eq] at this
    norm_num at this ⊢
    linarith only [this]
  have c3b := Mathri.Rsqrt.chain3 (P := X * yv ^ 2 / 2) (by positivity) (by norm_num) c2c c2b e3
  set r := cf - t2 with hrdef
  -- the scaled seed and the product
  have hTk : (2 : ℝ) ^ k ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) hk
  have hT1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hysr : |yv| * 2 ^ k ≤ 2 ^ 127 := by
    rw [abs_of_pos hyp]
    calc yv * 2 ^ k ≤ 2 ^ 51 * 2 ^ 24 := mul_le_mul hy51 hTk (by positivity) (by positivity)
      _ ≤ 2 ^ 127 := by norm_num
  obtain ⟨hysF, hysv⟩ := mul_pow2 hyf hs2 k hs2v (hysr.trans (by norm_num))
  have hrv : |val r| ≤ 2 := by
    have h1 := abs_le.1 c3b
    rw [hc1] at h1
    rw [abs_le]; constructor <;> norm_num at h1 ⊢ <;> linarith only [h1.1, h1.2, hP1, hP2]
  have hzr : |val (y * sc2) * val r| ≤ 2 ^ 127 := by
    rw [hysv, abs_mul, abs_mul, abs_of_pos hyp, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
    calc yv * 2 ^ k * |val r| ≤ 2 ^ 51 * 2 ^ 24 * 2 :=
          mul_le_mul (mul_le_mul hy51 hTk (by positivity) (by positivity)) hrv (abs_nonneg _)
            (by positivity)
      _ ≤ 2 ^ 127 := by norm_num
  obtain ⟨hzF, ez⟩ := mul_ok hysF hrF hzr
  refine ⟨hzF, ?_⟩
  -- the step on reals
  have hg : ∀ u : ℝ, 233 / 250 ≤ u → u ≤ 107 / 100 →
      |Real.sqrt u * (3 / 2 + 7408 / 8388608 - u / 2) - 1| ≤ 93 / 100000 :=
    fun u h1 h2 => Mathri.Rsqrt.g_bound u h1 h2
  have hstep := Mathri.Rsqrt.step_err (X := X) (y := yv) (r := val r) (c1 := 3 / 2 + 7408 / 8388608)
    (a := 233 / 250) (b := 107 / 100) (e := 93 / 100000) (d := 3 * (1 / 2 ^ 24)) hX0' hyp hu1 hu2 hg
    (by rw [hc1] at c3b; exact c3b)
  have hsb : Real.sqrt (107 / 100) ≤ 21 / 20 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0'
  have hρ0 : 0 < (Real.sqrt X)⁻¹ := inv_pos.2 hsX
  have hsX2 : Real.sqrt X ≤ 2 ^ 64 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num; linarith only [hXhi]
  have hρlo : (1 : ℝ) / 2 ^ 64 ≤ (Real.sqrt X)⁻¹ := by
    rw [one_div]; exact inv_anti₀ hsX hsX2
  have hκ : (93 / 100000 + Real.sqrt (107 / 100) * (3 * (1 / 2 ^ 24)) : ℝ) ≤ 94 / 100000 := by
    have : Real.sqrt (107 / 100) * (3 * (1 / 2 ^ 24)) ≤ 21 / 20 * (3 * (1 / 2 ^ 24)) :=
      mul_le_mul_of_nonneg_right hsb (by norm_num)
    norm_num at this ⊢; linarith only [this]
  have hst : |yv * val r - (Real.sqrt X)⁻¹| ≤ 94 / 100000 * (Real.sqrt X)⁻¹ :=
    hstep.trans (mul_le_mul_of_nonneg_right hκ hρ0.le)
  show |val (y * sc2 * r) - 2 ^ k * (Real.sqrt X)⁻¹| ≤ 1 / 2 ^ 10 * (2 ^ k * (Real.sqrt X)⁻¹)
  set ρ := (Real.sqrt X)⁻¹ with hρ
  set T : ℝ := 2 ^ k with hT
  set w := yv * val r with hw
  have hw1 : |w| ≤ 2 * ρ := by
    have := abs_sub_abs_le_abs_sub w ρ
    rw [abs_of_pos hρ0] at this
    linarith only [this, hst, hρ0]
  have hzw : val (y * sc2) * val r = T * w := by rw [hysv, hw]; ring
  rw [hzw] at ez
  have h1 : |val (y * sc2 * r) - T * ρ| ≤ |val (y * sc2 * r) - T * w| + |T * w - T * ρ| := by
    have : val (y * sc2 * r) - T * ρ = (val (y * sc2 * r) - T * w) + (T * w - T * ρ) := by ring
    rw [this]; exact abs_add_le _ _
  have h2 : |T * w - T * ρ| ≤ T * (94 / 100000 * ρ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < T)]
    exact mul_le_mul_of_nonneg_left hst (by positivity)
  have h3 : |T * w| ≤ T * (2 * ρ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < T)]
    exact mul_le_mul_of_nonneg_left hw1 (by positivity)
  have h4 : 1 / 2 ^ 24 * |T * w| ≤ 1 / 2 ^ 24 * (T * (2 * ρ)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have hTρ : 1 / 2 ^ 64 ≤ T * ρ := by
    calc (1 : ℝ) / 2 ^ 64 ≤ 1 * ρ := by linarith only [hρlo]
      _ ≤ T * ρ := mul_le_mul_of_nonneg_right hT1 hρ0.le
  have h5 : (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 80 * (T * ρ) := by
    have := mul_le_mul_of_nonneg_left hTρ (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80)
    norm_num at this ⊢; linarith only [this]
  have e : T * (94 / 100000 * ρ) = 94 / 100000 * (T * ρ) := by ring
  have e' : 1 / 2 ^ 24 * (T * (2 * ρ)) = 2 / 2 ^ 24 * (T * ρ) := by ring
  rw [e] at h2
  rw [e'] at h4
  have hfin : 0 < T * ρ := by positivity
  have : 94 / 100000 + 2 / 2 ^ 24 + 1 / 2 ^ 80 ≤ (1 : ℝ) / 2 ^ 10 := by norm_num
  nlinarith only [h1, h2, ez, h4, h5, this, hfin]

end Mathri.Rsqrt.F32.P14
