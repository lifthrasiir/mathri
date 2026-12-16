/-
The index, `y` and the quadrant of the FMA-free `mathri_tanf_p0`. From `x·128/π = K + T`
(`t` within `4u·|T| + δ` of `T`, `i ≡ K mod 256`), write `K + 32 = 64·q + r` with `0 ≤ r < 64` and
`j = r - 32`:

* the program reads `j` and the parity of `q` from the word `i + 32` (`nf_index`);
* `y = j + t` is within `11u·|Y| + 2δ + 2η` of `Y = j + T` (`nfY_spec`);
* `x = q·π/2 + π·Y/128` with `|Y| ≤ 1/2 + 2^-20 + 32` (`nf_Y`), so the numerator and denominator
  of each parity are `±sin x` and `±cos x` with the same sign (`nf_trig`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Kernel
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The index -/

/-- A six-bit word minus 32, as a signed 64-bit integer. -/
private theorem nf_toInt (b : BitVec 32) (hb : b.toNat < 64) :
    (b.setWidth 64 - 32#64).toInt = (b.toNat : ℤ) - 32 := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_setWidth,
    show (32#64).toNat = 32 from rfl, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  split_ifs <;> omega

/-- The words of `i + 32`: its low six bits are `(K + 32) mod 64`, bit 6 the parity of
`(K + 32) div 64`. -/
theorem nf_index {i : BitVec 32} {K : ℤ} (hi : i.toNat % 256 = (K % 256).toNat) :
    (((i + 32#32) &&& 63#32).setWidth 64 - 32#64).toInt = (K + 32) % 64 - 32 ∧
      (nfOdd i = true ↔ (K + 32) / 64 % 2 = 1) := by
  have hK0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
  have hK1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
  have hlt := i.isLt
  have hr : ((i + 32#32) &&& 63#32).toNat = (i.toNat + 32) % 64 := by
    rw [BitVec.toNat_and, BitVec.toNat_add, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (32#32).toNat = 32 from rfl]
    omega
  constructor
  · rw [nf_toInt _ (by rw [hr]; omega), hr]
    omega
  · unfold nfOdd
    rw [decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      show (32#32).toNat = 32 from rfl]
    omega

/-! ## The choice on the words -/

/-- A binary64 from its word. -/
theorem nf_bits (x : Binary64) :
    (ExecFloat.Binary.ofNatBits (nfBits x).toNat : Binary64) = x := by
  have h : ExecFloat.Binary.toNatBits x < 2 ^ 64 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [nfBits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The choice**: in an odd quadrant the numerator is `-c` and the denominator `s`, in an even
one `s` and `c`. -/
theorem nf_sel {i : BitVec 32} (s c : Binary64) :
    (nfOdd i = true → Fin64 c → Fin64 (nfNum i s c) ∧ val (nfNum i s c) = -val c ∧
      nfDen i s c = s) ∧
    (nfOdd i = false → nfNum i s c = s ∧ nfDen i s c = c) := by
  have hb : (((i + 32#32) >>> 6) &&& 1#32) = 1#32 ∨ (((i + 32#32) >>> 6) &&& 1#32) = 0#32 := by
    have : (((i + 32#32) >>> 6) &&& 1#32).toNat < 2 := by
      rw [BitVec.toNat_and, show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rcases (by omega : (((i + 32#32) >>> 6) &&& 1#32).toNat = 0 ∨
        (((i + 32#32) >>> 6) &&& 1#32).toNat = 1) with h | h
    · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  constructor
  · intro ho fc
    have h1 : (((i + 32#32) >>> 6) &&& 1#32) = 1#32 := by
      unfold nfOdd at ho; exact of_decide_eq_true ho
    have hm : nfMask i = BitVec.allOnes 64 := by rw [nfMask, h1]; decide
    have hn : nfBits s ^^^ ((nfBits s ^^^ nfBits c) &&& nfMask i) ^^^
        (nfMask i &&& 0x8000000000000000#64) = nfBits c ^^^ 0x8000000000000000#64 := by
      rw [hm]
      simp only [BitVec.and_allOnes, BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self,
        BitVec.zero_xor]
    have hd : nfBits c ^^^ ((nfBits s ^^^ nfBits c) &&& nfMask i) = nfBits s := by
      rw [hm, BitVec.and_allOnes, BitVec.xor_comm (nfBits s) (nfBits c), ← BitVec.xor_assoc,
        BitVec.xor_self, BitVec.zero_xor]
    have fz : Fin64 (ExecFloat.Binary.ofNatBits (nfBits c).toNat : Binary64) := by
      rw [nf_bits]; exact fc
    obtain ⟨f, v⟩ := val_xor_sign (nfBits c) fz
    rw [nf_bits] at v
    unfold nfNum nfDen
    rw [hn, hd, nf_bits]
    exact ⟨f, v, rfl⟩
  · intro ho
    have h0 : (((i + 32#32) >>> 6) &&& 1#32) = 0#32 := by
      rcases hb with h | h
      · unfold nfOdd at ho; rw [h] at ho; exact absurd ho (by decide)
      · exact h
    have hm : nfMask i = 0#64 := by rw [nfMask, h0]; decide
    unfold nfNum nfDen
    rw [hm]
    simp only [BitVec.and_zero, BitVec.zero_and, BitVec.xor_zero, nf_bits]
    exact ⟨trivial, trivial⟩
/-! ## `y` -/

/-- **`y = j + t`** is within `11u·|Y| + 2δ + 2η` of `Y = j + T`. -/
theorem nfY_spec (m : Mode) {i : BitVec 32} {K : ℤ} (hi : i.toNat % 256 = (K % 256).toNat)
    {t : Binary64} (ht : Fin64 t) {T δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |T| ≤ 1 / 2 + 1 / 2 ^ 20) (htT : |val t - T| ≤ 4 * u * |T| + δ) :
    Fin64 (nfY m t i) ∧
      |val (nfY m t i) - (((K + 32) % 64 - 32 : ℤ) + T)| ≤
        11 * u * |(((K + 32) % 64 - 32 : ℤ) : ℝ) + T| + 2 * δ + 2 * η := by
  obtain ⟨hj, -⟩ := nf_index hi
  set j : ℤ := (K + 32) % 64 - 32 with hjd
  have hj0 : -32 ≤ j := by have := Int.emod_nonneg (K + 32) (by norm_num : (64 : ℤ) ≠ 0); omega
  have hj1 : j ≤ 31 := by have := Int.emod_lt_of_pos (K + 32) (by norm_num : (0 : ℤ) < 64); omega
  obtain ⟨fj, vj⟩ := cvt64M_exact m (((i + 32#32) &&& 63#32).setWidth 64 - 32#64) (by
    rw [hj]; have : |j| ≤ 32 := abs_le.2 ⟨by omega, by omega⟩
    have : (|j| : ℤ) < 2 ^ 53 := lt_of_le_of_lt this (by norm_num)
    exact_mod_cast this)
  rw [hj] at vj
  have u0 : (0 : ℝ) ≤ u := by positivity
  set Y : ℝ := (j : ℝ) + T with hY
  have hjr0 : (-32 : ℝ) ≤ j := by exact_mod_cast hj0
  have hjr1 : (j : ℝ) ≤ 31 := by exact_mod_cast hj1
  -- `|T| ≤ 2|Y|`
  have hTY : |T| ≤ 2 * |Y| := by
    rcases eq_or_ne j 0 with h0 | h0
    · rw [hY, h0]; push_cast; rw [zero_add]; linarith only [abs_nonneg T]
    · have hj1' : (1 : ℝ) ≤ |(j : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
      have := abs_sub_abs_le_abs_sub (j : ℝ) (-T)
      rw [sub_neg_eq_add, abs_neg, ← hY] at this
      linarith only [this, hj1', hT]
  have h8 : 4 * u * |T| ≤ 8 * u * |Y| := by
    have := mul_le_mul_of_nonneg_left hTY (show 0 ≤ 4 * u by positivity)
    linarith only [this]
  have hjt : |val (cvt64M m (((i + 32#32) &&& 63#32).setWidth 64 - 32#64)) + val t| ≤
      |Y| + (8 * u * |Y| + δ) := by
    rw [vj]
    have := abs_sub_abs_le_abs_sub ((j : ℝ) + val t) Y
    have e : (j : ℝ) + val t - Y = val t - T := by rw [hY]; ring
    rw [e] at this
    linarith only [this, htT, h8]
  have hYb : |Y| ≤ 33 := by
    rw [hY]; refine (abs_add_le _ _).trans ?_
    have : |(j : ℝ)| ≤ 32 := abs_le.2 ⟨by linarith only [hjr0], by linarith only [hjr1]⟩
    linarith only [this, hT]
  obtain ⟨fy, ey⟩ := addM_err m fj ht (hjt.trans (by
    have h := mul_le_mul_of_nonneg_left hYb (show 0 ≤ 8 * u by positivity)
    have h' : 8 * u * 33 ≤ 1 := by rw [nf_u_eq]; norm_num
    have : 8 * u * |Y| ≤ 1 := by linarith only [h, h']
    have h1023 : (35 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num
    linarith only [this, hYb, hδ, h1023]))
  refine ⟨fy, ?_⟩
  unfold nfY
  rw [vj] at ey hjt
  have h2 : 2 * u * |(j : ℝ) + val t| ≤ 2 * u * (|Y| + (8 * u * |Y| + δ)) :=
    mul_le_mul_of_nonneg_left hjt (by positivity)
  have h3 : |(j : ℝ) + val t - Y| ≤ 8 * u * |Y| + δ := by
    have e : (j : ℝ) + val t - Y = val t - T := by rw [hY]; ring
    rw [e]
    linarith only [htT, h8]
  have h4 : 2 * u * (|Y| + (8 * u * |Y| + δ)) ≤ 3 * u * |Y| + δ := by
    have h16 : 16 * u ≤ 1 := by rw [nf_u_eq]; norm_num
    have ha : 16 * u * (u * |Y|) ≤ 1 * (u * |Y|) :=
      mul_le_mul_of_nonneg_right h16 (by positivity)
    have hb : 2 * u * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by rw [nf_u_eq]; norm_num) hδ0
    linarith only [ha, hb]
  have := abs_sub_le (val (ExecFloat.Binary.add
    (cvt64M m (((i + 32#32) &&& 63#32).setWidth 64 - 32#64)) t m)) ((j : ℝ) + val t) Y
  linarith only [this, ey, h2, h3, h4]

/-! ## The quadrant -/

/-- **The quadrant**: with `x = π/128·Y + q·π/2`, the numerator and denominator of each parity are
`±sin x` and `±cos x`. -/
theorem nf_trig {x Y : ℝ} {q : ℤ} (hx : x = Real.pi / 128 * Y + q * (Real.pi / 2)) :
    (q % 2 = 0 → Real.sin (Real.pi / 128 * Y) / Real.cos (Real.pi / 128 * Y) = Real.tan x ∧
      |Real.sin (Real.pi / 128 * Y)| = |Real.sin x| ∧
      |Real.cos (Real.pi / 128 * Y)| = |Real.cos x|) ∧
    (q % 2 = 1 → -Real.cos (Real.pi / 128 * Y) / Real.sin (Real.pi / 128 * Y) = Real.tan x ∧
      |-Real.cos (Real.pi / 128 * Y)| = |Real.sin x| ∧
      |Real.sin (Real.pi / 128 * Y)| = |Real.cos x|) := by
  set w := Real.pi / 128 * Y
  set a := q / 2
  have hσ : |((-1 : ℝ) ^ a)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have hσ0 : ((-1 : ℝ) ^ a) ≠ 0 := zpow_ne_zero _ (by norm_num)
  constructor
  · intro h0
    have hx' : x = w + (a : ℝ) * Real.pi := by
      have hq : q = 2 * a := by omega
      have : (q : ℝ) = 2 * a := by rw [hq]; push_cast; ring
      rw [hx, this]; ring
    have hs : Real.sin x = (-1) ^ a * Real.sin w := by rw [hx', Real.sin_add_int_mul_pi]
    have hc : Real.cos x = (-1) ^ a * Real.cos w := by rw [hx', Real.cos_add_int_mul_pi]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.tan_eq_sin_div_cos, hs, hc, mul_div_mul_left _ _ hσ0]
    · rw [hs, abs_mul, hσ, one_mul]
    · rw [hc, abs_mul, hσ, one_mul]
  · intro h1
    have hx' : x = (w + Real.pi / 2) + (a : ℝ) * Real.pi := by
      have hq : q = 2 * a + 1 := by omega
      have : (q : ℝ) = 2 * a + 1 := by rw [hq]; push_cast; ring
      rw [hx, this]; ring
    have hs : Real.sin x = (-1) ^ a * Real.cos w := by
      rw [hx', Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
    have hc : Real.cos x = (-1) ^ a * -Real.sin w := by
      rw [hx', Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.tan_eq_sin_div_cos, hs, hc, mul_div_mul_left _ _ hσ0, div_neg, neg_div]
    · rw [hs, abs_mul, hσ, one_mul, abs_neg]
    · rw [hc, abs_mul, hσ, one_mul, abs_neg]

/-! ## `x` and `Y` -/

/-- `Y = j + T` and `x = π/128·Y + q·π/2`, with `|Y| ≤ 1/2 + 2^-20 + 32`. -/
theorem nf_Y {x : ℝ} {K : ℤ} (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20) :
    x = Real.pi / 128 * ((((K + 32) % 64 - 32 : ℤ) : ℝ) + (x * (128 / Real.pi) - K)) +
        (((K + 32) / 64 : ℤ) : ℝ) * (Real.pi / 2) ∧
      |(((K + 32) % 64 - 32 : ℤ) : ℝ) + (x * (128 / Real.pi) - K)| ≤ 1 / 2 + 1 / 2 ^ 20 + 32 := by
  have hj : ((K + 32) % 64 - 32 : ℤ) = K - 64 * ((K + 32) / 64) := by omega
  have hj0 := Int.emod_nonneg (K + 32) (by norm_num : (64 : ℤ) ≠ 0)
  have hj1 := Int.emod_lt_of_pos (K + 32) (by norm_num : (0 : ℤ) < 64)
  constructor
  · rw [hj]
    have := Real.pi_pos.ne'
    push_cast
    field_simp
    ring
  · refine (abs_add_le _ _).trans ?_
    have : |(((K + 32) % 64 - 32 : ℤ) : ℝ)| ≤ 32 := by
      rw [← Int.cast_abs]
      have : |(K + 32) % 64 - 32| ≤ 32 := abs_le.2 ⟨by omega, by omega⟩
      exact_mod_cast this
    linarith only [this, hT]

end Mathri.Tan
