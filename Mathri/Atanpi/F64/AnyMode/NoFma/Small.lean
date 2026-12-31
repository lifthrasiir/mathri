/-
A product for tiny `atanpi` and `asinpi`. The nearest binary64 number to 1/π is above
it by about 6.2·10⁻¹⁷ relatively. Below 2^-27 this covers the difference between x
and either arc, and the product is still less than an ulp above the target in magnitude.
-/
module

public import Mathri.Atanpi.F64.AnyMode.Mul
public import Mathri.F64.TruncMul
import Mathri.F64.Err
import Mathri.F64.Bits
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open _root_.Real

set_option exponentiation.threshold 2000

private theorem iv_c : Fin64 (ExecFloat.Binary.ofNatBits wIvH : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wIvH : Binary64) = 5734161139222659 / 2 ^ 54 := by
  have c := of_decodes (w := wIvH) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  push_cast at c
  exact c

private theorem iv_range {a v : ℝ} (ha : 0 ≤ a) (hs : a ≤ 1 / 2 ^ 27)
    (he : |a - v| ≤ v / 2 ^ 55) :
    let c := val (ExecFloat.Binary.ofNatBits wIvH : Binary64)
    0 ≤ a * c ∧ a * c ≤ 2 ^ (1023 : ℤ) ∧ v / π ≤ a * c ∧ a * c ≤ v / π + ulp (v / π) := by
  dsimp only
  rw [iv_c.2]
  obtain ⟨l, u⟩ := abs_le.1 he
  have hv : 0 ≤ v := by linarith only [l, u]
  have pl := mul_le_mul_of_nonneg_left pi_gt_d20.le ha
  have pu := mul_le_mul_of_nonneg_left pi_lt_d20.le ha
  refine ⟨by positivity, le_trans (b := 1) (by linarith only [hs]) (by norm_num), ?_, ?_⟩
  · rw [div_le_iff₀ pi_pos]
    linarith only [pl, l, hv]
  · have g := ulp_ge (v / π)
    rw [abs_of_nonneg (div_nonneg hv pi_pos.le),
      show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
    apply le_trans _ (add_le_add_right g _)
    rw [← mul_div_assoc (1 / 2 ^ 53) v π, ← add_div, le_div_iff₀ pi_pos]
    linarith only [pu, u, hv]

/-- With the truncated product, either arc divided by π is faithful even in the
subnormal range. -/
theorem iv_small {G : ℝ → ℝ} (hneg : ∀ t, G (-t) = -G t)
    {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (fx : Fin64 x) (hs : |val x| ≤ 1 / 2 ^ 27)
    (he : |(|val x| - G |val x|)| ≤ G |val x| / 2 ^ 55) :
    let y := truncMul m (ExecFloat.Binary.ofNatBits wIvH) x
    Fin64 y ∧ |val y - G (val x) / π| ≤ ulp (G (val x) / π) := by
  obtain ⟨h0, hb, h1, h2⟩ := iv_range (abs_nonneg _) hs he
  exact truncMul_spec (F := fun t => G t / π) (fun t => by rw [hneg, neg_div])
    hm iv_c.1 fx h0 hb h1 h2

/-- The loose tier may use the same constant directly in the caller's mode.
Allow one ulp for the factor and the arc, then the product rounding. -/
theorem iv_small_lo {G : ℝ → ℝ} (hneg : ∀ t, G (-t) = -G t)
    (m : Mode) {x : Binary64} (fx : Fin64 x) (hs : |val x| ≤ 1 / 2 ^ 27)
    (he : |(|val x| - G |val x|)| ≤ G |val x| / 2 ^ 55) :
    let y := ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wIvH) m
    Fin64 y ∧ |val y - G (val x) / π| ≤ 8 * ulp (G (val x) / π) := by
  obtain ⟨_, hb, h1, h2⟩ := iv_range (abs_nonneg _) hs he
  let c : Binary64 := ExecFloat.Binary.ofNatBits wIvH
  have hc : 0 ≤ val c := by dsimp only [c]; rw [iv_c.2]; positivity
  have h : |val x * val c - G (val x) / π| ≤ ulp (G (val x) / π) := by
    have e : |(|val x| * val c - G |val x| / π)| ≤ ulp (G |val x| / π) := by
      rw [abs_of_nonneg (sub_nonneg.2 h1)]; exact sub_le_iff_le_add'.2 h2
    rcases le_total 0 (val x) with h | h
    · rwa [abs_of_nonneg h] at e
    · rwa [abs_of_nonpos h, neg_mul, hneg, neg_div, ulp_neg, neg_sub_neg, abs_sub_comm] at e
  obtain ⟨fy, hy⟩ := mulM_err m fx iv_c.1 (by rw [abs_mul, abs_of_nonneg hc]; exact hb)
  set v := G (val x) / π
  have g := ulp_ge v
  have e : 2 * η ≤ ulp v := by
    rw [show 2 * η = (2 : ℝ) ^ (-1074 : ℤ) by unfold η; norm_num]
    exact ulp64_ge_min _
  have hv := abs_sub_abs_le_abs_sub (val x * val c) v
  refine ⟨fy, (abs_sub_le _ (val x * val c) _).trans ?_⟩
  rw [u_eq] at hy
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at g
  dsimp only [c] at h hv ⊢
  have aux {r s t a b z : ℝ} (ha : 0 ≤ a) (hz : a / 9007199254740992 ≤ z)
      (ht : t ≤ z) (hb : b - a ≤ s) (hs : s ≤ z)
      (hr : r ≤ 2 * (1 / 9007199254740992) * b + t) : r + s ≤ 8 * z := by
    linarith only [ha, hz, ht, hb, hs, hr]
  exact aux (abs_nonneg v) (by norm_num at g; simpa only [div_eq_mul_inv, one_mul, mul_comm] using g) e hv h hy

theorem iv_small_zero (m : Mode) {x : Binary64} (fx : Fin64 x) (h : val x = 0) :
    truncMul m (ExecFloat.Binary.ofNatBits wIvH) x = x ∧
      ExecFloat.Binary.mul x (ExecFloat.Binary.ofNatBits wIvH) m = x := by
  have h0 := sp64_zero fx h
  have hw := toNatBits_lt64 x
  have e : x = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x) :=
    (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (show ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63 by omega)
    with h | h <;> rw [e, h] <;> cases m <;> decide +kernel

end Mathri.Atanpi.F64.AnyMode
