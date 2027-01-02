/-
For `Mathri.Special.Deg.F32.IN.AnyModeFma`: the row kernels of `sinpif` and `tanpif` at an argument that is
only near the reduced one, and their values at the zeros.
-/
module

public import Mathri.Sin.F32.AnyMode.Row
public import Mathri.Tan.F32.AnyMode.Row
public import Mathri.F32.TruncEnds
import Mathri.F64.Mode
import Mathri.F64.ModeDiv
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Deg.F32.IN.AnyMode

open Mathri.IR Mathri.F64 Mathri.Sin.Row Mathri.Tan.Row FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (truncOK)

/-! ## The error of the value -/

/-- Moving the argument of `sin(π(j/N + ·))` by a relative `δ`, for a reduced argument `ρ`. -/
private theorem sin_near {N : ℕ} (hN : N = 64 ∨ N = 128) (j : ℤ) {ρ r δ : ℝ}
    (hρ : |ρ| ≤ 1 / (2 * N) + 1 / 2 ^ 20 / N) (δ0 : 0 ≤ δ) (hr : |r - ρ| ≤ δ * |ρ|) :
    |Real.sin (Real.pi * (j / N + r)) - Real.sin (Real.pi * (j / N + ρ))| ≤
      4 * δ * |Real.sin (Real.pi * (j / N + ρ))| := by
  have hp := Real.pi_pos
  have hN0 : (0 : ℝ) < N := by rcases hN with h | h <;> rw [h] <;> norm_num
  have hN128 : (N : ℝ) ≤ 128 := by rcases hN with h | h <;> rw [h] <;> norm_num
  have hρ1 : |ρ| ≤ 3 / 5 * (1 / N) := by
    refine hρ.trans ?_
    rw [show (1 : ℝ) / (2 * N) + 1 / 2 ^ 20 / N = (1 / 2 + 1 / 2 ^ 20) * (1 / N) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have h1N : (1 : ℝ) / N ≤ 1 / 64 := by
    rcases hN with h | h <;> rw [h] <;> norm_num
  have two : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → 2 * t ≤ Real.sin (Real.pi * t) := fun t t0 t1 => by
    have := Real.mul_le_sin (mul_nonneg hp.le t0) (by
      have := mul_le_mul_of_nonneg_left t1 hp.le; linarith only [this])
    rwa [show 2 / Real.pi * (Real.pi * t) = 2 * t by field_simp] at this
  -- the sine is at least `|ρ|`
  have key : |ρ| ≤ |Real.sin (Real.pi * (j / N + ρ))| := by
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN0
    set q := j / (N : ℤ) with hq
    set s := j % (N : ℤ) with hs
    have hs0 : 0 ≤ s := Int.emod_nonneg _ hN'.ne'
    have hs1 : s < N := Int.emod_lt_of_pos _ hN'
    have ej : (j : ℝ) = (N : ℝ) * q + s := by exact_mod_cast (Int.mul_ediv_add_emod j N).symm
    have e : Real.pi * (j / N + ρ) = Real.pi * (s / N + ρ) + q * Real.pi := by
      rw [ej]; field_simp; ring
    rw [e, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases hs0.eq_or_lt with h | h
    · rw [← h, Int.cast_zero, zero_div, zero_add]
      have hab : |Real.sin (Real.pi * ρ)| = |Real.sin (Real.pi * |ρ|)| := by
        rcases abs_cases ρ with ⟨e, -⟩ | ⟨e, -⟩
        · rw [e]
        · rw [e, mul_neg, Real.sin_neg, abs_neg]
      rw [hab]
      refine le_trans ?_ (le_abs_self _)
      have := two |ρ| (abs_nonneg _) (le_trans hρ1 (by linarith only [h1N]))
      linarith only [this, abs_nonneg ρ]
    · set t := (s : ℝ) / N + ρ with ht
      have hsl : (1 : ℝ) / N ≤ s / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Int.add_one_le_iff.2 h) hN0.le
      have hsu : (s : ℝ) / N ≤ 1 - 1 / N := by
        rw [le_sub_iff_add_le, ← add_div, div_le_one hN0]
        exact_mod_cast Int.add_one_le_iff.2 hs1
      have hb := abs_le.1 hρ1
      refine le_trans ?_ (le_abs_self _)
      rcases le_or_gt t (1 / 2) with h2 | h2
      · have := two t (by rw [ht]; linarith only [hb.1, hsl, h1N, (by positivity : (0 : ℝ) < 1 / N)]) h2
        rw [ht] at this ⊢
        linarith only [this, hsl, hb.1, hρ1, (by positivity : (0 : ℝ) < 1 / N)]
      · have := two (1 - t) (by
          rw [ht]; linarith only [hb.2, hsu, (by positivity : (0 : ℝ) < 1 / N)])
          (by linarith only [h2])
        rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at this
        rw [ht] at this ⊢
        linarith only [this, hsu, hb.2, hρ1, (by positivity : (0 : ℝ) < 1 / N)]
  have h := Real.lipschitzWith_sin.dist_le_mul (Real.pi * (j / N + r)) (Real.pi * (j / N + ρ))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
    show Real.pi * (j / N + r) - Real.pi * (j / N + ρ) = Real.pi * (r - ρ) by ring, abs_mul,
    abs_of_pos hp] at h
  refine h.trans ?_
  have := mul_le_mul Real.pi_le_four (hr.trans (mul_le_mul_of_nonneg_left key δ0)) (abs_nonneg _)
    (by norm_num)
  exact this.trans_eq (by ring)

/-- The row kernel of the sine at `ρ` off a zero: within `2^-45`. -/
theorem sin_row (m : Mode) {i8 : BitVec 32} {j : ℕ} (hi : i8.toNat = 8 * j) (hj : j < 128) {K : ℤ}
    (hjK : (j : ℤ) % 128 = K % 128) {ρ : ℝ} {r : Binary64} (fr : Fin64 r)
    (hρ : |ρ| ≤ 1 / 128 + 1 / 2 ^ 26) (hr : |val r - ρ| ≤ 1 / 2 ^ 50 * |ρ|) {F : ℝ}
    (hlo : 1 / 2 ^ 120 ≤ |F|)
    (hFs : F = Real.sin (Real.pi * (K / 64 + ρ))) :
    Fin64 (ksinM m i8 r) ∧ |val (ksinM m i8 r) - F| ≤ 1 / 2 ^ 45 * |F| := by
  have hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val r) ρ
    linarith only [this, hr, hρ, abs_nonneg ρ]
  obtain ⟨fv, ev⟩ := ksinM_err m hi hj fr hrb
  refine ⟨fv, ?_⟩
  have e : Real.sin (Real.pi * (j / 64 + val r)) = Real.sin (Real.pi * (K / 64 + val r)) := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (j : ℤ) = K + 128 * q := ⟨((j : ℤ) - K) / 128, by omega⟩
    have hq' : (j : ℝ) = K + 128 * q := by exact_mod_cast hq
    rw [show Real.pi * (j / 64 + val r) = Real.pi * (K / 64 + val r) + q * (2 * Real.pi) by
      rw [hq']; ring, Real.sin_add_int_mul_two_pi]
  rw [e] at ev
  have n := sin_near (N := 64) (.inl rfl) K (ρ := ρ) (r := val r) (δ := 1 / 2 ^ 50)
    (hρ.trans (by norm_num)) (by positivity) hr
  rw [show ((64 : ℕ) : ℝ) = 64 by norm_num, ← hFs] at n
  set S := Real.sin (Real.pi * (K / 64 + val r))
  have hS : |S| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub S F
    linarith only [this, n, abs_nonneg F]
  have hη : 200 * η ≤ 1 / 2 ^ 600 := by
    unfold η
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-608 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 2 ^ 600 = 256 * 2 ^ (-608 : ℤ) by norm_num]
    linarith only [this, (by positivity : (0 : ℝ) ≤ 2 ^ (-608 : ℤ))]
  have t := abs_sub_le (val (ksinM m i8 r)) S F
  linarith only [t, ev, n, hS, hη, hlo]

/-- The row kernel of the tangent at `ρ` off its zeros and poles: within `2^-45`. -/
theorem tan_row (m : Mode) {i4 : BitVec 32} {j : ℕ} (hi : i4.toNat = 4 * j) (hj : j < 128) {K : ℤ}
    (hjK : (j : ℤ) % 128 = K % 128) {ρ : ℝ} {r : Binary64} (fr : Fin64 r)
    (hρ : |ρ| ≤ 1 / 256 + 1 / 2 ^ 27) (hr : |val r - ρ| ≤ 1 / 2 ^ 50 * |ρ|) {F : ℝ}
    (hF : F = Real.tan (Real.pi * (K / 128 + ρ))) (hlo : 1 / 2 ^ 120 ≤ |F|)
    (hc : 1 / 2 ^ 25 ≤ |Real.cos (Real.pi * (K / 128 + ρ))|) :
    Fin64 (ktanM m i4 r) ∧ |val (ktanM m i4 r) - F| ≤ 1 / 2 ^ 45 * |F| := by
  have hrb : |val r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16 := by
    have := abs_sub_abs_le_abs_sub (val r) ρ
    linarith only [this, hr, hρ, abs_nonneg ρ]
  have hρ' : |ρ| ≤ 1 / (2 * (128 : ℕ)) + 1 / 2 ^ 20 / (128 : ℕ) := hρ.trans (by norm_num)
  have ns := sin_near (N := 128) (.inr rfl) K (ρ := ρ) (r := val r) (δ := 1 / 2 ^ 50) hρ'
    (by positivity) hr
  have nc := sin_near (N := 128) (.inr rfl) (K + 64) (ρ := ρ) (r := val r) (δ := 1 / 2 ^ 50) hρ'
    (by positivity) hr
  have shift : ∀ t : ℝ, Real.sin (Real.pi * (((K + 64 : ℤ) : ℝ) / (128 : ℕ) + t)) =
      Real.cos (Real.pi * (K / 128 + t)) := fun t => by
    rw [← Real.sin_add_pi_div_two]
    congr 1
    push_cast; ring
  rw [shift, shift] at nc
  rw [show ((128 : ℕ) : ℝ) = 128 by norm_num] at ns
  set S := Real.sin (Real.pi * (K / 128 + ρ)) with hS
  set C := Real.cos (Real.pi * (K / 128 + ρ)) with hC
  set S' := Real.sin (Real.pi * (K / 128 + val r)) with hS'
  set C' := Real.cos (Real.pi * (K / 128 + val r)) with hC'
  have hFq : F = S / C := by rw [hF, Real.tan_eq_sin_div_cos]
  have hC0 : 0 < |C| := lt_of_lt_of_le (by positivity) hc
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hc1 : 1 / 2 * |C| ≤ |C'| := by
    have := abs_sub_abs_le_abs_sub C C'; rw [abs_sub_comm] at this
    linarith only [this, nc, abs_nonneg C]
  have hc26 : 1 / 2 ^ 26 ≤ |C'| := by linarith only [hc1, hc]
  have hC'0 : C' ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hc26)
  -- the tangent at `r`
  have hT : |S' / C' - F| ≤ 1 / 2 ^ 46 * |F| := by
    have e : (S' / C' - F) * C' = (S' - S) - F * (C' - C) := by
      rw [hFq]; field_simp; ring
    have hSF : |S| = |F| * |C| := by rw [hFq, abs_div]; field_simp
    have h1 : |S' / C' - F| * |C'| ≤ 8 / 2 ^ 50 * |F| * |C| := by
      rw [← abs_mul, e]
      refine (abs_sub _ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left nc (abs_nonneg F)
      rw [← abs_mul] at h2
      rw [hSF] at ns
      linarith only [ns, h2]
    have h3 : |S' / C' - F| * (1 / 2 * |C|) ≤ 8 / 2 ^ 50 * |F| * |C| :=
      (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)).trans h1
    have h4 : |S' / C' - F| * (1 / 2) ≤ 8 / 2 ^ 50 * |F| := by
      refine le_of_mul_le_mul_right ?_ hC0
      rw [mul_assoc]; exact h3
    linarith only [h4, abs_nonneg F]
  have hF27 : |F| ≤ 2 ^ 25 := by
    rw [hFq, abs_div, div_le_iff₀ hC0]
    have := Real.abs_sin_le_one (Real.pi * (K / 128 + ρ))
    rw [← hS] at this
    linarith only [this, hc]
  have hT' : |S' / C'| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (S' / C') F
    linarith only [this, hT, abs_nonneg F]
  have e : Real.tan (Real.pi * (j / 128 + val r)) = S' / C' ∧
      |Real.cos (Real.pi * (j / 128 + val r))| = |C'| := by
    obtain ⟨q, hq⟩ : ∃ q : ℤ, (j : ℤ) = K + 128 * q := ⟨((j : ℤ) - K) / 128, by omega⟩
    have hq' : (j : ℝ) = K + 128 * q := by exact_mod_cast hq
    have ea : Real.pi * (j / 128 + val r) = Real.pi * (K / 128 + val r) + q * Real.pi := by
      rw [hq']; ring
    rw [ea, Real.tan_add_int_mul_pi, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one,
      one_zpow, one_mul]
    exact ⟨Real.tan_eq_sin_div_cos _, rfl⟩
  obtain ⟨fv, ev⟩ := ktanM_err m hi hj fr hrb (T := S' / C') (c := Real.cos (Real.pi * (j / 128 + val r)))
    e.1.symm rfl (by rw [e.2]; exact le_trans (by norm_num) hc26)
    (le_trans hT' (le_trans (by linarith only [hF27] : 2 * |F| ≤ 2 ^ 26) (by norm_num)))
  rw [e.2] at ev
  refine ⟨fv, ?_⟩
  have hsmall : 1 / 2 ^ 199 * ((1 + |S' / C'|) / |C'|) ≤ 1 / 2 ^ 51 * |F| := by
    have h1 : (1 + |S' / C'|) / |C'| ≤ (1 + 2 * |F|) * 2 ^ 26 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hc26)]
      have := mul_le_mul_of_nonneg_left hc26
        (show (0 : ℝ) ≤ (1 + 2 * |F|) * 2 ^ 26 by positivity)
      linarith only [hT', this]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    linarith only [hlo, abs_nonneg F]
  have t := abs_sub_le (val (ktanM m i4 r)) (S' / C') F
  linarith only [t, ev, hsmall, hT, hT', abs_nonneg F]

/-! ## The zeros -/

/-- The rows of the zeros at `±0` give zeros, in one mode. -/
noncomputable def rowOK (m : Mode) : Bool := [0, 2 ^ 63].all fun z =>
  [0#32, 512#32].all (fun i =>
    ExecFloat.Binary.toNatBits (ksinM m i (ExecFloat.Binary.ofNatBits z)) % 2 ^ 63 == 0) &&
  ExecFloat.Binary.toNatBits (ktanM m 0#32 (ExecFloat.Binary.ofNatBits z)) % 2 ^ 63 == 0

/-! By evaluation, a theorem for each mode: Lean checks them in parallel. -/

private theorem row_n : rowOK .nearest = true := by decide +kernel
private theorem row_a : rowOK .nearestAway = true := by decide +kernel
private theorem row_z : rowOK .towardZero = true := by decide +kernel
private theorem row_u : rowOK .up = true := by decide +kernel
private theorem row_d : rowOK .down = true := by decide +kernel
private theorem row_w : rowOK .away = true := by decide +kernel

theorem row_zero (m : Mode) : rowOK m = true := by
  cases m
  exacts [row_n, row_a, row_z, row_u, row_d, row_w]

/-- The test fails on a zero. -/
theorem truncOK_zero (v : Binary64) (h : ExecFloat.Binary.toNatBits v % 2 ^ 63 == 0) :
    truncOK 0x200#32 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) = false := by
  have h' := eq_of_beq h
  have hb := toNatBits_lt64 v
  have : ExecFloat.Binary.toNatBits v = 0 ∨ ExecFloat.Binary.toNatBits v = 2 ^ 63 := by omega
  rcases this with e | e <;> rw [e] <;> decide

end Mathri.Special.Deg.F32.IN.AnyMode
