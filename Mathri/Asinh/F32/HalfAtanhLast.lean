/-
The half-angle kernel of the binary32 `atanh` up to the last number below `1` (`atHalfT`, `atHalfT_spec`).
`atHalf` ends at `1 - 3·2^-24`: on the last two numbers `k` is `24` and `25`, and `1 + 2^k` is not a
binary32. But there `(1 + a)/(1 - a) = 2^k·(1 - 2^-24)` or closer: `s` is `0` for all that matters, and the
numerator is put to `0`.
-/
module

public import Mathri.Asinh.F32.HalfAtanhKer
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Asinh.F32

open Mathri.Log2 (d32)
open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient. -/
def atS (a : Binary32) : Binary32 :=
  let P := haP (atKK (d32 wOne32 + a) (d32 wOne32 - a))
  (if (wordOf a).toNat < 0x3f7ffffe then ExecFloat.Binary.fma a (d32 wOne32 + P) (d32 wOne32 - P) else d32 0) /
    ExecFloat.Binary.fma a (d32 wOne32 - P) (d32 wOne32 + P)

/-- `atanh a`, for `a = |x| < 1`. -/
def atHalfT (c : Nat) (Q : Binary32 → Binary32) (a : Binary32) : Binary32 :=
  haEnd c Q (haK (atKK (d32 wOne32 + a) (d32 wOne32 - a))) (atS a) (atS a)

theorem atHalfT_eq (c : Nat) (Q : Binary32 → Binary32) {a : Binary32} (h : (wordOf a).toNat < 0x3f7ffffe) :
    atHalfT c Q a = atHalf c Q a := by
  unfold atHalfT atS atHalf; simp only [h, ↓reduceIte]

/-- The end of the kernel on `s = 0`. -/
private theorem at_zero {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) {a : Binary32} {k : ℕ}
    (hk : (atKK (d32 wOne32 + a) (d32 wOne32 - a)).toNat = k + 127) (h1 : 23 ≤ k) (h2 : k ≤ 30)
    (hs : atS a = d32 0) (ha : 1 - val a = 2 / 2 ^ k) :
    Fin32 (atHalfT wHalfLn2 Q a) ∧ |val (atHalfT wHalfLn2 Q a) - Real.artanh (val a)| ≤
      (101 / 100 * ε + 39 / 10 * hU) * Real.artanh (val a) := by
  have hU0 := hU_pos
  have hU1 := hU_le
  obtain ⟨C, hC, hC0, hC1, hCe⟩ := half_ln2
  obtain ⟨-, -, fK, vK⟩ := haPK_spec hk (by omega)
  obtain ⟨f0, v0⟩ : Fin32 (d32 0) ∧ val (d32 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact_mod_cast this
  unfold atHalfT
  rw [hs]
  obtain ⟨fi, bi, ei⟩ := haInner hQ le_rfl one_le_two f0 f0 (one_mul _).symm (.inl v0) (by rw [v0]; norm_num)
  have vi : val (ExecFloat.Binary.fma (d32 0 * (d32 0 * d32 0)) (Q (d32 0 * d32 0)) (d32 0)) = 0 := by
    rw [v0, Real.artanh_zero] at ei
    simpa using ei
  have hl := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hk1 : (23 : ℝ) ≤ k := by exact_mod_cast h1
  have c1 : 34 / 100 ≤ (C : ℝ) := by
    have h6 := mul_le_mul_of_nonneg_right hU1 (by linarith only [hl] : 0 ≤ Real.log 2 / 2)
    linarith only [(abs_le.1 hCe).1, h6, hl, hl2]
  have c2 := mul_le_mul_of_nonneg_right hk1 (by linarith only [c1] : (0 : ℝ) ≤ C)
  obtain ⟨fy, ry⟩ := haEnd_spec hC hC0 hC1 fK vK (by omega) fi bi (by
    rw [vi, add_zero]
    refine le_trans ?_ (le_abs_self _)
    exact le_trans (by norm_num) (show (1 : ℝ) ≤ k * C by linarith only [c1, c2]))
  refine ⟨fy, ?_⟩
  generalize val (haEnd wHalfLn2 Q (haK (atKK (d32 wOne32 + a) (d32 wOne32 - a))) (d32 0) (d32 0)) = y at *
  rw [vi, add_zero, Rel, abs_of_pos (by linarith only [c1, c2] : 0 < (k : ℝ) * C)] at ry
  -- the function
  have p : (2 : ℝ) ^ 23 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h1
  have t0 : (0 : ℝ) < 1 / 2 ^ k := by positivity
  have t1 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ 23 := one_div_le_one_div_of_le (by positivity) p
  have hav : val a = 1 - 2 * (1 / 2 ^ k) := by rw [mul_one_div]; linarith only [ha]
  have hA : Real.artanh (val a) = k * Real.log 2 / 2 + Real.log (1 - 1 / 2 ^ k) / 2 := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [hav, t1], by linarith only [hav, t0]⟩]
    have e : (1 + val a) / (1 - val a) = 2 ^ k * (1 - 1 / 2 ^ k) := by
      rw [hav]; field_simp; ring
    rw [e, Real.log_mul (by positivity) (by linarith only [t1] : (0 : ℝ) < 1 - 1 / 2 ^ k).ne', Real.log_pow]
    ring
  have g0 : (0 : ℝ) < 1 - 1 / 2 ^ k := by linarith only [t1]
  have l1 := (Mathri.Real.log_bounds g0).1
  have l2 := (Mathri.Real.log_bounds g0).2
  have l3 : -(1 / 2 ^ 22) ≤ Real.log (1 - 1 / 2 ^ k) := by
    refine le_trans ?_ l1
    have : (1 : ℝ) / (1 - 1 / 2 ^ k) ≤ 1 + 1 / 2 ^ 22 := by
      rw [div_le_iff₀ g0]
      linarith only [t1]
    linarith only [this]
  have m := mul_le_mul_of_nonneg_right hk1 (by linarith only [hl] : 0 ≤ Real.log 2)
  have hF : 79 / 10 ≤ Real.artanh (val a) := by rw [hA]; linarith only [m, hl, l3]
  have hCk := mul_le_mul_of_nonneg_left hCe (Nat.cast_nonneg (α := ℝ) k)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hCk
  have e1 : hU * (k * C) ≤ 1001 / 1000 * hU * (k * (Real.log 2 / 2)) := by
    have h3 : (C : ℝ) ≤ 1001 / 1000 * (Real.log 2 / 2) := by
      have h6 := mul_le_mul_of_nonneg_right (show 31 / 100 * hU ≤ 1 / 1000 by linarith only [hU1])
        (by linarith only [hl] : 0 ≤ Real.log 2 / 2)
      linarith only [(abs_le.1 hCe).2, h6]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) k)) hU0
    linarith only [this]
  have hU2 : 1 / 2 ^ 24 ≤ hU := by unfold hU; norm_num
  have hFU := mul_le_mul_of_nonneg_left hF hU0
  have hG : (k : ℝ) * (Real.log 2 / 2) ≤ Real.artanh (val a) + 1 / 2 ^ 23 := by
    rw [hA]; linarith only [l3]
  have hGU := mul_le_mul_of_nonneg_left hG hU0
  have hUU := mul_le_mul_of_nonneg_left hU1 hU0
  have hεF := mul_nonneg hε0 (by linarith only [hF] : 0 ≤ Real.artanh (val a))
  obtain ⟨r1, r2⟩ := abs_le.1 ry
  obtain ⟨s1, s2⟩ := abs_le.1 hCk
  rw [abs_le]
  constructor <;> linarith only [r1, r2, s1, s2, e1, hFU, hGU, hεF, hA, l2, l3, t0, hU2, hU0, hUU]

/-- **`atanh`'s kernel** on all of `2^-12 ≤ a < 1`. -/
theorem atHalfT_spec {Q : Binary32 → Binary32} {ε : ℝ} (hQ : HalfQ Q ε) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2 ^ 20)
    {a : Binary32} (fa : Fin32 a) (h0 : 1 / 2 ^ 12 ≤ val a) (h1 : val a < 1) :
    Fin32 (atHalfT wHalfLn2 Q a) ∧ |val (atHalfT wHalfLn2 Q a) - Real.artanh (val a)| ≤
      (101 / 100 * ε + 39 / 10 * hU) * Real.artanh (val a) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have hw := bits32_lt a
  have hm : ExecFloat.Binary.toNatBits a % 2 ^ 31 = ExecFloat.Binary.toNatBits a := by
    refine Nat.mod_eq_of_lt ?_
    by_contra hc
    have := (F32.val_word_sign a fa).2.1 (by omega)
    linarith only [this, a0]
  have w1 : ExecFloat.Binary.toNatBits a < 0x3f800000 := by
    by_contra hc
    obtain ⟨-, c2, c3⟩ := word_cmp32 fa (c := 0x3f800000) (by norm_num)
    rw [hm, show wordAbs32 0x3f800000 = 1 by unfold wordAbs32; norm_num, abs_of_pos a0] at c2 c3
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hc) with h | h
    · linarith only [c3 h, h1]
    · linarith only [c2 h.symm, h1]
  by_cases h : ExecFloat.Binary.toNatBits a < 0x3f7ffffe
  · rw [atHalfT_eq _ _ (by rw [wordOf_toNat]; exact h)]
    refine atHalf_spec hQ hε0 hε fa h0 ?_
    obtain ⟨c1, c2, -⟩ := word_cmp32 fa (c := 0x3f7ffffd) (by norm_num)
    rw [hm, show wordAbs32 0x3f7ffffd = 1 - 3 / 2 ^ 24 by unfold wordAbs32; norm_num, abs_of_pos a0] at c1 c2
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · exact (c1 h).le
    · exact (c2 h).le
  · have ea : ∀ n, ExecFloat.Binary.toNatBits a = n → a = ExecFloat.Binary.ofNatBits n := fun n h => by
      rw [← h, ExecFloat.Binary.ofNatBits_toNatBits]
    rcases (show ExecFloat.Binary.toNatBits a = 0x3f7ffffe ∨ ExecFloat.Binary.toNatBits a = 0x3f7fffff by omega) with h | h
    · have v := (word_cmp32 fa (c := 0x3f7ffffe) (by norm_num)).2.1 (by rw [hm]; exact h)
      rw [abs_of_pos a0] at v
      have e := ea _ h
      refine at_zero (k := 24) hQ hε0 (by rw [e]; decide +kernel) (by norm_num) (by norm_num)
        (by rw [e]; decide +kernel) ?_
      rw [v]; unfold wordAbs32; norm_num
    · have v := (word_cmp32 fa (c := 0x3f7fffff) (by norm_num)).2.1 (by rw [hm]; exact h)
      rw [abs_of_pos a0] at v
      have e := ea _ h
      refine at_zero (k := 25) hQ hε0 (by rw [e]; decide +kernel) (by norm_num) (by norm_num)
        (by rw [e]; decide +kernel) ?_
      rw [v]; unfold wordAbs32; norm_num

end Mathri.Asinh.F32
