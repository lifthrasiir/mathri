/-
Sizes and errors of doubles against a weight: `Wt W m e a A` says that `a` is within `e W` of `A` and `|A| ≤ m W`. One operation adds a rounding, and a
term of `2^-70` for underflow.
-/
module

public import Mathri.Special.F64.Plain
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats

/-- `a` for `A`, of size `m W` and with an error of `e W`. -/
structure Wt (W m e : ℝ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  sz : |A| ≤ m * W
  err : |val a - A| ≤ e * W

/-- A weight that is neither tiny nor huge. -/
structure Wok (W : ℝ) : Prop where
  lo : 1 / 2 ^ 930 ≤ W
  hi : W ≤ 2 ^ 480

variable {W V m e n f A B : ℝ} {a b : Binary64}

theorem Wok.pos (h : Wok W) : 0 < W := lt_of_lt_of_le (by positivity) h.lo

private theorem tinyW (h : Wok W) : 1 / 2 ^ 1000 ≤ 1 / 2 ^ 70 * W := by
  have := mul_le_mul_of_nonneg_left h.lo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 70)
  refine le_trans (le_of_eq ?_) this
  rw [div_mul_div_comm, one_mul, ← pow_add]

theorem Wt.mono (h : Wt W m e a A) (hW : 0 < W) {m' e' : ℝ} (hm : m ≤ m') (he : e ≤ e') : Wt W m' e' a A :=
  ⟨h.fin, h.sz.trans (mul_le_mul_of_nonneg_right hm hW.le), h.err.trans (mul_le_mul_of_nonneg_right he hW.le)⟩

theorem Wt.m0 (h : Wt W m e a A) (hW : 0 < W) : 0 ≤ m := by
  by_contra k; exact absurd ((abs_nonneg _).trans h.sz) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 k) hW))
theorem Wt.e0 (h : Wt W m e a A) (hW : 0 < W) : 0 ≤ e := by
  by_contra k; exact absurd ((abs_nonneg _).trans h.err) (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 k) hW))

/-- A constant or a double taken as it is. -/
theorem Wt.of (fa : Fin64 a) (h : |val a| ≤ m * W) : Wt W m 0 a (val a) := ⟨fa, h, by rw [sub_self, abs_zero, zero_mul]⟩

theorem Wt.neg (h : Wt W m e a A) : Wt W m e (-a) (-A) :=
  ⟨neg_fin h.fin, by rw [abs_neg]; exact h.sz, by rw [val_neg h.fin, show -val a - -A = -(val a - A) by ring, abs_neg]; exact h.err⟩

theorem Wt.wt (h : Wt W m e a A) (hW : 0 < W) (hV : W ≤ V) : Wt V m e a A :=
  ⟨h.fin, h.sz.trans (mul_le_mul_of_nonneg_left hV (h.m0 hW)), h.err.trans (mul_le_mul_of_nonneg_left hV (h.e0 hW))⟩

theorem Wt.mul (h : Wt W m e a A) (k : Wt V n f b B) (hW : 0 < W) (hV : 0 < V) (hWV : Wok (W * V)) {m' e' : ℝ} (hm : m * n ≤ m')
    (he : m * f + n * e + e * f + 1 / 2 ^ 53 * ((m + e) * (n + f)) + 1 / 2 ^ 70 ≤ e') (hs : (m + e) * (n + f) ≤ 2 ^ 500) : Wt (W * V) m' e' (a * b) (A * B) := by
  have m0 := h.m0 hW; have e0 := h.e0 hW; have n0 := k.m0 hV; have f0 := k.e0 hV
  have P := hWV.pos
  obtain ⟨F, E⟩ := mulN h.fin k.fin h.err k.err h.sz k.sz (by
    calc (m * W + e * W) * (n * V + f * V) = (m + e) * (n + f) * (W * V) := by ring
      _ ≤ 2 ^ 500 * 2 ^ 480 := mul_le_mul hs hWV.hi P.le (by positivity)
      _ ≤ 2 ^ 1000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨F, ?_, E.trans ?_⟩
  · rw [abs_mul]
    calc |A| * |B| ≤ m * W * (n * V) := mul_le_mul h.sz k.sz (abs_nonneg _) (by positivity)
      _ = m * n * (W * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hm P.le
  · have t := tinyW hWV
    calc _ ≤ (m * f + n * e + e * f + 1 / 2 ^ 53 * ((m + e) * (n + f)) + 1 / 2 ^ 70) * (W * V) := by
          rw [show (m * f + n * e + e * f + 1 / 2 ^ 53 * ((m + e) * (n + f)) + 1 / 2 ^ 70) * (W * V) =
            m * W * (f * V) + n * V * (e * W) + e * W * (f * V) + 1 / 2 ^ 53 * ((m * W + e * W) * (n * V + f * V)) + 1 / 2 ^ 70 * (W * V) by ring]
          linarith only [t]
      _ ≤ _ := mul_le_mul_of_nonneg_right he P.le

theorem Wt.add (h : Wt W m e a A) (k : Wt W n f b B) (hW : Wok W) {m' e' : ℝ} (hm : m + n ≤ m')
    (he : e + f + 1 / 2 ^ 53 * (m + n + e + f) + 1 / 2 ^ 70 ≤ e') (hs : m + n + e + f ≤ 2 ^ 500) : Wt W m' e' (a + b) (A + B) := by
  have P := hW.pos
  have sz : |A + B| ≤ (m + n) * W := (abs_add_le _ _).trans (by linarith only [h.sz, k.sz])
  obtain ⟨F, E⟩ := addN h.fin k.fin h.err k.err sz (by
    calc (m + n) * W + e * W + f * W = (m + n + e + f) * W := by ring
      _ ≤ 2 ^ 500 * 2 ^ 480 := mul_le_mul hs hW.hi P.le (by positivity)
      _ ≤ 2 ^ 1000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨F, sz.trans (mul_le_mul_of_nonneg_right hm P.le), E.trans ?_⟩
  have t := tinyW hW
  calc _ ≤ (e + f + 1 / 2 ^ 53 * (m + n + e + f) + 1 / 2 ^ 70) * W := by linarith only [t]
    _ ≤ _ := mul_le_mul_of_nonneg_right he P.le

theorem Wt.sub (h : Wt W m e a A) (k : Wt W n f b B) (hW : Wok W) {m' e' : ℝ} (hm : m + n ≤ m')
    (he : e + f + 1 / 2 ^ 53 * (m + n + e + f) + 1 / 2 ^ 70 ≤ e') (hs : m + n + e + f ≤ 2 ^ 500) : Wt W m' e' (a - b) (A - B) := by
  have P := hW.pos
  have sz : |A - B| ≤ (m + n) * W := (abs_sub _ _).trans (by linarith only [h.sz, k.sz])
  obtain ⟨F, E⟩ := subN h.fin k.fin h.err k.err sz (by
    calc (m + n) * W + e * W + f * W = (m + n + e + f) * W := by ring
      _ ≤ 2 ^ 500 * 2 ^ 480 := mul_le_mul hs hW.hi P.le (by positivity)
      _ ≤ 2 ^ 1000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨F, sz.trans (mul_le_mul_of_nonneg_right hm P.le), E.trans ?_⟩
  have t := tinyW hW
  calc _ ≤ (e + f + 1 / 2 ^ 53 * (m + n + e + f) + 1 / 2 ^ 70) * W := by linarith only [t]
    _ ≤ _ := mul_le_mul_of_nonneg_right he P.le

/-- Times a constant. -/
theorem Wt.cmul {c : Binary64} {C : ℝ} (h : Wt W m e a A) (fc : Fin64 c) (hc : |C| ≤ n) (ec : |val c - C| ≤ f) (hW : Wok W) {m' e' : ℝ} (hm : m * n ≤ m')
    (he : m * f + n * e + e * f + 1 / 2 ^ 53 * ((m + e) * (n + f)) + 1 / 2 ^ 70 ≤ e') (hs : (m + e) * (n + f) ≤ 2 ^ 500) : Wt W m' e' (a * c) (A * C) := by
  have := h.mul (V := 1) (b := c) (B := C) ⟨fc, by rwa [mul_one], by rwa [mul_one]⟩ hW.pos one_pos (by rwa [mul_one]) hm he hs
  rwa [mul_one] at this

end Mathri.Special.GammaIncInv.F64
