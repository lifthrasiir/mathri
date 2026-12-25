/-
The real side of `Mathri.Complex.Log.F64.Near`: how far from `0` the sum `2d + b²` (`small_gap`) and
`2d + d² + b²` (`large_gap`) of binary64 values are unless they vanish, the binary64 points of the unit
circle (`circle`), and the sums of the errors (`small_real`, `terms_le`).
-/
module

public import Mathri.Complex.Log.F64.Sum5
public import Mathri.F64.TwoProd
import Mathri.F64.TwoProdTiny
import Mathri.F64.Split
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64
open Mathri.NoFma (IsMul)

set_option exponentiation.threshold 2000

/-! ## The grid -/

private theorem isMul_1074 {x : ℝ} (h : OnGrid x) : IsMul (-1074) x := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  exact IsMul.mono ⟨m, rfl⟩ he

/-- A nonzero value of the binade `k` is a multiple of `2^(k-52)`. -/
private theorem binade {x : ℝ} (h : OnGrid x) (h0 : x ≠ 0) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ |x| ∧ |x| < 2 ^ (k + 1) ∧ IsMul (k - 52) x := by
  have hx := abs_pos.2 h0
  have h1 := Int.zpow_log_le_self (b := 2) (by norm_num) hx
  have h2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  push_cast at h1 h2
  exact ⟨Int.log 2 |x|, h1, h2, exists_int_of_le h _ h1⟩

private theorem zlt {a b : ℤ} (h : (2 : ℝ) ^ a < 2 ^ b) : a < b :=
  (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h

theorem zle {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem sq_lt_pow {x : ℝ} {k : ℤ} (h : |x| < 2 ^ (k + 1)) : x ^ 2 < 2 ^ (2 * k + 2) := by
  rw [← sq_abs, show 2 * k + 2 = (k + 1) + (k + 1) by ring, zpow_add₀ (by norm_num), ← pow_two]
  exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)

private theorem isMul_sq {K : ℤ} {x : ℝ} (h : IsMul K x) : IsMul (2 * K) (x ^ 2) := by
  rw [pow_two, two_mul]; exact h.mul h

/-- `2d + b²` is `0` or far above `d²`. -/
theorem small_gap {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (hd : |d| < 2 ^ (-120 : ℤ)) :
    2 * d + b ^ 2 = 0 ∨ 2 ^ 10 * d ^ 2 ≤ |2 * d + b ^ 2| := by
  by_cases d0 : d = 0
  · right; rw [d0]; norm_num; exact sq_nonneg b
  obtain ⟨k, k1, k2, kd⟩ := binade gd d0
  have hk : k < -120 := zlt (k1.trans_lt hd)
  have hd2 := sq_lt_pow k2
  by_cases hb : b ^ 2 ≤ |d|
  · right
    have h1 : |d| ≤ |2 * d + b ^ 2| := by
      have a := abs_sub_abs_le_abs_sub (2 * d) (-(b ^ 2))
      rw [abs_mul, abs_two, abs_neg, abs_of_nonneg (sq_nonneg b), sub_neg_eq_add] at a
      linarith only [a, hb]
    refine le_trans ?_ h1
    rw [← sq_abs, pow_two]
    have h3 := mul_le_mul_of_nonneg_right hd.le (abs_nonneg d)
    have h4 : (2 : ℝ) ^ (-120 : ℤ) ≤ 1 / 2 ^ 10 := by norm_num
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg d))
    linarith only [h5]
  · have hb := not_le.1 hb
    have b0 : b ≠ 0 := by rintro rfl; norm_num at hb; linarith only [hb, abs_nonneg d]
    obtain ⟨j, j1, j2, jb⟩ := binade gb b0
    have hj : k < 2 * j + 2 := zlt (k1.trans_lt (hb.trans (sq_lt_pow j2)))
    have m1 : IsMul (k - 105) (2 * d) := by
      have h2 := kd.add kd
      rw [← two_mul] at h2; exact h2.mono (by omega)
    have m2 : IsMul (k - 105) (b ^ 2) := (isMul_sq jb).mono (by omega)
    refine (m1.add m2).ge.imp_right fun h => ?_
    have h1 : (2 : ℝ) ^ 10 * 2 ^ (2 * k + 2) = 2 ^ (2 * k + 12) := by
      rw [show 2 * k + 12 = 10 + (2 * k + 2) by ring, zpow_add₀ (by norm_num) 10]; congr 1
    have h2 := zle (show 2 * k + 12 ≤ k - 105 by omega)
    linarith only [h, h1, h2, hd2]

/-- `2d + d² + b²` is `0` or not far below its terms. -/
theorem large_gap {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (hd : 2 ^ (-120 : ℤ) ≤ |d|)
    (hd1 : |d| ≤ 1) :
    2 * d + d ^ 2 + b ^ 2 = 0 ∨ 8 * (|d| + b ^ 2) ≤ 2 ^ 235 * |2 * d + d ^ 2 + b ^ 2| := by
  have d0 : d ≠ 0 := by
    rintro rfl; rw [abs_zero] at hd; exact absurd hd (not_le.2 (by positivity))
  have hs := sq_nonneg b
  have hds : d ^ 2 ≤ |d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg d) hd1
  have hds0 := sq_nonneg d
  have hda := abs_nonneg d
  by_cases h1 : b ^ 2 ≤ |d| / 2
  · right
    have a := abs_sub_abs_le_abs_sub (2 * d) (-(d ^ 2 + b ^ 2))
    rw [abs_mul, abs_two, abs_neg, abs_of_nonneg (add_nonneg hds0 hs), sub_neg_eq_add,
      ← add_assoc] at a
    linarith only [a, h1, hds, hda, hs]
  by_cases h2 : 4 * |d| ≤ b ^ 2
  · right
    have a := le_abs_self (2 * d + d ^ 2 + b ^ 2)
    have c := neg_abs_le d
    linarith only [a, c, h2, hda, hds0, hs]
  have h1 := not_le.1 h1
  have h2 := not_le.1 h2
  obtain ⟨k, k1, k2, kd⟩ := binade gd d0
  have hk : -120 < k + 1 := zlt (hd.trans_lt k2)
  have hk0 : k < 1 := zlt (k1.trans_lt (hd1.trans_lt (by norm_num)))
  have b0 : b ≠ 0 := by rintro rfl; norm_num at h1; linarith only [h1, hda]
  obtain ⟨j, j1, j2, jb⟩ := binade gb b0
  have hj : k - 1 < 2 * j + 2 := by
    refine zlt (lt_of_le_of_lt ?_ (h1.trans (sq_lt_pow j2)))
    rw [zpow_sub_one₀ (by norm_num)]; linarith only [k1]
  have m1 : IsMul (2 * k - 106) (2 * d) := by
    have h2 := kd.add kd
    rw [← two_mul] at h2; exact h2.mono (by omega)
  have m2 : IsMul (2 * k - 106) (d ^ 2) := (isMul_sq kd).mono (by omega)
  have m3 : IsMul (2 * k - 106) (b ^ 2) := (isMul_sq jb).mono (by omega)
  refine ((m1.add m2).add m3).ge.imp_right fun h => ?_
  have e1 : (2 : ℝ) ^ (k + 1) * 40 ≤ 2 ^ (k + 7) := by
    rw [show k + 7 = (k + 1) + 6 by ring, zpow_add₀ (by norm_num) (k + 1)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have e2 : (2 : ℝ) ^ 235 * 2 ^ (2 * k - 106) = 2 ^ (2 * k + 129) := by
    rw [show 2 * k + 129 = 235 + (2 * k - 106) by ring, zpow_add₀ (by norm_num) 235]; congr 1
  have e3 := zle (show k + 7 ≤ 2 * k + 129 by omega)
  have e4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 235)
  linarith only [e1, e2, e3, e4, h2, k2]

/-! ## The unit circle -/

private theorem four_pow (K : ℕ) : ∀ m n : ℤ, m ^ 2 + n ^ 2 = 4 ^ K → m = 0 ∨ n = 0 := by
  induction K with
  | zero =>
    intro m n h
    by_contra hc
    push Not at hc
    have h1 := Int.one_le_abs hc.1
    have h2 := Int.one_le_abs hc.2
    rw [← sq_abs m, ← sq_abs n] at h
    nlinarith only [h, h1, h2]
  | succ K ih =>
    intro m n h
    have em : ∀ x : ℤ, x ^ 2 % 4 = 0 ∧ x % 2 = 0 ∨ x ^ 2 % 4 = 1 := by
      intro x
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · left
        obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero hx
        exact ⟨by rw [mul_pow]; omega, hx⟩
      · right
        obtain ⟨y, hy⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
        rw [hy, show (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 by ring]; omega
    have hp : (4 : ℤ) ^ (K + 1) = 4 * 4 ^ K := by rw [pow_succ]; ring
    rw [hp] at h
    have hm := em m
    have hn := em n
    obtain ⟨m', hm'⟩ := Int.dvd_of_emod_eq_zero (show m % 2 = 0 by omega)
    obtain ⟨n', hn'⟩ := Int.dvd_of_emod_eq_zero (show n % 2 = 0 by omega)
    have h3 : m' ^ 2 + n' ^ 2 = 4 ^ K := by
      rw [hm', hn'] at h; linarith only [h]
    rcases ih m' n' h3 with h4 | h4
    · left; rw [hm', h4]; rfl
    · right; rw [hn', h4]; rfl

/-- The unit circle has no points with binary64 coordinates off the axes. -/
theorem circle {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (h0 : d ≠ 0) (h1 : |d| ≤ 1)
    (h : 2 * d + d ^ 2 + b ^ 2 = 0) : d = -1 ∧ |b| = 1 := by
  obtain ⟨m, hm⟩ := isMul_1074 gd
  obtain ⟨n, hn⟩ := isMul_1074 gb
  have e1 : 1 + d = ((2 ^ 1074 + m : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by
    rw [hm]; push_cast; rw [add_mul]; congr 1; norm_num
  have hs : (1 + d) ^ 2 + b ^ 2 = 1 := by linear_combination h
  have hi : (2 ^ 1074 + m : ℤ) ^ 2 + n ^ 2 = 4 ^ 1074 := by
    have h2 : (((2 ^ 1074 + m : ℤ) ^ 2 + n ^ 2 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) =
        ((4 ^ 1074 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) := by
      have h3 : ((4 ^ 1074 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) = 1 := by norm_num
      rw [h3, ← hs, e1, hn, Int.cast_add, Int.cast_pow, Int.cast_pow]; ring
    exact_mod_cast mul_right_cancel₀ (by positivity) h2
  rcases four_pow _ _ _ hi with h2 | h2
  · rw [h2, Int.cast_zero, zero_mul] at e1
    have hd : d = -1 := by linarith only [e1]
    refine ⟨hd, ?_⟩
    rw [hd] at hs
    have : |b| ^ 2 = 1 := by rw [sq_abs]; linarith only [hs]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).1 this
  · exfalso
    rw [h2, Int.cast_zero, zero_mul] at hn
    rw [hn] at h
    have : d * (2 + d) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h0 h3
    · rw [show d = -2 by linarith only [h3]] at h1; norm_num at h1

/-! ## The error -/

/-- The branch of a small `d`, on reals. -/
theorem small_real {d2 T1 δ s q r e : ℝ} (hd2 : 0 ≤ d2) (he : 0 ≤ e)
    (hδ : |δ| ≤ 8 * e)
    (hg : T1 = 0 ∨ 2 ^ 10 * d2 ≤ |T1|) (hs : |s - (T1 + δ)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T1 + δ|)
    (hq : |q - d2| ≤ 1 / 2 ^ 53 * d2 + e) (hr : |r - (s + q)| ≤ 1 / 2 ^ 53 * |s + q|) :
    |r - (T1 + d2)| ≤ 9 / 4 * (1 / 2 ^ 53) * |T1 + d2| + 10 * e := by
  have t1 := abs_add_le T1 δ
  have eq : r - (T1 + d2) = (r - (s + q)) + ((s - (T1 + δ)) + (δ + (q - d2))) := by ring
  have h1 := abs_add_le (r - (s + q)) ((s - (T1 + δ)) + (δ + (q - d2)))
  have h2 := abs_add_le (s - (T1 + δ)) (δ + (q - d2))
  have h3 := abs_add_le δ (q - d2)
  have h4 : |s + q| ≤ |T1 + d2| + (|s - (T1 + δ)| + (|δ| + |q - d2|)) := by
    have a := abs_add_le (T1 + d2) ((s - (T1 + δ)) + (δ + (q - d2)))
    rw [show T1 + d2 + ((s - (T1 + δ)) + (δ + (q - d2))) = s + q by ring] at a
    linarith only [a, h2, h3]
  rw [eq]
  have h5 : |T1| ≤ (1 + 1 / 2 ^ 9) * |T1 + d2| ∧ d2 ≤ (1 / 2 ^ 9) * |T1 + d2| ∨
      T1 = 0 ∧ d2 = |T1 + d2| := by
    rcases hg with h | h
    · right; exact ⟨h, by rw [h, zero_add, abs_of_nonneg hd2]⟩
    · left
      have a := abs_sub_abs_le_abs_sub T1 (-d2)
      rw [abs_neg, abs_of_nonneg hd2, sub_neg_eq_add] at a
      constructor <;> linarith only [a, h, hd2]
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · linarith only [h1, h2, h3, h4, h5, h6, hs, hq, hr, hδ, t1, he, hd2]
  · have t1 : |T1 + δ| ≤ |δ| := by rw [h5, zero_add]
    linarith only [h1, h2, h3, h4, h6, hs, hq, hr, hδ, t1, he, hd2]

/-- The passes: the sizes of the terms. -/
theorem terms_le {d b2 p1 p2 e2 δ e : ℝ} (hd1 : |d| ≤ 1) (hb0 : 0 ≤ b2)
    (hd : 2 ^ (-120 : ℤ) ≤ |d|) (hes : e ≤ 1 / 2 ^ 400)
    (hp1 : |p1 - d ^ 2| ≤ 1 / 2 ^ 53 * d ^ 2 + e) (hp2 : |p2 - b2| ≤ 1 / 2 ^ 53 * b2 + e)
    (h2 : p2 + e2 = b2 + δ) (hδ : |δ| ≤ 8 * e) :
    |2 * d| + |p2| + |p1| + |e2| ≤ 8 * (|d| + b2) := by
  have hds : d ^ 2 ≤ |d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg d) hd1
  have a1 := abs_sub_abs_le_abs_sub p1 (d ^ 2)
  have a2 := abs_sub_abs_le_abs_sub p2 b2
  rw [abs_of_nonneg (sq_nonneg d)] at a1
  rw [abs_of_nonneg hb0] at a2
  have a3 : |e2| ≤ |p2 - b2| + |δ| := by
    have := abs_sub δ (p2 - b2)
    rw [show δ - (p2 - b2) = e2 by linarith only [h2]] at this
    linarith only [this]
  have hsm : (1 : ℝ) / 2 ^ 120 = 2 ^ (-120 : ℤ) := by norm_num
  rw [← hsm] at hd
  rw [abs_mul, abs_two]
  linarith only [a1, a2, a3, hds, hp1, hp2, hδ, hes, hd, hb0, abs_nonneg d]

end Mathri.Complex.Log
