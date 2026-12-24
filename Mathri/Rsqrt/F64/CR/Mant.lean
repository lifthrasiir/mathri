/-
The mantissa test of a sum `p + t` near a real `y`: whether `p + t` and `y` round alike to nearest,
read off the word of the correction `t` alone (`mant_round`).

With `2^E ≤ p` the binary64 values and midpoints near `p` lie at `p + N·2^(E-54)`, `N` an integer
(quarters of an ulp, because the binade below `p = 2^E` has half the ulp). If `p + t` and `y` are
within `2^(E-97)` and round apart, such a point lies between them, and `t` is within `2^(E-97)` of
`N·2^(E-54)`. When `|t| < 2^(E-50)` that number is a multiple of an eighth of `t`'s binade, so its
word ends in 49 zeros, and the word of `t` is within 1024 of it modulo `2^49`. The test

    (bits(t) + 1024) mod 2^49 ≥ 2048

excludes this. Below `2^(E-55)` no test is needed: both round to `p` (`rn_eq_of_near`).
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Bits
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test on the word of the correction. -/
def mantOk (t : Binary64) : Prop :=
  2048 ≤ (ExecFloat.Binary.toNatBits t + 1024) % 2 ^ 49

private theorem onGrid_two_zpow {E : ℤ} (hE : -1074 ≤ E) : OnGrid ((2 : ℝ) ^ E) :=
  ⟨1, E, by norm_num, by norm_num, hE⟩

/-- A real within `2^(E-54)` of a binary64 `p ≥ 2^E` rounds to `p`. -/
theorem rn_eq_of_near {p z : ℝ} {E : ℤ} (hE : -1000 ≤ E) (hp : OnGrid p) (h1 : (2 : ℝ) ^ E ≤ p)
    (hz : |z - p| < 2 ^ (E - 54)) : Model.roundAt fmt z = p := by
  have hq := two_zpow_pos (E - 54)
  have e1 : (2 : ℝ) ^ (E - 1) = 2 ^ 53 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e0 : (2 : ℝ) ^ E = 2 ^ 54 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (E - 1 - 52) = 2 * 2 ^ (E - 54) := by
    rw [show E - 1 - 52 = E - 54 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hz' := abs_lt.1 hz
  have hz1 : (2 : ℝ) ^ (E - 1) ≤ z := by
    rw [e1]; rw [e0] at h1; norm_num at h1 ⊢; linarith only [h1, hz'.1, hq]
  have hr1 : (2 : ℝ) ^ (E - 1) ≤ Model.roundAt fmt z := rn_ge (onGrid_two_zpow (by omega)) hz1
  have hp0 := two_zpow_pos (E - 1)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_roundAt z) (E - 1)
    (by rwa [abs_of_pos (hp0.trans_le hr1)])
  have hpE : (2 : ℝ) ^ (E - 1) ≤ p :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h1
  obtain ⟨n, hn⟩ := exists_int_of_le hp (E - 1) (by rwa [abs_of_pos (hp0.trans_le hpE)])
  have hd := abs_le.1 ((round_nearest hp z).trans (by rw [abs_sub_comm]))
  have hd' := round_nearest hp z
  have h3 : |Model.roundAt fmt z - p| < 2 ^ (E - 1 - 52) := by
    have : Model.roundAt fmt z - p = (Model.roundAt fmt z - z) + (z - p) := by ring
    rw [this, e2]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_sub_comm p z] at hd'
    linarith only [hd', hz]
  rw [hm, hn, ← sub_mul, abs_mul, abs_of_pos (two_zpow_pos _)] at h3
  have h4 : |((m - n : ℤ) : ℝ)| < 1 := by
    push_cast
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (two_zpow_pos (E - 1 - 52)).le
  have h5 : |m - n| < 1 := by rw [← Int.cast_abs] at h4; exact_mod_cast h4
  have h6 : m = n := by rw [Int.abs_lt_one_iff] at h5; omega
  rw [hm, hn, h6]

/-- Two reals from `2^(E-1)` up that round apart have a multiple of `2^(E-54)` between them. -/
theorem exists_mid {a b : ℝ} {E : ℤ} (hE : -1000 ≤ E) (hab : a ≤ b) (ha : (2 : ℝ) ^ (E - 1) ≤ a)
    (hne : Model.roundAt fmt a ≠ Model.roundAt fmt b) :
    ∃ n : ℤ, a ≤ n * 2 ^ (E - 54) ∧ (n : ℝ) * 2 ^ (E - 54) ≤ b := by
  have hlt : Model.roundAt fmt a < Model.roundAt fmt b :=
    lt_of_le_of_ne (Model.roundAt_mono fmt hab) hne
  have hp0 := two_zpow_pos (E - 1)
  have hg := onGrid_two_zpow (E := E - 1) (by omega)
  have ra : (2 : ℝ) ^ (E - 1) ≤ Model.roundAt fmt a := rn_ge hg ha
  have rb : (2 : ℝ) ^ (E - 1) ≤ Model.roundAt fmt b := rn_ge hg (ha.trans hab)
  obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_roundAt a) (E - 1)
    (by rwa [abs_of_pos (hp0.trans_le ra)])
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAt b) (E - 1)
    (by rwa [abs_of_pos (hp0.trans_le rb)])
  have e2 : (2 : ℝ) ^ (E - 1 - 52) = 2 * 2 ^ (E - 54) := by
    rw [show E - 1 - 52 = E - 54 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hmid : ((m + n : ℤ) : ℝ) * 2 ^ (E - 54) =
      (Model.roundAt fmt a + Model.roundAt fmt b) / 2 := by
    rw [hm, hn, e2]; push_cast; ring
  refine ⟨m + n, ?_, ?_⟩
  · rw [hmid]
    by_contra hc
    have hd := round_nearest (onGrid_roundAt b) a
    rw [abs_of_neg (by linarith only [hc, hlt])] at hd
    have := abs_lt.2 (⟨by linarith only [hc, hlt], by linarith only [hc, hlt]⟩ :
      -(a - Model.roundAt fmt a) < Model.roundAt fmt b - a ∧
        Model.roundAt fmt b - a < a - Model.roundAt fmt a)
    linarith only [this, hd]
  · rw [hmid]
    by_contra hc
    have hd := round_nearest (onGrid_roundAt a) b
    rw [abs_of_pos (by linarith only [hc, hlt])] at hd
    have := abs_lt.2 (⟨by linarith only [hc, hlt], by linarith only [hc, hlt]⟩ :
      -(Model.roundAt fmt b - b) < Model.roundAt fmt a - b ∧
        Model.roundAt fmt a - b < Model.roundAt fmt b - b)
    linarith only [this, hd]

/-- **The word of a tested correction**: `|t|` is `2^(e-39)` away from the multiples of `2^e`, an
eighth of its binade. -/
theorem mant_cell {t : Binary64} (ft : Fin64 t) (hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val t|)
    (ok : mantOk t) : ∃ (e : ℤ) (j : ℕ), (2 : ℝ) ^ (e + 3) ≤ |val t| ∧ |val t| < 2 ^ (e + 4) ∧
      (j : ℝ) * 2 ^ e + 2 ^ (e - 39) ≤ |val t| ∧ |val t| ≤ ((j : ℝ) + 1) * 2 ^ e - 2 ^ (e - 39) := by
  have hw : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits t % 2 ^ 63 := by
    by_contra h
    exact absurd (abs_val_lt_of_word (x := t) (by omega)) (not_lt.2 hn)
  obtain ⟨-, h2, -⟩ := word_cmp ft hw
  have hv := h2 rfl
  unfold mantOk at ok
  generalize ExecFloat.Binary.toNatBits t = W at ok hw hv
  have ok' : 1024 ≤ W % 2 ^ 63 % 2 ^ 49 ∧ W % 2 ^ 63 % 2 ^ 49 + 1024 ≤ 2 ^ 49 := by omega
  generalize W % 2 ^ 63 = w at ok' hw hv
  obtain ⟨b1, b2⟩ := wordAbs_bounds w
  rw [← hv] at b1 b2
  refine ⟨((w / 2 ^ 52 : ℕ) : ℤ) - 1026, 8 + w % 2 ^ 52 / 2 ^ 49, ?_, ?_, ?_, ?_⟩
  · rwa [show ((w / 2 ^ 52 : ℕ) : ℤ) - 1026 + 3 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1023 by ring]
  · rwa [show ((w / 2 ^ 52 : ℕ) : ℤ) - 1026 + 4 = ((w / 2 ^ 52 : ℕ) : ℤ) - 1022 by ring]
  all_goals
    rw [hv]; unfold wordAbs
    have e1 : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1026) =
        2 ^ 49 * 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have e2 : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1026 - 39) =
        2 ^ 10 * 2 ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [e1, e2]
    have hq := two_zpow_pos (((w / 2 ^ 52 : ℕ) : ℤ) - 1075)
    generalize (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1075) = q at hq
  · have hN : (8 + w % 2 ^ 52 / 2 ^ 49) * 2 ^ 49 + 2 ^ 10 ≤ 2 ^ 52 + w % 2 ^ 52 := by omega
    have hR : (((8 + w % 2 ^ 52 / 2 ^ 49 : ℕ) : ℝ) * 2 ^ 49 + 2 ^ 10) ≤
        ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by exact_mod_cast hN
    have := mul_le_mul_of_nonneg_right hR hq.le
    linarith only [this]
  · have hN : 2 ^ 52 + w % 2 ^ 52 + 2 ^ 10 ≤ (8 + w % 2 ^ 52 / 2 ^ 49 + 1) * 2 ^ 49 := by omega
    have hR : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) + 2 ^ 10 ≤
        (((8 + w % 2 ^ 52 / 2 ^ 49 : ℕ) : ℝ) + 1) * 2 ^ 49 := by exact_mod_cast hN
    have := mul_le_mul_of_nonneg_right hR hq.le
    linarith only [this]

/-- No multiple of `2^e` lies within `2^(e-39)` of a tested `t`. -/
private theorem far_of_cell {T : ℝ} {e : ℤ} {j : ℕ}
    (h1 : (j : ℝ) * 2 ^ e + 2 ^ (e - 39) ≤ |T|)
    (h2 : |T| ≤ ((j : ℝ) + 1) * 2 ^ e - 2 ^ (e - 39)) (L : ℤ) :
    2 ^ (e - 39) ≤ |(L : ℝ) * 2 ^ e - T| := by
  have hq := two_zpow_pos e
  have hd := two_zpow_pos (e - 39)
  have h3 := abs_abs_sub_abs_le_abs_sub ((L : ℝ) * 2 ^ e) T
  refine le_trans ?_ h3
  rw [abs_mul, abs_of_pos hq, ← Int.cast_abs]
  rcases le_or_gt |L| (j : ℤ) with h | h
  · have : ((|L| : ℤ) : ℝ) ≤ j := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hq.le
    exact le_trans (by linarith only [this, h1]) (neg_le_abs _)
  · have : (j : ℝ) + 1 ≤ ((|L| : ℤ) : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right this hq.le
    exact le_trans (by linarith only [this, h2]) (le_abs_self _)

/-- **The mantissa test.** A tested correction `t`, below four ulps of `p`, whose sum with `p` is
within `2^(E-97)` of `y`: `p + t` and `y` round alike. -/
theorem mant_round {p y : ℝ} {t : Binary64} {E : ℤ} (hE : -900 ≤ E) (hp : OnGrid p)
    (h1 : (2 : ℝ) ^ E ≤ p) (ft : Fin64 t) (ht : |val t| < 2 ^ (E - 50))
    (hy : |p + val t - y| < 2 ^ (E - 97)) (ok : mantOk t) :
    Model.roundAt fmt (p + val t) = Model.roundAt fmt y := by
  have hq := two_zpow_pos (E - 54)
  have e97 : (2 : ℝ) ^ (E - 97) ≤ 2 ^ (E - 54) / 4 := by
    rw [show (2 : ℝ) ^ (E - 54) / 4 = 2 ^ (E - 56) by
      rw [show E - 54 = E - 56 + 2 by ring, zpow_add₀ (by norm_num)]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have e55 : (2 : ℝ) ^ (E - 55) = 2 ^ (E - 54) / 2 := by
    rw [show E - 54 = E - 55 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hy' := abs_lt.1 hy
  rcases lt_or_ge |val t| (2 ^ (E - 55)) with hs | hs
  · have hs' := abs_lt.1 hs
    rw [rn_eq_of_near (by omega) hp h1 (z := p + val t)
        (by rw [abs_lt]; constructor <;> linarith only [hs'.1, hs'.2, e55, hq]),
      rn_eq_of_near (by omega) hp h1 (z := y)
        (by rw [abs_lt]; constructor <;> linarith only [hs'.1, hs'.2, e55, hq, hy'.1, hy'.2, e97])]
  by_contra hne
  obtain ⟨e, j, c1, c2, c3, c4⟩ := mant_cell ft
    ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hs) ok
  have he1 : e + 3 < E - 50 := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 (c1.trans_lt ht)
  have he2 : E - 55 < e + 4 := (zpow_lt_zpow_iff_right₀ (by norm_num)).1 (hs.trans_lt c2)
  -- the point between them
  have e50 : (2 : ℝ) ^ (E - 50) = 16 * 2 ^ (E - 54) := by
    rw [show E - 50 = E - 54 + 4 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  have e0 : (2 : ℝ) ^ E = 2 ^ 54 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e1 : (2 : ℝ) ^ (E - 1) = 2 ^ 53 * 2 ^ (E - 54) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have ht' := abs_lt.1 ht
  have la : (2 : ℝ) ^ (E - 1) ≤ p + val t := by
    rw [e1]; rw [e0] at h1; rw [e50] at ht'; norm_num at h1 ⊢; linarith only [h1, ht'.1, hq]
  have ly : (2 : ℝ) ^ (E - 1) ≤ y := by
    rw [e1]; rw [e0] at h1; rw [e50] at ht'; norm_num at h1 ⊢
    linarith only [h1, ht'.1, hq, hy'.2, e97]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |(n : ℝ) * 2 ^ (E - 54) - (p + val t)| < 2 ^ (E - 97) := by
    rcases le_total (p + val t) y with h | h
    · obtain ⟨n, n1, n2⟩ := exists_mid (by omega) h la hne
      exact ⟨n, by rw [abs_lt]; constructor <;> linarith only [n1, n2, hy'.1, hy'.2]⟩
    · obtain ⟨n, n1, n2⟩ := exists_mid (by omega) h ly (Ne.symm hne)
      exact ⟨n, by rw [abs_lt]; constructor <;> linarith only [n1, n2, hy'.1, hy'.2]⟩
  obtain ⟨P, hP⟩ := exists_int_of_le hp E (by rwa [abs_of_pos ((two_zpow_pos E).trans_le h1)])
  have hP' : p = ((4 * P : ℤ) : ℝ) * 2 ^ (E - 54) := by
    rw [hP, show E - 52 = E - 54 + 2 by ring, zpow_add₀ (by norm_num)]; push_cast; norm_num; ring
  obtain ⟨K, hK⟩ : ∃ K : ℕ, E - 54 = e + K := ⟨(E - 54 - e).toNat, by omega⟩
  have hL : (n : ℝ) * 2 ^ (E - 54) - (p + val t) =
      (((n - 4 * P) * 2 ^ K : ℤ) : ℝ) * 2 ^ e - val t := by
    rw [hP', hK, zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
  rw [hL] at hn
  have := far_of_cell c3 c4 ((n - 4 * P) * 2 ^ K)
  have h39 : (2 : ℝ) ^ (E - 97) ≤ 2 ^ (e - 39) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith only [this, hn, h39]

end Mathri.Rsqrt.F64
