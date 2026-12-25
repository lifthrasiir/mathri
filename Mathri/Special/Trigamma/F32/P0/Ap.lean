/-
Relative errors of positive binary64 values, in units of `2^-52` (`Ap`): what one operation in
round-to-nearest makes of them. The values stay between `2^-600` and `2^600`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Trigamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `a` is finite and within `k·2^-52·A` of `A > 0`, and `A` is far from the ends of the range. -/
structure Ap (k : ℕ) (a : Binary64) (A : ℝ) : Prop where
  fin : Fin64 a
  lo : 1 / 2 ^ 600 ≤ A
  hi : A ≤ 2 ^ 600
  err : |val a - A| ≤ k / 2 ^ 52 * A

set_option exponentiation.threshold 2000

variable {k j : ℕ} {a b : Binary64} {A B : ℝ}

theorem Ap.pos (h : Ap k a A) : 0 < A := lt_of_lt_of_le (by positivity) h.lo

theorem Ap.mono (h : Ap k a A) (hk : k ≤ j) : Ap j a A :=
  ⟨h.fin, h.lo, h.hi, h.err.trans (by
    have : (k : ℝ) ≤ j := by exact_mod_cast hk
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) h.pos.le)⟩

theorem ap_exact (f : Fin64 a) (hv : val a = A) (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) :
    Ap 0 a A := ⟨f, lo, hi, by rw [hv]; simp⟩

theorem ap_const {w : ℕ} {q : ℚ} (h : decodes w q = true) (hA : |(q : ℝ) - A| ≤ 1 / 2 ^ 52 * A)
    (lo : 1 / 2 ^ 600 ≤ A) (hi : A ≤ 2 ^ 600) : Ap 1 (ExecFloat.Binary.ofNatBits w) A := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, lo, hi, by rw [v]; simpa using hA⟩

/-- One rounding. -/
private theorem rnd_ap {z R : ℝ} {m : ℝ} (hm : m ≤ 4096) (hz : |z - R| ≤ m / 2 ^ 52 * R)
    (lo : 1 / 2 ^ 600 ≤ R) : |Model.roundAt fmt z - R| ≤ (m + 1) / 2 ^ 52 * R := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h := roundAt_err z
  have hη : η ≤ 1 / 2 ^ 60 * R := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by positivity))
    rw [show (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 600) = 2 ^ (-660 : ℤ) by
      rw [one_div_mul_one_div, ← pow_add, zpow_neg, one_div]; rfl]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hz2 : |z| ≤ 5 / 4 * R := by
    have h1 := abs_sub_abs_le_abs_sub z R
    rw [abs_of_pos hR] at h1
    have h2 : m / 2 ^ 52 * R ≤ 1 / 4 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
    linarith only [h1, h2, hz]
  rw [show u = 1 / 2 ^ 53 by norm_num] at h
  have h3 := abs_add_le (Model.roundAt fmt z - z) (z - R)
  rw [show Model.roundAt fmt z - z + (z - R) = Model.roundAt fmt z - R by ring] at h3
  have e : (m + 1) / 2 ^ 52 * R = m / 2 ^ 52 * R + 1 / 2 ^ 52 * R := by ring
  rw [e]
  linarith only [h, h3, hη, hz2, hz, hR]

private theorem fin_bd {z R m : ℝ} (hm : m ≤ 4096) (hz : |z - R| ≤ m / 2 ^ 52 * R)
    (lo : 1 / 2 ^ 600 ≤ R) (hi : R ≤ 2 ^ 600) : |z| ≤ 2 ^ (1023 : ℤ) := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) lo
  have h1 := abs_sub_abs_le_abs_sub z R
  rw [abs_of_pos hR] at h1
  have h2 : m / 2 ^ 52 * R ≤ 1 * R := mul_le_mul_of_nonneg_right (by linarith only [hm]) hR.le
  have h3 : |z| ≤ 2 ^ 601 := by rw [pow_succ]; linarith only [h1, h2, hz, hi]
  refine h3.trans ?_
  rw [show (2 : ℝ) ^ 601 = 2 ^ (601 : ℤ) from rfl]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem Ap.add (h : Ap k a A) (h' : Ap k b B) (hk : k ≤ 1000) (hi : A + B ≤ 2 ^ 600) :
    Ap (k + 1) (a + b) (A + B) := by
  have hk' : (k : ℝ) ≤ 4096 := by exact_mod_cast hk.trans (by norm_num)
  have lo : 1 / 2 ^ 600 ≤ A + B := by linarith only [h.lo, h'.pos]
  have hz : |val a + val b - (A + B)| ≤ (k : ℝ) / 2 ^ 52 * (A + B) := by
    have := abs_add_le (val a - A) (val b - B)
    rw [show val a - A + (val b - B) = val a + val b - (A + B) by ring] at this
    linarith only [this, h.err, h'.err]
  have f := add_fin h.fin h'.fin (fin_bd hk' hz lo hi)
  exact ⟨f, lo, hi, by rw [add_val f]; push_cast; exact rnd_ap hk' hz lo⟩

theorem Ap.mul (h : Ap k a A) (h' : Ap j b B) (hk : k ≤ 1000) (hj : j ≤ 1000)
    (lo : 1 / 2 ^ 600 ≤ A * B) (hi : A * B ≤ 2 ^ 600) : Ap (k + j + 2) (a * b) (A * B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ 1000 := by exact_mod_cast hj
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hA := h.pos
  have hB := h'.pos
  have hz : |val a * val b - A * B| ≤ ((k : ℝ) + j + 1) / 2 ^ 52 * (A * B) := by
    have e : val a * val b - A * B = (val a - A) * (val b - B) + (val a - A) * B + A * (val b - B) := by
      ring
    have t1 : |(val a - A) * (val b - B)| ≤ (k / 2 ^ 52 * A) * (j / 2 ^ 52 * B) := by
      rw [abs_mul]; exact mul_le_mul h.err h'.err (abs_nonneg _) (by positivity)
    have t2 : |(val a - A) * B| ≤ k / 2 ^ 52 * A * B := by
      rw [abs_mul, abs_of_pos hB]; exact mul_le_mul_of_nonneg_right h.err hB.le
    have t3 : |A * (val b - B)| ≤ A * (j / 2 ^ 52 * B) := by
      rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left h'.err hA.le
    have t4 : ((k : ℝ) / 2 ^ 52 * A) * (j / 2 ^ 52 * B) ≤ 1 / 2 ^ 52 * (A * B) := by
      have hkj : (k : ℝ) * j ≤ 1000 * 1000 := mul_le_mul hk' hj' hj0 (by norm_num)
      have : (k : ℝ) / 2 ^ 52 * (j / 2 ^ 52) ≤ 1 / 2 ^ 52 := by
        have e2 : (k : ℝ) / 2 ^ 52 * (j / 2 ^ 52) = k * j / 2 ^ 104 := by ring
        rw [e2]; linarith only [hkj]
      have := mul_le_mul_of_nonneg_right this (mul_pos hA hB).le
      linarith only [this]
    rw [e]
    have a1 := abs_add_le ((val a - A) * (val b - B) + (val a - A) * B) (A * (val b - B))
    have a2 := abs_add_le ((val a - A) * (val b - B)) ((val a - A) * B)
    have e3 : ((k : ℝ) + j + 1) / 2 ^ 52 * (A * B) =
      k / 2 ^ 52 * A * B + A * (j / 2 ^ 52 * B) + 1 / 2 ^ 52 * (A * B) := by ring
    rw [e3]
    linarith only [a1, a2, t1, t2, t3, t4]
  have hm : (k : ℝ) + j + 1 ≤ 4096 := by linarith only [hk', hj']
  have f := mul_fin h.fin h'.fin (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  rw [mul_val f]
  have := rnd_ap hm hz lo
  push_cast
  rwa [show (k : ℝ) + j + 2 = k + j + 1 + 1 by ring]

/-- A difference with `B ≤ A/2`. -/
theorem Ap.sub (h : Ap k a A) (h' : Ap k b B) (hk : k ≤ 1000) (hB : 2 * B ≤ A) :
    Ap (3 * k + 1) (a - b) (A - B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have lo : 1 / 2 ^ 600 ≤ A - B := by linarith only [h'.lo, hB]
  have hi : A - B ≤ 2 ^ 600 := by linarith only [h.hi, h'.pos]
  have hz : |val a - val b - (A - B)| ≤ (3 * (k : ℝ)) / 2 ^ 52 * (A - B) := by
    have := abs_sub (val a - A) (val b - B)
    rw [show val a - A - (val b - B) = val a - val b - (A - B) by ring] at this
    have h2 : (k : ℝ) / 2 ^ 52 * (A + B) ≤ k / 2 ^ 52 * (3 * (A - B)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hB]) (by positivity)
    have e : 3 * (k : ℝ) / 2 ^ 52 * (A - B) = k / 2 ^ 52 * (3 * (A - B)) := by ring
    rw [e]
    linarith only [this, h.err, h'.err, h2]
  have hm : 3 * (k : ℝ) ≤ 4096 := by linarith only [hk']
  have f := sub_fin h.fin h'.fin (fin_bd hm hz lo hi)
  exact ⟨f, lo, hi, by rw [sub_val f]; push_cast; exact rnd_ap hm hz lo⟩

/-- A reciprocal. -/
theorem Ap.inv (h : Ap k b B) (hk : k ≤ 1000) (h1 : Fin64 a) (v1 : val a = 1) :
    Ap (k + 2) (a / b) (1 / B) := by
  have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hB := h.pos
  have lo : 1 / 2 ^ 600 ≤ 1 / B := one_div_le_one_div_of_le hB h.hi
  have hi : 1 / B ≤ 2 ^ 600 := by
    rw [div_le_iff₀ hB]
    have := mul_le_mul_of_nonneg_left h.lo (by positivity : (0 : ℝ) ≤ 2 ^ 600)
    rwa [mul_one_div_cancel (by positivity)] at this
  obtain ⟨e1, e2⟩ := abs_le.1 h.err
  have hs : (k : ℝ) / 2 ^ 52 ≤ 1000 / 2 ^ 52 := by linarith only [hk']
  have hs2 := mul_le_mul_of_nonneg_right hs hB.le
  have hb : (1 - 1000 / 2 ^ 52) * B ≤ val b := by linarith only [e1, hs2]
  have hb0 : 0 < val b := lt_of_lt_of_le (mul_pos (by norm_num) hB) hb
  have hz : |val a / val b - 1 / B| ≤ ((k : ℝ) + 1) / 2 ^ 52 * (1 / B) := by
    have e : val a / val b - 1 / B = (B - val b) / val b * (1 / B) := by rw [v1]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 1 / B), abs_div, abs_of_pos hb0]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hb0, abs_sub_comm]
    have h3 := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ 52)
    refine h.err.trans (le_trans ?_ h3)
    have e3 : ((k : ℝ) + 1) / 2 ^ 52 * ((1 - 1000 / 2 ^ 52) * B) =
        k / 2 ^ 52 * B + (1 - (k + 1) * 1000 / 2 ^ 52) / 2 ^ 52 * B := by ring
    rw [e3]
    have : 0 ≤ (1 - ((k : ℝ) + 1) * 1000 / 2 ^ 52) / 2 ^ 52 * B :=
      mul_nonneg (by linarith only [hk']) hB.le
    linarith only [this]
  have hm : (k : ℝ) + 1 ≤ 4096 := by linarith only [hk']
  have f := div_fin h1 h.fin hb0.ne' (fin_bd hm hz lo hi)
  refine ⟨f, lo, hi, ?_⟩
  rw [div_val h.fin f]
  have := rnd_ap hm hz lo
  push_cast
  rwa [show (k : ℝ) + 2 = k + 1 + 1 by ring]

end Mathri.Special.Trigamma
