/-
The reductions of the binary32 `asin` and `acos` kernels (`Mathri.Atan.asinKerF`,
`Mathri.Atan.acosKerF`): from `a = |x|`, `s = RN(√RN(1 - a·a))` and the quotient
`q = RN(a/s)` (when `a < 1/√2`, by the word test against `0x3f3504f4`) or `q = RN(s/a)`
(otherwise) is within `2.9·u·Q` of `Q = a/√(1 - a²)` or `√(1 - a²)/a`, in `[0, 1]`, and `0` or
not too small (`QOk`).

`a·a` is exact (a binary32 squared is on the binary64 grid); above `1/2`, so is `1 - a·a`.
-/
module

public import Mathri.Atan.F32.Arc
import Mathri.F64.Sqrt
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf word_abs_toNat)

/-! ## The word tests -/

set_option maxRecDepth 4000 in
/-- Below the threshold word, `|x| ≤ 0x3f3504f3 = 11863283·2^-24`, just below `1/√2`. -/
theorem thr_lo {x : Binary32} (hx : F32.Fin32 x)
    (h : (wordOf x &&& 0x7fffffff#32).toNat < (0x3f3504f4#32).toNat) :
    |F32.val x| ≤ 11863283 / 2 ^ 24 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [word_abs_toNat _ hw, show (0x3f3504f4#32).toNat = 0x3f3504f4 from rfl] at h
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have he0 : m.expField = 0 := (F32.fields_of_word m).2.1.trans (hb ▸ h0)
    have h1 := F32.model_abs_toReal_lt_of_expField_eq_zero m he0
    have hv : F32.val x = m.toReal := by rw [← hm]; rfl
    have hz : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [hv]
    exact h1.le.trans (hz.trans (by norm_num))
  rw [F32.val_of_word x hx h0, abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]
  by_cases h126 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 126
  · rw [h126]
    have hM : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) ≤ 11863283 := by
      exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 11863283)
    rw [show (2 : ℝ) ^ (((126 : ℕ) : ℤ) - 150) = 1 / 2 ^ 24 by norm_num]
    generalize ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) = M at hM ⊢
    linarith only [hM]
  · have hE : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≤ 125 := by omega
    have hM : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
      exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 2 ^ 24)
    have hz : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤
        2 ^ (-25 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hz
    calc _ ≤ (2 : ℝ) ^ 24 * (1 / 2 ^ 25) :=
          mul_le_mul hM hz (by positivity) (by positivity)
      _ ≤ 11863283 / 2 ^ 24 := by norm_num

/-- At or above the threshold word, `|x| ≥ 0x3f3504f4 = 11863284·2^-24`, just above `1/√2`. -/
theorem thr_hi {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬(wordOf x &&& 0x7fffffff#32).toNat < (0x3f3504f4#32).toNat) :
    11863284 / 2 ^ 24 ≤ |F32.val x| := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [word_abs_toNat _ hw, show (0x3f3504f4#32).toNat = 0x3f3504f4 from rfl] at h
  have h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  rw [F32.val_of_word x hx h0, abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]
  by_cases h126 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 126
  · rw [h126]
    have hM : (11863284 : ℝ) ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 11863284 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23)
    rw [show (2 : ℝ) ^ (((126 : ℕ) : ℤ) - 150) = 1 / 2 ^ 24 by norm_num]
    generalize ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) = M at hM ⊢
    linarith only [hM]
  · have hE : 127 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 := by omega
    have hM : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 23 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23)
    have hz : (2 : ℝ) ^ (-23 : ℤ) ≤
        2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num] at hz
    calc (11863284 : ℝ) / 2 ^ 24 ≤ (2 : ℝ) ^ 23 * (1 / 2 ^ 23) := by norm_num
      _ ≤ _ := mul_le_mul hM hz (by positivity) (by positivity)

/-- A clear sign bit: `x ≥ 0`. -/
theorem sign_nonneg {x : Binary32} (h : (wordOf x).toNat < (0x80000000#32).toNat) :
    0 ≤ F32.val x := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x80000000#32).toNat = 2 ^ 31 from rfl] at h
  obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : F32.val x = m.toReal := by rw [← hm]; rfl
  have hs : m.signBit = false := by
    rw [(F32.fields_of_word m).1]; simp only [decide_eq_false_iff_not]; omega
  rw [hv]; exact Model.toReal_nonneg_of_signBit_eq_false hs

/-- A set sign bit: `x ≤ 0`. -/
theorem sign_nonpos {x : Binary32} (h : ¬(wordOf x).toNat < (0x80000000#32).toNat) :
    F32.val x ≤ 0 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show (0x80000000#32).toNat = 2 ^ 31 from rfl] at h
  obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have hv : F32.val x = m.toReal := by rw [← hm]; rfl
  have hs : m.signBit = true := by
    rw [(F32.fields_of_word m).1]; simp only [decide_eq_true_eq]; omega
  rw [hv]; exact Model.toReal_nonpos_of_signBit_eq_true hs

/-! ## Grid facts on a binary32 `A` -/

/-- A binary32 squared is on the binary64 grid. -/
theorem sq_onGrid {A : ℝ} (h : F32.OnGrid A) : OnGrid (A * A) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  refine ⟨m * m, e + e, ?_, ?_, by omega⟩
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  · rw [abs_mul]
    have h0 := abs_nonneg m
    have h1 : |m| * |m| < 2 ^ 24 * 2 ^ 24 := mul_lt_mul'' hm hm h0 h0
    omega

/-- Above `1/2`, `1 - A²` is a multiple `k·2^-48` with `0 ≤ k ≤ 2^48`. -/
theorem one_sub_sq_int {A : ℝ} (h : F32.OnGrid A) (hA : 1 / 2 ≤ A) (h1 : A ≤ 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2 ^ 48 ∧ 1 - A * A = k / 2 ^ 48 := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le h (-1) (by
    rw [abs_of_nonneg (by linarith only [hA])]; norm_num; linarith only [hA])
  rw [show (-1 : ℤ) - 23 = -24 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    at hn
  have hn0 : (0 : ℝ) ≤ n := by rw [hn] at hA; linarith only [hA]
  have hn1 : (n : ℝ) ≤ 2 ^ 24 := by rw [hn] at h1; linarith only [h1]
  have hn0' : 0 ≤ n := by exact_mod_cast hn0
  have hn1' : n ≤ 2 ^ 24 := by exact_mod_cast hn1
  have hnn : n * n ≤ 2 ^ 24 * 2 ^ 24 := Int.mul_le_mul hn1' hn1' hn0' (by norm_num)
  refine ⟨2 ^ 48 - n * n, by nlinarith only [hnn], by nlinarith only [hn0'], ?_⟩
  rw [hn]; push_cast; ring

/-- A positive binary32 is at least `2^-149`. -/
theorem pos_ge {A : ℝ} (h : F32.OnGrid A) (hA : 0 < A) : 1 / 2 ^ 149 ≤ A := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  have h2 : (0 : ℝ) < 2 ^ e := by positivity
  have hm : (0 : ℝ) < m := by
    by_contra hc; replace hc := not_lt.1 hc
    have := mul_nonpos_of_nonpos_of_nonneg hc h2.le; linarith only [this, hA]
  have hm1 : (1 : ℝ) ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hm
    exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  have hz : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at hz
  nlinarith only [hz, hm1, h2]

theorem η_tiny : η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

theorem roundAt_zero : Model.roundAt fmt 0 = 0 :=
  roundAt_of_onGrid ⟨0, 0, by simp, by norm_num, by norm_num⟩

/-! ## Real-number error analysis -/

/-- A square root halves a small relative error. -/
theorem sqrt_pert {w W d : ℝ} (hW : 0 ≤ W) (hw : 0 ≤ w) (h : |w - W| ≤ d * W) (hd0 : 0 ≤ d)
    (hd : d ≤ 1 / 2) : |√w - √W| * (2 - d) ≤ d * √W := by
  rcases eq_or_lt_of_le hW with h0 | h0
  · subst h0; simp only [mul_zero, abs_nonpos_iff, sub_zero] at h
    subst h; simp
  have hS := Real.sqrt_pos.2 h0
  have hlo : (1 - d) * W ≤ w := by have := (abs_le.1 h).1; linarith only [this]
  have hlo2 : ((1 - d) * √W) ^ 2 ≤ w := by
    rw [mul_pow, Real.sq_sqrt hW]
    have : (1 - d) ^ 2 ≤ 1 - d := by nlinarith only [hd0, hd]
    nlinarith only [this, hlo, hW]
  have hsw : (1 - d) * √W ≤ √w := Real.le_sqrt_of_sq_le hlo2
  have hprod : (√w - √W) * (√w + √W) = w - W := by
    have e1 := Real.mul_self_sqrt hw
    have e2 := Real.mul_self_sqrt hW
    linear_combination e1 - e2
  have hsum : (2 - d) * √W ≤ √w + √W := by linarith only [hsw]
  have key : |√w - √W| * ((2 - d) * √W) ≤ d * √W * √W := by
    calc |√w - √W| * ((2 - d) * √W) ≤ |√w - √W| * (√w + √W) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = |w - W| := by
          rw [← hprod, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √w + √W)]
      _ ≤ d * W := h
      _ = d * √W * √W := by rw [mul_assoc, Real.mul_self_sqrt hW]
  rw [← mul_assoc] at key
  exact le_of_mul_le_mul_right key hS

/-- `s` against `S = √(1 - A²)` when `A ≤ 11863283·2^-24`: `1 - A²` and its root are rounded. -/
private theorem co_small {A w s : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 11863283 / 2 ^ 24) (hw0 : 0 ≤ w)
    (hw : |w - (1 - A ^ 2)| ≤ u * |1 - A ^ 2| + η) (hs : |s - √w| ≤ u * √w + η) :
    7 / 10 ≤ √(1 - A ^ 2) ∧ √(1 - A ^ 2) ≤ 1 ∧ |s - √(1 - A ^ 2)| ≤ 8 / 5 * u * √(1 - A ^ 2) := by
  have hA2 : A ^ 2 ≤ 1 / 2 := by
    have := pow_le_pow_left₀ hA0 hA 2
    exact this.trans (by norm_num)
  have hA20 : 0 ≤ A ^ 2 := sq_nonneg A
  set W := 1 - A ^ 2 with hWd
  have hW : 1 / 2 ≤ W := by linarith only [hA2]
  have hW1 : W ≤ 1 := by linarith only [hA20]
  have hS7 : 7 / 10 ≤ √W := Real.le_sqrt_of_sq_le (by linarith only [hW])
  have hS1 : √W ≤ 1 := Real.sqrt_le_one.mpr hW1
  refine ⟨hS7, hS1, ?_⟩
  have hη := η_tiny
  have hu := u_eq
  rw [abs_of_nonneg (show (0 : ℝ) ≤ W by linarith only [hW])] at hw
  generalize η = E at hη hw hs
  generalize u = U at hu hw hs ⊢
  subst hu
  have hw' : |w - W| ≤ 1001 / 1000 / 9007199254740992 * W := by linarith only [hw, hW, hη]
  have hp := sqrt_pert (by linarith only [hW]) hw0 hw' (by norm_num) (by norm_num)
  set D := |√w - √W| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hsw : √w ≤ √W + D := by
    have := le_abs_self (√w - √W); linarith only [this]
  have e : s - √W = (s - √w) + (√w - √W) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hs, hsw, hp, hη, hS7, hD0]

/-- `s` against `S = √W` for `W ≥ 2^-48`, `W` exact. -/
private theorem co_large {W s : ℝ} (hW : 1 / 2 ^ 48 ≤ W) (hs : |s - √W| ≤ u * √W + η) :
    1 / 2 ^ 24 ≤ √W ∧ |s - √W| ≤ 8 / 5 * u * √W := by
  have hS : 1 / 2 ^ 24 ≤ √W := Real.le_sqrt_of_sq_le (by norm_num; linarith only [hW])
  refine ⟨hS, ?_⟩
  have hη := η_tiny
  have hu := u_eq
  generalize η = E at hη hs
  generalize u = U at hu hs ⊢
  subst hu
  linarith only [hs, hη, hS]

/-- The last rounding of a quotient within `1.61·u·Q` of `Q`. -/
private theorem rel_round {q t Q : ℝ} (hQ : 0 ≤ Q) (ht : |t - Q| ≤ 161 / 100 * u * Q)
    (hq : |q - t| ≤ u * |t| + η) (hη : η ≤ Q / 2 ^ 100) : |q - Q| ≤ 29 / 10 * u * Q := by
  have hta : |t| ≤ Q + 161 / 100 * u * Q := by
    have := abs_sub_abs_le_abs_sub t Q; rw [abs_of_nonneg hQ] at this; linarith only [this, ht]
  have hu := u_eq
  generalize η = E at hη hq
  generalize u = U at hu hq ht hta ⊢
  subst hu
  have e : q - Q = (q - t) + (t - Q) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hq, ht, hta, hη, hQ]

/-- The small branch's quotient `A/s` against `A/S`. -/
private theorem quot_small {A s S q : ℝ} (hA0 : 0 ≤ A) (hS : 7 / 10 ≤ S) (hs : |s - S| ≤ 8 / 5 * u * S)
    (hq : |q - A / s| ≤ u * |A / s| + η) (hη : η ≤ A / S / 2 ^ 100) :
    |q - A / S| ≤ 29 / 10 * u * (A / S) := by
  have hu := u_eq
  have hs0 : 1 / 2 ≤ s := by
    have := (abs_le.1 hs).1; rw [hu] at this; linarith only [this, hS]
  have hS0 : 0 < S := by linarith only [hS]
  have hQ0 : 0 ≤ A / S := div_nonneg hA0 hS0.le
  have e : A / s - A / S = A / S * ((S - s) / s) := by
    field_simp
  have hr : |S - s| / s ≤ 161 / 100 * u := by
    rw [div_le_iff₀ (by linarith only [hs0]), abs_sub_comm]
    have := (abs_le.1 hs).1
    rw [hu] at this hs ⊢
    linarith only [this, hs, hS0]
  have ht : |A / s - A / S| ≤ 161 / 100 * u * (A / S) := by
    rw [e, abs_mul, abs_of_nonneg hQ0, abs_div, abs_of_pos (by linarith only [hs0] : 0 < s),
      mul_comm (161 / 100 * u)]
    exact mul_le_mul_of_nonneg_left hr hQ0
  exact rel_round hQ0 ht hq hη

/-- The large branch's quotient `s/A` against `S/A`. -/
private theorem quot_large {A s S q : ℝ} (hA : 1 / 2 ≤ A) (hS0 : 0 ≤ S) (hs : |s - S| ≤ 8 / 5 * u * S)
    (hq : |q - s / A| ≤ u * |s / A| + η) (hη : η ≤ S / A / 2 ^ 100) :
    |q - S / A| ≤ 29 / 10 * u * (S / A) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hQ0 : 0 ≤ S / A := div_nonneg hS0 hA0.le
  have ht : |s / A - S / A| ≤ 161 / 100 * u * (S / A) := by
    rw [← sub_div, abs_div, abs_of_pos hA0, mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hA0.le
    have : 8 / 5 * u * S ≤ 161 / 100 * u * S := by
      have := u_eq; rw [this]; linarith only [hS0]
    linarith only [this, hs]
  exact rel_round hQ0 ht hq hη

/-! ## The quotients -/

/-- What the core needs of its argument `q`, and how close `q` is to the exact `Q`. -/
def QOk (q : Binary64) (Q : ℝ) : Prop :=
  Fin64 q ∧ 0 ≤ val q ∧ val q ≤ 1 ∧ (val q = 0 ∨ η ≤ val q / 2 ^ 800) ∧
    |val q - Q| ≤ 29 / 10 * u * Q ∧ 0 ≤ Q ∧ Q ≤ 1

/-- From the relative error, for `Q = 0` or `Q ≥ 2^-150`. -/
private theorem qok_of {q : Binary64} {Q : ℝ} (hf : Fin64 q) (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1 - 1 / 2 ^ 30)
    (hQ : Q = 0 ∨ 1 / 2 ^ 150 ≤ Q) (h : |val q - Q| ≤ 29 / 10 * u * Q) : QOk q Q := by
  unfold QOk
  have hu := u_eq
  have hη := η_tiny
  have hlo := (abs_le.1 h).1
  have hhi := (abs_le.1 h).2
  generalize η = E at hη ⊢
  generalize u = U at hu hlo hhi h ⊢
  subst hu
  refine ⟨hf, by linarith only [hlo, hQ0], by linarith only [hhi, hQ1], ?_, h, hQ0,
    by linarith only [hQ1]⟩
  rcases hQ with hQ | hQ
  · left; subst hQ; linarith only [hlo, hhi]
  · right; linarith only [hlo, hQ, hη]

private theorem wOne_val_sub {a : Binary64} (hp : Fin64 (a * a))
    (hpv : val (a * a) = val a * val a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1) :
    Fin64 (f64w wOne - a * a) ∧
      val (f64w wOne - a * a) = Model.roundAt fmt (1 - val a ^ 2) := by
  obtain ⟨f1, v1⟩ := wOne_spec
  have hf : Fin64 (f64w wOne - a * a) := sub_fin f1 hp (by
    rw [v1, hpv, big1023, abs_le]
    have h2 := mul_nonneg h0 h0
    have h3 : val a * val a ≤ 1 := by nlinarith only [h0, h1]
    constructor <;> norm_num <;> linarith only [h2, h3])
  refine ⟨hf, ?_⟩
  rw [sub_val hf, v1, hpv, sq]

private theorem mul_self_spec {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a)) (h0 : 0 ≤ val a)
    (h1 : val a ≤ 1) : Fin64 (a * a) ∧ val (a * a) = val a * val a := by
  have hf : Fin64 (a * a) := mul_fin ha ha (by
    rw [big1023, abs_of_nonneg (mul_nonneg h0 h0)]
    have : val a * val a ≤ 1 := by nlinarith only [h0, h1]
    linarith only [this, show (1 : ℝ) ≤ 2 ^ 1023 by norm_num])
  exact ⟨hf, mul_exact hf (sq_onGrid hg)⟩

/-- **The small branch**: `q = RN(a/s)` for `0 ≤ a ≤ 11863283·2^-24`. -/
theorem small_q {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a)) (h0 : 0 ≤ val a)
    (hlo : val a ≤ 11863283 / 2 ^ 24) : QOk (a / atCoF a) (val a / √(1 - val a ^ 2)) := by
  have h1 : val a ≤ 1 := hlo.trans (by norm_num)
  obtain ⟨hpf, hpv⟩ := mul_self_spec ha hg h0 h1
  obtain ⟨hwf, hwv⟩ := wOne_val_sub hpf hpv h0 h1
  have hwe : |val (f64w wOne - a * a) - (1 - val a ^ 2)| ≤ u * |1 - val a ^ 2| + η := by
    rw [hwv]; exact roundAt_err _
  have hA2 : val a ^ 2 ≤ 1 / 2 := (pow_le_pow_left₀ h0 hlo 2).trans (by norm_num)
  have hw0 : 0 ≤ val (f64w wOne - a * a) := by
    have := (abs_le.1 hwe).1
    have hη := η_tiny
    have hu := u_eq
    rw [abs_of_nonneg (by linarith only [hA2])] at this
    generalize η = E at hη this
    generalize u = U at hu this
    subst hu
    linarith only [this, hA2, hη, sq_nonneg (val a)]
  have hsf : Fin64 (atCoF a) := sqrt_fin hwf hw0
  have hse : |val (atCoF a) - √(val (f64w wOne - a * a))| ≤
      u * √(val (f64w wOne - a * a)) + η := sqrt_err hwf hw0
  obtain ⟨hS7, hS1, hs⟩ := co_small h0 hlo hw0 hwe hse
  set S := √(1 - val a ^ 2) with hSd
  set s := atCoF a with hsd
  have hs0 : 1 / 2 ≤ val s := by
    have := (abs_le.1 hs).1; have hu := u_eq; rw [hu] at this; linarith only [this, hS7]
  have hqf : Fin64 (a / s) := div_fin ha hsf (by linarith only [hs0]) (by
    rw [big1023, abs_div, abs_of_nonneg h0, abs_of_pos (by linarith only [hs0]),
      div_le_iff₀ (by linarith only [hs0])]
    nlinarith only [h1, hs0])
  have hqv := div_val hsf hqf
  have hQ1 : val a / S ≤ 1 - 1 / 2 ^ 30 := by
    rw [div_le_iff₀ (by linarith only [hS7])]
    have hc : (0 : ℝ) ≤ 1 - 1 / 2 ^ 30 := by norm_num
    have hle : val a ^ 2 ≤ ((1 - 1 / 2 ^ 30) * S) ^ 2 := by
      rw [mul_pow, hSd, Real.sq_sqrt (by linarith only [hA2])]
      have := pow_le_pow_left₀ h0 hlo 2
      nlinarith only [this]
    exact (pow_le_pow_iff_left₀ h0 (mul_nonneg hc (by linarith only [hS7])) two_ne_zero).1 hle
  have hQ0 : 0 ≤ val a / S := div_nonneg h0 (by linarith only [hS7])
  rcases eq_or_lt_of_le h0 with hz | hpos
  · have hq0 : val (a / s) = 0 := by rw [hqv, ← hz, zero_div, roundAt_zero]
    refine qok_of hqf hQ0 hQ1 (Or.inl (by rw [← hz, zero_div])) ?_
    rw [hq0, ← hz, zero_div]; simp
  · have hA := pos_ge hg hpos
    have hQA : val a ≤ val a / S := le_div_self h0 (by linarith only [hS7]) hS1
    have hq := quot_small (q := val (a / s)) h0 hS7 hs (by rw [hqv]; exact roundAt_err _) (by
      have := η_tiny; linarith only [this, hA, hQA])
    exact qok_of hqf hQ0 hQ1 (Or.inr (by linarith only [hA, hQA])) hq

/-- **The large branch**: `q = RN(s/a)` for `11863284·2^-24 ≤ a ≤ 1`; `1 - a·a` is exact. -/
theorem large_q {a : Binary64} (ha : Fin64 a) (hg : F32.OnGrid (val a))
    (hhi : 11863284 / 2 ^ 24 ≤ val a) (h1 : val a ≤ 1) :
    QOk (atCoF a / a) (√(1 - val a ^ 2) / val a) := by
  have hA2 : 1 / 2 ≤ val a := le_trans (by norm_num) hhi
  have h0 : 0 ≤ val a := le_trans (by norm_num) hA2
  obtain ⟨hpf, hpv⟩ := mul_self_spec ha hg h0 h1
  obtain ⟨hwf, hwv⟩ := wOne_val_sub hpf hpv h0 h1
  obtain ⟨k, hk0, hk1, hk⟩ := one_sub_sq_int hg hA2 h1
  rw [← sq] at hk
  have hwv' : val (f64w wOne - a * a) = 1 - val a ^ 2 := by
    rw [hwv, roundAt_of_onGrid ⟨k, -48, ?_, ?_, by norm_num⟩]
    · rw [hk, show (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 by norm_num]; ring
    · rw [abs_lt]; constructor <;> omega
  have hk0r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  have hw0 : 0 ≤ val (f64w wOne - a * a) := by
    rw [hwv', hk]; positivity
  have hsf : Fin64 (atCoF a) := sqrt_fin hwf hw0
  have hsv : val (atCoF a) = Model.roundAt fmt √(1 - val a ^ 2) := by
    rw [← hwv']; exact sqrt_val hwf hw0
  have hse : |val (atCoF a) - √(1 - val a ^ 2)| ≤ u * √(1 - val a ^ 2) + η := by
    rw [← hwv']; exact sqrt_err hwf hw0
  have hQ1 : √(1 - val a ^ 2) / val a ≤ 1 - 1 / 2 ^ 30 := by
    rw [div_le_iff₀ (by linarith only [hA2])]
    have hc : (0 : ℝ) ≤ (1 - 1 / 2 ^ 30) * val a := by positivity
    apply Real.sqrt_le_iff.2 ⟨hc, ?_⟩
    have := pow_le_pow_left₀ (by norm_num) hhi 2
    rw [mul_pow]
    nlinarith only [this]
  have hQ0 : 0 ≤ √(1 - val a ^ 2) / val a := div_nonneg (Real.sqrt_nonneg _) h0
  rcases eq_or_lt_of_le hk0 with hz | hpos
  · have hW : 1 - val a ^ 2 = 0 := by rw [hk, ← hz]; simp
    have hs0 : val (atCoF a) = 0 := by rw [hsv, hW, Real.sqrt_zero, roundAt_zero]
    have hqf : Fin64 (atCoF a / a) := div_fin hsf ha (by linarith only [hA2]) (by
      rw [hs0, zero_div, abs_zero]; positivity)
    have hq0 : val (atCoF a / a) = 0 := by rw [div_val ha hqf, hs0, zero_div, roundAt_zero]
    have hQ : √(1 - val a ^ 2) / val a = 0 := by rw [hW, Real.sqrt_zero, zero_div]
    refine qok_of hqf hQ0 hQ1 (Or.inl hQ) ?_
    rw [hq0, hQ]; simp
  · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hpos
    have hW : 1 / 2 ^ 48 ≤ 1 - val a ^ 2 := by
      rw [hk]; exact div_le_div_of_nonneg_right hk1r (by positivity)
    obtain ⟨hS, hs⟩ := co_large hW hse
    set S := √(1 - val a ^ 2) with hSd
    have hS1 : S ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [sq_nonneg (val a)])
    have hsa : |val (atCoF a)| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (val (atCoF a)) S
      have hu := u_eq
      rw [abs_of_nonneg (show (0 : ℝ) ≤ S by linarith only [hS])] at this
      rw [hu] at hs
      linarith only [this, hs, hS1]
    have hqf : Fin64 (atCoF a / a) := div_fin hsf ha (by linarith only [hA2]) (by
      rw [big1023, abs_div, abs_of_nonneg h0, div_le_iff₀ (by linarith only [hA2])]
      nlinarith only [hsa, hA2])
    have hQA : S ≤ S / val a := le_div_self (by linarith only [hS]) (by linarith only [hA2]) h1
    have hq := quot_large (q := val (atCoF a / a)) hA2 (by linarith only [hS]) hs
      (by rw [div_val ha hqf]; exact roundAt_err _) (by
        have := η_tiny; linarith only [this, hS, hQA])
    exact qok_of hqf hQ0 hQ1 (Or.inr (by linarith only [hS, hQA])) hq

end Mathri.Atan
