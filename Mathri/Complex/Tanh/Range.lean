/-
The magnitudes of the terms of a quotient, as two exponents (`Mag m n v`: `2^-m ≤ |v| ≤ 2^n`), which
products, quotients and sums of one sign add up, down to the normal range the relative errors of
`Mathri.Complex.Err` ask for.
-/
module

public import Mathri.Complex.Err
import Mathri.F32.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Complex

open FloatLib.Floats

/-- `linarith` on hypotheses whose coefficients are multiples of `2^-53`, `2^-900` and `2^-1074`: these
powers as variables. -/
syntax "zlin" " [" ident,* "]" : tactic

macro_rules
  | `(tactic| zlin [$hs,*]) => do
    let hs := hs.getElems
    `(tactic| (
      try generalize (2 : ℝ) ^ (-53 : ℤ) = u at $hs* ⊢
      try generalize (2 : ℝ) ^ (-900 : ℤ) = t at $hs* ⊢
      try generalize (2 : ℝ) ^ (-1074 : ℤ) = e at $hs* ⊢
      linarith only [$[$hs],*]))

/-- `2^-m ≤ |v| ≤ 2^n`. -/
def Mag (m n : ℤ) (v : ℝ) : Prop := (2 : ℝ) ^ (-m) ≤ |v| ∧ |v| ≤ 2 ^ n

theorem Mag.nml {m n : ℤ} {v : ℝ} (h : Mag m n v) (hm : m ≤ 1021) (hn : n ≤ 1022) : Nml v :=
  ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h.1,
    h.2.trans (zpow_le_zpow_right₀ (by norm_num) hn)⟩

theorem Mag.ne {m n : ℤ} {v : ℝ} (h : Mag m n v) : v ≠ 0 := by
  rintro rfl
  have := h.1
  rw [abs_zero] at this
  exact absurd this (not_le.2 (by positivity))

theorem Mag.mono {m n m' n' : ℤ} {v : ℝ} (h : Mag m n v) (hm : m ≤ m') (hn : n ≤ n') :
    Mag m' n' v :=
  ⟨le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega)) h.1,
    h.2.trans (zpow_le_zpow_right₀ (by norm_num) hn)⟩

theorem Mag.mul {m n m' n' : ℤ} {a b : ℝ} (ha : Mag m n a) (hb : Mag m' n' b) :
    Mag (m + m') (n + n') (a * b) := by
  unfold Mag
  rw [abs_mul, neg_add, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
  exact ⟨mul_le_mul ha.1 hb.1 (by positivity) (abs_nonneg _),
    mul_le_mul ha.2 hb.2 (abs_nonneg _) (by positivity)⟩

theorem Mag.div {m n m' n' : ℤ} {a b : ℝ} (ha : Mag m n a) (hb : Mag m' n' b) :
    Mag (m + n') (n + m') (a / b) := by
  have hb0 : 0 < |b| := abs_pos.2 hb.ne
  unfold Mag
  rw [abs_div, neg_add, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), le_div_iff₀ hb0,
    div_le_iff₀ hb0]
  have h1 : (2 : ℝ) ^ (-n') * 2 ^ n' = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  have h2 : (2 : ℝ) ^ m' * 2 ^ (-m') = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  constructor
  · calc (2 : ℝ) ^ (-m) * 2 ^ (-n') * |b| ≤ 2 ^ (-m) * 2 ^ (-n') * 2 ^ n' :=
          mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = 2 ^ (-m) := by rw [mul_assoc, h1, mul_one]
      _ ≤ |a| := ha.1
  · calc |a| ≤ 2 ^ n := ha.2
      _ = 2 ^ n * 2 ^ m' * 2 ^ (-m') := by rw [mul_assoc, h2, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb.1 (by positivity)

/-- A nonnegative term added to a positive one. -/
theorem Mag.add {m n : ℤ} {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 2 ^ n) (hb0 : 0 ≤ b) (hb : Mag m n b) :
    Mag m (n + 1) (a + b) := by
  have h1 := hb.1
  have h2 := hb.2
  rw [abs_of_nonneg hb0] at h1 h2
  unfold Mag
  rw [abs_of_nonneg (add_nonneg ha0 hb0), zpow_add_one₀ (by norm_num)]
  constructor <;> linarith only [ha0, ha, h1, h2]

/-- A nonzero finite binary32 value. -/
theorem mag32 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) : Mag 149 128 (F32.val x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, e, h, -, he⟩ := F32.onGrid_val hx
    have hm : m ≠ 0 := by rintro rfl; rw [h] at h0; simp at h0
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    rw [h, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine (F32.abs_val_lt x hx).le.trans (by norm_num)

/-- The widening of a binary32: exact. -/
theorem ext_rel {x : Binary32} (hx : F32.Fin32 x) : Rel (F64.extF x) (F32.val x) 0 := by
  obtain ⟨h1, h2⟩ := F64.ext_spec hx
  exact ⟨h1, by rw [h2]; simp⟩

end Mathri.Complex
