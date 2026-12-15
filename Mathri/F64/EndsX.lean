/-
Strict enclosures (`Mathri.F64.EnclX`) from enclosures (`Mathri.F64.Encl`), as
`Mathri.F32.EndsX` for binary32: what the directed modes of the binary64 families whose interval
versions promise only an enclosure need (`Mathri.Registry.dirs64`).

* `enclX_of_ne`: an enclosure of a value that is no binary64 and at least `2^-1074` in magnitude is
  strict: its ends differ, and neither is a zero.
* Values that are no binary64: beyond the largest finite value (`ne_of_big`), strictly inside a
  gap of the grid (`ne_of_gap`), or rounding to nearest to another binary64 (`ne_of_rn`).
* The grid around `1` (`grid_near_one`) and around `0` (`abs_ge_of_grid`, `abs_ge_two_of_grid`).
-/
module

public import Mathri.F64.Directed
import Mathri.F64.Next
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An enclosure of a value that is no binary64 is strict when its zero ends have its sign. -/
theorem enclX_of {lo hi : Binary64} {v : ℝ} (h : Encl lo hi v)
    (hn : ∀ z : Binary64, Fin64 z → val z ≠ v)
    (h0 : 0 < v → Fin64 lo → val lo = 0 → signBit lo = false)
    (h1 : v < 0 → Fin64 hi → val hi = 0 → signBit hi = true) : EnclX lo hi v :=
  ⟨h, fun _ => hn, h0, h1⟩

/-- The least positive binary64, `2^-1074`. -/
private theorem exists_tiny : ∃ z : Binary64, Fin64 z ∧ val z = 2 ^ (-1074 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
  refine ⟨_, f, ?_⟩
  rw [v]; push_cast; rw [zpow_neg]; ring

/-- The greatest negative binary64, `-2^-1074`. -/
private theorem exists_ntiny : ∃ z : Binary64, Fin64 z ∧ val z = -2 ^ (-1074 : ℤ) := by
  obtain ⟨f, v⟩ := of_decodes (w := 2 ^ 63 + 1) (q := -1 / 2 ^ 1074) (by decide +kernel)
  refine ⟨_, f, ?_⟩
  rw [v]; push_cast; rw [zpow_neg]; ring

/-- **A strict enclosure of a value that is no binary64**, at least `2^-1074` in magnitude: it is
then beyond `±2^-1074`, which lies strictly between the ends if one of them were a zero. -/
theorem enclX_of_ne {lo hi : Binary64} {v : ℝ} (h : Encl lo hi v)
    (hn : ∀ z : Binary64, Fin64 z → val z ≠ v) (hv : (2 : ℝ) ^ (-1074 : ℤ) ≤ |v|) :
    EnclX lo hi v := by
  obtain ⟨t, ft, vt⟩ := exists_tiny
  obtain ⟨n, fn, vn⟩ := exists_ntiny
  have hp := two_zpow_pos (-1074)
  refine enclX_of h hn (fun v0 fl l0 => ?_) (fun v0 fh h0 => ?_)
  · have hlt : 2 ^ (-1074 : ℤ) < v := by
      rw [abs_of_pos v0] at hv
      exact lt_of_le_of_ne hv fun e => hn t ft (vt.trans e)
    refine (h.2.2 t ft (.inr ⟨fl, by rw [l0, vt]; exact hp⟩) ?_).elim
    rcases h.2.1 with e | ⟨fh, vh⟩
    · exact .inl e
    · exact .inr ⟨fh, by rw [vt]; linarith only [hlt, vh]⟩
  · have hlt : v < -2 ^ (-1074 : ℤ) := by
      rw [abs_of_neg v0] at hv
      exact lt_of_le_of_ne (by linarith only [hv]) fun e => hn n fn (vn.trans e.symm)
    refine (h.2.2 n fn ?_ (.inr ⟨fh, by rw [h0, vn]; linarith only [hp]⟩)).elim
    rcases h.1 with e | ⟨fl, vl⟩
    · exact .inl e
    · exact .inr ⟨fl, by rw [vn]; linarith only [hlt, vl]⟩

/-! ## Values that are no binary64 -/

/-- Beyond the largest finite value, no binary64. -/
theorem ne_of_big {v : ℝ} (hv : (Model.posMaxFinite fmt).toReal < |v|) :
    ∀ z : Binary64, Fin64 z → val z ≠ v := fun z hz e => by
  have := abs_val_le_max hz
  rw [e] at this
  linarith only [this, hv]

/-- `2^1024` is beyond the largest finite value. -/
theorem max_lt_two_1024 : (Model.posMaxFinite fmt).toReal < 2 ^ 1024 := by
  rw [posMax_eq, show ((2 : ℝ) ^ (971 : ℤ)) = 2 ^ 971 from zpow_natCast 2 971]; norm_num

/-- Strictly between a grid point `a ≥ 2^E` and `a + 2^(E-52)`, no binary64. -/
theorem ne_of_gap {a v : ℝ} {E : ℤ} (ha : OnGrid a) (hE : (2 : ℝ) ^ E ≤ a) (h1 : a < v)
    (h2 : v < a + 2 ^ (E - 52)) : ∀ z : Binary64, Fin64 z → val z ≠ v := fun z hz e => by
  have := next_ge ha hE (onGrid_val hz) (by rw [e]; exact h1)
  rw [e] at this
  linarith only [this, h2]

/-- A value that rounds to nearest to another binary64 is no binary64. -/
theorem ne_of_rn {c : Binary64} {v : ℝ} (hr : Model.roundAt fmt v = val c) (hne : v ≠ val c) :
    ∀ z : Binary64, Fin64 z → val z ≠ v := fun z hz e => hne (by
  rw [← hr, ← e, roundAt_of_onGrid (onGrid_val hz)])

/-- The negation of a value that is no binary64 is none. -/
theorem ne_neg {v : ℝ} (hn : ∀ z : Binary64, Fin64 z → val z ≠ v) :
    ∀ z : Binary64, Fin64 z → val z ≠ -v := fun z hz e =>
  hn (-z) (neg_fin hz) (by rw [val_neg hz, e, neg_neg])

/-! ## The grid around `1` and around `0` -/

/-- `1 - 2^-53` is on the grid. -/
theorem onGrid_one_sub : OnGrid (1 - 2 ^ (-53 : ℤ)) := by
  have := onGrid_of_int (2 ^ 53 - 1) (-53) (by norm_num) (by norm_num)
  convert this using 1
  push_cast
  rw [zpow_neg]
  norm_num

/-- **The grid around `1`**: a grid point other than `1` is at least `1 + 2^-52` or at most
`1 - 2^-53`. -/
theorem grid_near_one {g : ℝ} (hg : OnGrid g) (h1 : g ≠ 1) :
    1 + 2 ^ (-52 : ℤ) ≤ g ∨ g ≤ 1 - 2 ^ (-53 : ℤ) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · right
    by_contra hc
    push Not at hc
    have := next_ge onGrid_one_sub (E := -1) (by norm_num) hg hc
    norm_num at this
    linarith only [this, h]
  · left
    have := next_ge (E := 0) (c := 1) (by simpa using onGrid_int 1 (by norm_num)) (by norm_num) hg h
    simpa using this

/-- A nonzero grid point is an integer multiple of `2^-1074`, nonzero. -/
private theorem grid_int {g : ℝ} (hg : OnGrid g) : ∃ k : ℤ, g = k * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := hg
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- A nonzero grid point is at least `2^-1074` in magnitude. -/
theorem abs_ge_of_grid {g : ℝ} (hg : OnGrid g) (h0 : g ≠ 0) : (2 : ℝ) ^ (-1074 : ℤ) ≤ |g| := by
  obtain ⟨k, rfl⟩ := grid_int hg
  have hk : k ≠ 0 := by rintro rfl; simp at h0
  have : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk
    exact_mod_cast this
  rw [abs_mul, abs_of_pos (two_zpow_pos _)]
  have := two_zpow_pos (-1074)
  nlinarith

/-- A grid point that is neither zero nor `±2^-1074` is at least `2^-1073` in magnitude. -/
theorem abs_ge_two_of_grid {g : ℝ} (hg : OnGrid g) (h0 : g ≠ 0) (h1 : |g| ≠ 2 ^ (-1074 : ℤ)) :
    (2 : ℝ) ^ (-1073 : ℤ) ≤ |g| := by
  obtain ⟨k, rfl⟩ := grid_int hg
  have hk : k ≠ 0 := by rintro rfl; simp at h0
  have hp := two_zpow_pos (-1074)
  rw [abs_mul, abs_of_pos hp] at h1 ⊢
  have hk1 : |k| ≠ 1 := fun e => h1 (by rw [← Int.cast_abs, e]; simp)
  have : (2 : ℝ) ≤ |(k : ℝ)| := by
    have : 2 ≤ |k| := by have := Int.one_le_abs hk; omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have e : (2 : ℝ) ^ (-1073 : ℤ) = 2 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1073 : ℤ) = 1 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [e]
  nlinarith

end Mathri.F64
