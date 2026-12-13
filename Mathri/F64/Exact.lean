/-
Operations of binary64 values below `2^64`, finite and rounded once, and the exact cases:

* `rn_err`, `rn_abs`: one rounding moves `z` by at most `|z|/2^53 + 2^-200`;
* `rn_le`, `rn_ge`: rounding keeps a bound on the grid;
* `add_ok`, `sub_ok`, `mul_ok`, `div_ok`: an operation on values below `2^64` is finite and
  rounded once;
* `add_ex`, `sub_ex`: exact when the result is on the grid; `sub_sterb`: Sterbenz;
* `div_rn_mul`: `y·RN(x/y)` is within `|x|/2^53 + y/2^200` of `x`;
* `wOne64_spec`: the word `1`.
-/
module

public import Mathri.F64.Split
public import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- One rounding, relative `2^-53` and absolute `2^-200`. -/
theorem rn_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200 := by
  have := NoFma.rnd200 z
  linarith only [this]

theorem rn_abs (z : ℝ) : |Model.roundAt fmt z| ≤ |z| + |z| / 2 ^ 53 + 1 / 2 ^ 200 := by
  have h := rn_err z
  have := abs_sub_abs_le_abs_sub (Model.roundAt fmt z) z
  linarith only [h, this]

theorem rn_le {z c : ℝ} (hc : OnGrid c) (h : z ≤ c) : Model.roundAt fmt z ≤ c := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hc] at this

theorem rn_ge {z c : ℝ} (hc : OnGrid c) (h : c ≤ z) : c ≤ Model.roundAt fmt z := by
  have := Model.roundAt_mono fmt h; rwa [roundAt_of_onGrid hc] at this

/-- The word `1`. -/
theorem wOne64_spec : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

theorem onGrid_one : OnGrid 1 := by simpa using onGrid_int 1 (by norm_num)

/-- `2^-k` is a binary64 value. -/
theorem onGrid_pow (k : ℕ) (hk : k ≤ 1074) : OnGrid (1 / 2 ^ k) := by
  have := onGrid_of_int 1 (-(k : ℤ)) (by norm_num) (by omega)
  rwa [zpow_neg, zpow_natCast, Int.cast_one, one_mul, ← one_div] at this

theorem big64 {v : ℝ} (h : |v| ≤ 2 ^ 64) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast]
  exact pow_le_pow_right₀ (by norm_num) (by norm_num))

section

variable {x y : Binary64}

theorem add_ok (fx : Fin64 x) (fy : Fin64 y) (h : |val x + val y| ≤ 2 ^ 64) :
    Fin64 (x + y) ∧ val (x + y) = Model.roundAt fmt (val x + val y) :=
  have f := add_fin fx fy (big64 h); ⟨f, add_val f⟩

theorem sub_ok (fx : Fin64 x) (fy : Fin64 y) (h : |val x - val y| ≤ 2 ^ 64) :
    Fin64 (x - y) ∧ val (x - y) = Model.roundAt fmt (val x - val y) :=
  have f := sub_fin fx fy (big64 h); ⟨f, sub_val f⟩

theorem mul_ok (fx : Fin64 x) (fy : Fin64 y) (h : |val x * val y| ≤ 2 ^ 64) :
    Fin64 (x * y) ∧ val (x * y) = Model.roundAt fmt (val x * val y) :=
  have f := mul_fin fx fy (big64 h); ⟨f, mul_val f⟩

theorem div_ok (fx : Fin64 x) (fy : Fin64 y) (hy : val y ≠ 0) (h : |val x / val y| ≤ 2 ^ 64) :
    Fin64 (x / y) ∧ val (x / y) = Model.roundAt fmt (val x / val y) :=
  have f := div_fin fx fy hy (big64 h); ⟨f, div_val fy f⟩

/-- A subtraction landing on the grid is exact. -/
theorem sub_ex (fx : Fin64 x) (fy : Fin64 y) (hg : OnGrid (val x - val y))
    (h : |val x - val y| ≤ 2 ^ 64) : Fin64 (x - y) ∧ val (x - y) = val x - val y :=
  have f := sub_fin fx fy (big64 h); ⟨f, sub_exact f hg⟩

/-- An addition landing on the grid is exact. -/
theorem add_ex (fx : Fin64 x) (fy : Fin64 y) (hg : OnGrid (val x + val y))
    (h : |val x + val y| ≤ 2 ^ 64) : Fin64 (x + y) ∧ val (x + y) = val x + val y :=
  have f := add_fin fx fy (big64 h); ⟨f, add_exact f hg⟩

/-- **Sterbenz**: `x - y` is exact for `y/2 ≤ x ≤ 2y`. -/
theorem sub_sterb (fx : Fin64 x) (fy : Fin64 y) (h1 : val x ≤ 2 * val y) (h2 : val y ≤ 2 * val x)
    (hx : val x ≤ 2 ^ 62) : Fin64 (x - y) ∧ val (x - y) = val x - val y := by
  have f := sub_fin fx fy (big64 (abs_le.2 ⟨by linarith only [h1, h2, hx],
    by linarith only [h1, h2, hx]⟩))
  refine ⟨f, ?_⟩
  rw [sub_val f]
  exact Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 (onGrid_val fx))
    ((onGrid_iff _).2 (onGrid_val fy)) h1 h2

end

/-- A rounded quotient times the divisor. -/
theorem div_rn_mul {x y : ℝ} (hy : 0 < y) :
    |y * Model.roundAt fmt (x / y) - x| ≤ |x| / 2 ^ 53 + y / 2 ^ 200 := by
  have h := rn_err (x / y)
  have e : y * Model.roundAt fmt (x / y) - x = y * (Model.roundAt fmt (x / y) - x / y) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hy]
  calc y * |Model.roundAt fmt (x / y) - x / y| ≤ y * (|x / y| / 2 ^ 53 + 1 / 2 ^ 200) :=
        mul_le_mul_of_nonneg_left h hy.le
    _ = _ := by rw [abs_div, abs_of_pos hy]; field_simp

/-- `|v| ≤ 4` is far from overflow. -/
theorem le_2_1023 {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- **A value near `a` rounds as `a`** when `a ± B` round alike. -/
theorem round_eq_of_tmd64 {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt fmt v = Model.roundAt fmt a := by
  have h1 := Model.roundAt_mono fmt (show a - B ≤ v by linarith only [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono fmt (show v ≤ a + B by linarith only [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono fmt (show a - B ≤ a by linarith only [hB])
  have h4 := Model.roundAt_mono fmt (show a ≤ a + B by linarith only [hB])
  rw [h] at h1 h3
  linarith only [h1, h2, h3, h4]

end Mathri.F64
