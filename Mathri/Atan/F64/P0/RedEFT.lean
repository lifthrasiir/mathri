/-
The exact and rounded steps shared by the reductions and combinations of the binary64 `atan_p0`,
`asin_p0` and `acos_p0` (`Mathri.Atan.F64.P0.Kernel`):

* `rn_err`, `rn_abs`: one rounding moves `z` by at most `|z|/2^53 + 2^-200`;
* `add_ok`, `sub_ok`, `mul_ok`, `div_ok`: an operation on values below `2^64` is finite and
  rounded once;
* `sub_sterb`: Sterbenz, `x - y` exact for `y/2 ≤ x ≤ 2y`;
* `div_rn_mul`: `y·RN(x/y)` is within `|x|/2^53 + y/2^200` of `x`;
* `one64`: the word `1`;
* `f2s_spec`: Fast2Sum `a64F2S a b`, exact for `|b| ≤ a/4`.
-/
import Mathri.Atan.F64.P0.Kernel
import Mathri.F64.EFT

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
theorem one64 : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
  have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  exact_mod_cast this

theorem onGrid_one : OnGrid 1 := by simpa using onGrid_int 1 (by norm_num)

/-- `2^-k` is a binary64 value. -/
theorem onGrid_pow (k : ℕ) (hk : k ≤ 1074) : OnGrid (1 / 2 ^ k) := by
  have := onGrid_of_int 1 (-(k : ℤ)) (by norm_num) (by omega)
  rwa [zpow_neg, zpow_natCast, Int.cast_one, one_mul, ← one_div] at this

theorem onGrid_two_mul {v : ℝ} (h : OnGrid v) : OnGrid (v + v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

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

/-- **Fast2Sum** `(s, t) = a64F2S a b` for `|b| ≤ a/4`: `s = RN(a + b)` and `s + t = a + b`. -/
theorem f2s_spec {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha0 : 1 / 2 ^ 100 ≤ val a)
    (ha1 : val a ≤ 2 ^ 10) (hb : |val b| ≤ val a / 4) :
    Fin64 (a64F2S a b).1 ∧ Fin64 (a64F2S a b).2 ∧
      val (a64F2S a b).1 = Model.roundAt fmt (val a + val b) ∧
      val (a64F2S a b).1 + val (a64F2S a b).2 = val a + val b := by
  unfold a64F2S
  dsimp only
  have hb' := abs_le.1 hb
  have hp : 0 < val a + val b := by linarith only [hb'.1, ha0]
  obtain ⟨fs, vs⟩ := add_ok fa fb (by rw [abs_of_pos hp]; linarith only [hb'.2, ha1])
  have hS := rn_err (val a + val b)
  rw [← vs, abs_of_pos hp] at hS
  have hS' := abs_le.1 hS
  obtain ⟨fd, vd⟩ := sub_sterb fs fa (by linarith only [hS'.2, hb'.2, ha0])
    (by linarith only [hS'.1, hb'.1, ha0]) (by linarith only [hS'.2, hb'.2, ha0, ha1])
  have hg : OnGrid (val b - val (a + b - a)) := by
    rw [vd, show val b - (val (a + b) - val a) = val a + val b - val (a + b) by ring, vs]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  obtain ⟨ft, vt⟩ := sub_ex fb fd hg (by
    rw [vd]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hS', hb', ha0, ha1])
  refine ⟨fs, ft, vs, ?_⟩
  rw [vt, vd]; ring

/-- A relative bound `2^-67` is one of `2^-65`. -/
theorem a64_le65 {d Y : ℝ} (h : |d| ≤ Y / 2 ^ 67) : |d| ≤ Y / 2 ^ 65 := by
  have h0 := abs_nonneg d
  have h4 : Y / 2 ^ 65 = 4 * (Y / 2 ^ 67) := by ring
  linarith only [h, h0, h4]

end Mathri.Atan
