/-
The exact and rounded steps shared by the reductions and combinations of the binary64 `atan_p0`,
`asin` and `acos` (`Mathri.Atan.F64.Kernel`):

* `rn_err`, `rn_abs`: one rounding moves `z` by at most `|z|/2^53 + 2^-200`;
* `add_ok`, `sub_ok`, `mul_ok`, `div_ok`: an operation on values below `2^64` is finite and
  rounded once;
* `sub_sterb`: Sterbenz, `x - y` exact for `y/2 ≤ x ≤ 2y`;
* `div_rn_mul`: `y·RN(x/y)` is within `|x|/2^53 + y/2^200` of `x`;
* `one64`: the word `1`;
* `f2s_spec`: Fast2Sum `a64F2S a b`, exact for `|b| ≤ a/4`;
* `prodF_spec`: the product `a64ProdF fm a b`, with FMA or without, as `Mathri.NoFma.nf_prod2`.
-/
import Mathri.Atan.F64.Kernel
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

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 2000 in
/-- **The product** `a64ProdF fm a b`, with FMA or without: the bounds of `Mathri.NoFma.nf_prod2`,
for `2^-64 ≤ |a| ≤ 2` and `b` zero or `2^-200 ≤ |b| ≤ 2^64`. -/
theorem prodF_spec (fm : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : 1 / 2 ^ 64 ≤ |val a|) (ha1 : |val a| ≤ 2) (hb0 : val b = 0 ∨ 1 / 2 ^ 200 ≤ |val b|)
    (hb1 : |val b| ≤ 2 ^ 64) :
    Fin64 (a64ProdF fm a b).1 ∧ Fin64 (a64ProdF fm a b).2 ∧
      |val a * val b - val (a64ProdF fm a b).1| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) ∧
      |val (a64ProdF fm a b).2 - (val a * val b - val (a64ProdF fm a b).1)| ≤
        1 / 2 ^ 73 * (|val a| * |val b|) + 1 / 2 ^ 190 := by
  cases fm
  · exact NoFma.nf_prod2 fa fb ha0 ha1 hb0 hb1
  rw [show a64ProdF true a b = (a * b, ExecFloat.Binary.fma a b (-(a * b))) from rfl]
  dsimp only
  have hab : |val a * val b| = |val a| * |val b| := abs_mul _ _
  have hb0' : 0 ≤ |val b| := abs_nonneg _
  have hM : |val a| * |val b| ≤ 2 ^ 65 := by
    have := mul_le_mul ha1 hb1 hb0' (by norm_num); linarith only [this]
  have f1 : Fin64 (a * b) := mul_fin fa fb (by
    rw [hab]; refine hM.trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by rfl, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  have v1 := mul_val f1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by
    show (2 : ℝ) ^ (-1075 : ℤ) ≤ _
    rw [show (2 : ℝ) ^ (-1075 : ℤ) = 1 / 2 ^ 1075 by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  -- the product: exact for `b = 0`, else within `2^-53` and `η`, below `2^-23` for `|a·b| ≥ 2^-264`
  have hP : |val a * val b - val (a * b)| ≤ 1 / 2 ^ 23 * (|val a| * |val b|) := by
    rcases hb0 with hb | hb
    · rw [v1, hb, mul_zero, roundAt_of_onGrid onGrid_zero]; simp
    · have r := round_err (val a * val b)
      rw [← v1, hab, hu, abs_sub_comm] at r
      generalize η = E at r hη
      have hl : 1 / 2 ^ 264 ≤ |val a| * |val b| := by
        have := mul_le_mul ha0 hb (by norm_num) (abs_nonneg _)
        rw [show (1 : ℝ) / 2 ^ 64 * (1 / 2 ^ 200) = 1 / 2 ^ 264 by norm_num] at this; exact this
      linarith only [r, hl, hη]
  have hP' := abs_le.1 hP
  have hr : |val a * val b + val (-(a * b))| ≤ 2 ^ (1023 : ℤ) := by
    rw [val_neg f1, ← sub_eq_add_neg]; refine hP.trans ?_
    have : (1 : ℝ) / 2 ^ 23 * (|val a| * |val b|) ≤ 2 ^ 64 := by linarith only [hM]
    have hbig := big64 (v := (2 : ℝ) ^ 64) (le_of_eq (abs_of_pos (by norm_num)))
    rw [abs_of_pos (by norm_num)] at hbig
    exact this.trans hbig
  have f2 := fma_fin fa fb (neg_fin f1) hr
  refine ⟨f1, f2, hP, ?_⟩
  rw [fma_val f2, val_neg f1, ← sub_eq_add_neg]
  have r := round_err (val a * val b - val (a * b))
  rw [hu] at r
  have hm : |val a * val b - val (a * b)| / 2 ^ 53 ≤ 1 / 2 ^ 76 * (|val a| * |val b|) := by
    linarith only [hP]
  have h0 : 0 ≤ |val a| * |val b| := mul_nonneg (abs_nonneg _) hb0'
  generalize η = E at r hη
  generalize |val a * val b - val (a * b)| = D at r hm
  linarith only [r, hm, hη, h0]

end Mathri.Atan
