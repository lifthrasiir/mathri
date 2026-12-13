/-
The exact and rounded steps shared by the reductions and combinations of the binary64 `atan_p0`,
`asin` and `acos` (`Mathri.Atan.F64.Kernel`):

* `f2s_spec`: Fast2Sum `a64F2S a b`, exact for `|b| ≤ a/4`;
* `prodF_spec`: the product `a64ProdF fm a b`, with FMA or without, as `Mathri.NoFma.nf_prod2`.
-/
module

public import Mathri.Atan.F64.Kernel
public import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
