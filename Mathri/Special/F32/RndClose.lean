/-
A binary64 value within `2^-30` relatively of a real, rounded once to binary32, is within an ulp of it,
the overflow to `±∞` included (`rnd_close`). As `Mathri.F64.rnd_p0`, without a bound on the value.
-/
module

public import Mathri.Pow.Spec
public import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

private theorem rnd_eq (x : Model FloatFormat.binary64) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary64 FloatFormat.binary32 x = Model.roundDyadic FloatFormat.binary32 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem dyadic_sign (d : FloatLib.Numerics.Dyadic) :
    (d.negative = false → 0 ≤ d.toReal) ∧ (d.negative = true → d.toReal ≤ 0) := by
  rcases d with ⟨s, m, e⟩
  have h : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
  constructor <;> intro hs <;> subst hs <;>
    simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, ite_true, Bool.false_eq_true, ite_false] <;>
    linarith only [h]

private theorem rnd_half {z v : ℝ} (h : |z - v| ≤ 1 / 2 ^ 30 * |v| + 1 / 2 ^ 200) :
    |z - v| ≤ F32.ulp v / 2 := by
  have h1 := F32.ulp_ge v
  obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec v
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.ulp v := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) hc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h2
  have h3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 8 * (1 / 2 ^ 149) := by norm_num
  have h0 := abs_nonneg v
  linarith only [h, h1, h2, h3, h0]

/-- **A binary64 result rounded to binary32 is within an ulp** of a real it is within `2^-30` of
relatively, up to `2^-200`; it is `±∞` only where the largest finite binary32 is within an ulp. -/
theorem rnd_close {y : Binary64} {v : ℝ} (fy : Fin64 y)
    (h : |val y - v| ≤ 1 / 2 ^ 30 * |v| + 1 / 2 ^ 200) : Pow.Close32 (rndF y) v 0 := by
  obtain ⟨d, hd, hc⟩ := rnd_eq (ExecFloat.Binary.toModel y) fy
  have hv : val y = d.toReal := hd.symm
  by_cases hb : |Model.roundAt F32.fmt d.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal
  · left
    obtain ⟨h1, h2⟩ := (Model.roundDyadic_spec F32.fmt d).1 hb
    have e : F32.val (rndF y) = Model.roundAt F32.fmt (val y) := by
      unfold rndF F32.val
      refine (ExecFloat.Binary.toReal_ofModel _).trans ?_
      rw [hc, hv]; exact h2
    refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans (by rw [hc]; exact h1), ?_⟩
    rw [e, zpow_zero, one_mul]
    exact F32.faithful (rnd_half h)
  · right
    have hT : (340282356779733661637539395458142568448 : ℝ) ≤ |val y| := by
      by_contra hlt
      rw [not_le] at hlt
      apply hb
      rw [← hv]
      rcases le_total 0 (val y) with h0 | h0
      · exact round32_le_max h0 (by rwa [abs_of_nonneg h0] at hlt)
      · have := round32_le_max (v := -val y) (by linarith only [h0]) (by rwa [abs_of_nonpos h0] at hlt)
        rwa [Model.roundAt_neg_nearest, abs_neg] at this
    have ho : Model.roundDyadic F32.fmt d = Model.nativeOverflow F32.fmt d.negative :=
      (Model.roundDyadic_spec F32.fmt d).2 (by
        rw [F32.posMax_eq] at hb ⊢; norm_num at hb ⊢; exact hb)
    have hs := dyadic_sign d
    rw [← hv] at hs
    have b0 : (1 : ℝ) / 2 ^ 200 ≤ 1 := by norm_num
    have hvl : (340282356779733661637539395458142568448 : ℝ) * (1 - 1 / 2 ^ 29) ≤ |v| := by
      have h1 := abs_sub_abs_le_abs_sub (val y) v
      norm_num at h h1 hT b0 ⊢
      linarith only [h1, h, hT, b0]
    have hmx : Pow.max32 < |v| + 2 ^ (0 : ℤ) * F32.ulp v := by
      have h1 := F32.ulp_ge v
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
      rw [Pow.max32, zpow_zero, one_mul]
      norm_num at h1 hvl ⊢
      linarith only [h1, hvl]
    refine ⟨?_, hmx⟩
    have hsv : (v < 0 ↔ d.negative = true) := by
      have h1 := abs_le.1 h
      constructor
      · intro hn
        by_contra hd'
        have h2 := hs.1 (by simpa using hd')
        rw [abs_of_nonneg h2] at hT
        rw [abs_of_neg hn] at h1 hvl
        norm_num at h1 hvl hT b0
        linarith only [h1.2, hvl, hT, hn]
      · intro hd'
        have h2 := hs.2 hd'
        rw [abs_of_nonpos h2] at hT
        by_contra hn
        rw [not_lt] at hn
        rw [abs_of_nonneg hn] at h1 hvl
        norm_num at h1 hvl hT b0
        linarith only [h1.1, hvl, hT, hn]
    unfold rndF Pow.infOf32
    rw [hc, ho]
    by_cases hn : v < 0
    · rw [ite_eq_left hn, hsv.1 hn]; decide
    · rw [ite_eq_right hn, show d.negative = false by simpa using fun h => hn (hsv.2 h)]; decide

end Mathri.F64
