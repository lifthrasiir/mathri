/-
Ziv's rounding test of the fast paths of the correctly rounded binary64 `sinh`, as
`Mathri.Sinh.ch_ziv` (`cosh`'s) on a range that reaches down to `2^-27` and with a looser low part:
for a positive `y ∈ [2^-27, 2^40]`, if `h + l` is within `δ ≤ 2^-57·y` of `y` and
`|l| ≤ 2^-5·y`, the roundings `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-56)`,
bracket `RN(y)`; when they agree they are `RN(y)`.
-/
import Mathri.Sinh.F64.CR.Ziv

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test** on a positive `y ∈ [2^-27, 2^40]`. -/
theorem shCR_ziv {h l E : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 1 / 2 ^ 56) (hy : |val h + val l - y| ≤ δ) (hδ : δ ≤ y / 2 ^ 57)
    (hl : |val l| ≤ y / 2 ^ 5) (hlow : 1 / 2 ^ 27 ≤ y) (hy1 : y ≤ 2 ^ 40)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_small
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have hp : 1 / 2 ^ 28 ≤ H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hHy : y ≤ (1 + 1 / 2 ^ 4) * H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hH : H ≤ 2 ^ 41 := by linarith only [hyb2, hδ, hlb1, hy1, hlow]
  have hL1 : |L| ≤ 2 ^ 35 := by linarith only [hl, hy1]
  have fe : Fin64 (h * E) := mul_fin fh fE (le_2_1023' (by
    rw [hE, abs_mul, abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)]; norm_num; linarith only [hH]))
  have ee : |val (h * E) - H * val E| ≤ u * |H * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu, abs_of_pos (by positivity : (0 : ℝ) < H * (1 / 2 ^ 56))] at ee
  set ev := val (h * E) with hev
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  have be : |ev| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hey1, hey2, hp, hH, hη]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (le_2_1023' (by
    have := abs_sub L ev; linarith only [this, hL1, be]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (le_2_1023' (by
    have := abs_add_le L ev; linarith only [this, hL1, be]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have hev0 : 0 ≤ ev := by linarith only [hey1, hp, hη]
  rw [abs_of_nonneg hev0] at a1 a2
  have b1 : |val (l - h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l - h * E)) (L - ev)
    linarith only [this, e1, a1, hL1, be, hη, abs_of_nonneg hev0]
  have b2 : |val (l + h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l + h * E)) (L + ev)
    linarith only [this, e2, a2, hL1, be, hη, abs_of_nonneg hev0]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l - h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l + h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have hLy : |L| ≤ y / 2 ^ 5 := hl
  have c1 : H + d1 ≤ y := by
    linarith only [h1b2, a1, hLy, hey1, hey2, hyb2, hδ, hHy, hp, hη, hev0]
  have c2 : y ≤ H + d2 := by
    linarith only [h2b1, a2, hLy, hey1, hey2, hyb1, hδ, hHy, hp, hη, hev0]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

end Mathri.Sinh
