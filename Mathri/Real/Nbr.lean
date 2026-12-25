/-
The neighbour test over the reals, for either format and either sign (`Mathri.F64.NbrS`,
`Mathri.F32.Nbr`): two neighbours `M·2^J` and `(M+1)·2^J` of a grid, the roundings of values near
`V - w` and `V + w` for `w = 2^i·(1 - δ)`, enclose strictly every `Y` near `V`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Real

/-- `2^j` is at least `δ·2^i` from `2^i·(1 - δ)`. -/
theorem half_sep {δ : ℝ} (hδ : δ ≤ 1 / 4) (i j : ℤ) :
    δ * 2 ^ i ≤ |(2 : ℝ) ^ j - 2 ^ i * (1 - δ)| := by
  have hp : (0 : ℝ) < 2 ^ i := zpow_pos (by norm_num) i
  rcases le_or_gt i j with h | h
  · have : (2 : ℝ) ^ i ≤ 2 ^ j := zpow_le_zpow_right₀ (by norm_num) h
    exact le_abs.2 (.inl (by linarith only [this]))
  · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ i := zpow_le_zpow_right₀ (by norm_num) h
    rw [zpow_add₀ (by norm_num), zpow_one] at this
    have := mul_le_mul_of_nonneg_right hδ hp.le
    exact le_abs.2 (.inr (by linarith only [this, ‹(2 : ℝ) ^ j * 2 ≤ 2 ^ i›]))

/-- A value that rounds to `g` rather than to `g'`, `2s` above it, is at most `s` above `g`. -/
private theorem le_mid {g g' s z r : ℝ} (hs : 0 < s) (hg : g' = g + 2 * s) (hr : r = g)
    (h : |r - z| ≤ |g' - z|) : z ≤ g + s := by
  by_contra hc
  rw [hr, abs_of_neg (by linarith only [hc, hs])] at h
  rcases le_abs.1 h with h | h <;> linarith only [h, hc, hg, hs]

private theorem mid_le {g g' s z r : ℝ} (hs : 0 < s) (hg : g' = g - 2 * s) (hr : r = g)
    (h : |r - z| ≤ |g' - z|) : g - s ≤ z := by
  by_contra hc
  rw [hr, abs_of_pos (by linarith only [hc, hs])] at h
  rcases le_abs.1 h with h | h <;> linarith only [h, hc, hg, hs]

/-- **The neighbour test over the reals.** `l` and `h` are the roundings (`rd`, to a nearest point of
the grid `G`) of `A` and `B`, within `ε` of `V - w` and `V + w`, and neighbours in some order: then
`l < h` and a `Y` within `e` of `V` is strictly between them. -/
theorem nbr_real {rd : ℝ → ℝ} {G : ℝ → Prop} (hrd : ∀ g, G g → ∀ z, |rd z - z| ≤ |g - z|)
    {M J i : ℤ} (g0 : G (((M - 1 : ℤ) : ℝ) * 2 ^ J)) (g1 : G ((M : ℝ) * 2 ^ J))
    (g2 : G (((M + 1 : ℤ) : ℝ) * 2 ^ J)) (g3 : G (((M + 2 : ℤ) : ℝ) * 2 ^ J))
    {l h A B V w Y e ε δ : ℝ}
    (hlh : (l = M * 2 ^ J ∧ h = (M + 1) * 2 ^ J) ∨ (h = M * 2 ^ J ∧ l = (M + 1) * 2 ^ J))
    (vl : l = rd A) (vh : h = rd B) (hA : |A - (V - w)| ≤ ε) (hB : |B - (V + w)| ≤ ε)
    (hw : w = 2 ^ i * (1 - δ)) (hδ : δ ≤ 1 / 4) (hV : |V - Y| ≤ e) (he : e + ε < δ * 2 ^ i) :
    l = M * 2 ^ J ∧ h = (M + 1) * 2 ^ J ∧ l < Y ∧ Y < h := by
  have hs0 : (0 : ℝ) < 2 ^ (J - 1) := zpow_pos (by norm_num) _
  have hx : (2 : ℝ) ^ J = 2 * 2 ^ (J - 1) := by rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  have hs := half_sep hδ i (J - 1)
  rw [← hw] at hs
  have hi : (0 : ℝ) < 2 ^ i := zpow_pos (by norm_num) i
  have hδi := mul_le_mul_of_nonneg_right hδ hi.le
  have he0 : 0 ≤ e := (abs_nonneg _).trans hV
  push_cast at g0 g2 g3
  rw [hx] at g0 g1 g2 g3 hlh ⊢
  set s := (2 : ℝ) ^ (J - 1)
  obtain ⟨A1, A2⟩ := abs_le.1 hA
  obtain ⟨B1, B2⟩ := abs_le.1 hB
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  rcases hlh with ⟨hl, hh⟩ | ⟨hh, hl⟩
  · refine ⟨hl, hh, ?_⟩
    have a1 := mid_le hs0 (by rw [hl]; ring) vl.symm (hrd _ g0 A)
    have a2 := le_mid hs0 (by rw [hl]; ring) vl.symm (hrd _ g2 A)
    have b1 := mid_le hs0 (by rw [hh]; ring) vh.symm (hrd _ g1 B)
    have b2 := le_mid hs0 (by rw [hh]; ring) vh.symm (hrd _ g3 B)
    have hd : h = l + 2 * s := by rw [hh, hl]; ring
    constructor
    · rcases le_abs.1 hs with k | k
      · linarith only [k, he, b1, hd, B2, V2]
      · linarith only [k, he, a1, A2, V2]
    · rcases le_abs.1 hs with k | k
      · linarith only [k, he, a2, hd, A1, V1]
      · linarith only [k, he, b2, B1, V1]
  · exfalso
    have a1 := mid_le hs0 (by rw [hl]; ring) vl.symm (hrd _ g1 A)
    have b2 := le_mid hs0 (by rw [hh]; ring) vh.symm (hrd _ g2 B)
    have hd : l = h + 2 * s := by rw [hh, hl]; ring
    linarith only [a1, b2, hd, A2, B1, hw, hδi, he, he0, hi]

end Mathri.Real
