/-
`hypot` within `2^45` ulp (`hypotP45_spec`): the halved lines are within
`(1/800 + 2^-51)·h + 2^-1073` of `h/2` (`k4h_core`), and their doubling within
`(1/400 + 2^-49)·h + 5·2^-1074` of `h`, or `+∞` where that is allowed (`double_spec`);
`2^53·(1/400 + 2^-49) + 5 < 2^45`.
-/
module

public import Mathri.Hypot.F64.P45.Fn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 8000 in
/-- The doubling of the halved lines. -/
private theorem double_spec {L : Binary64} {h : ℝ} (fL : Fin64 L) (p0 : 0 ≤ val L) (h0 : 0 ≤ h)
    (e : |val L - h / 2| ≤ (1 / 800 + 1 / 2 ^ 51) * h + 4 * η) :
    (Fin64 (L + L) ∧ |val (L + L) - h| ≤ (1 / 400 + 1 / 2 ^ 49) * h + 5 * 2 ^ (-1074 : ℤ)) ∨
      (L + L = inf64 ∧ max64 < (1 + (1 / 400 + 1 / 2 ^ 49)) * h + 5 * 2 ^ (-1074 : ℤ)) := by
  have e' := abs_le.1 e
  have hη := eta_two
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  rw [max64_eq]
  rcases add_ovf fL fL (add_nonneg p0 p0) with ⟨f, v⟩ | ⟨hi, hgt⟩
  · left
    refine ⟨f, ?_⟩
    have r := round_err (val L + val L)
    rw [← v, abs_of_nonneg (add_nonneg p0 p0), show u = 1 / 2 ^ 53 by norm_num [u]] at r
    have r' := abs_le.1 r
    generalize val (L + L) = z at r'
    generalize (2 : ℝ) ^ (-1074 : ℤ) = a at hη
    rw [abs_le]; constructor
    · linarith only [r'.1, e'.1, e'.2, hη, hη0, h0, p0]
    · linarith only [r'.2, e'.1, e'.2, hη, hη0, h0, p0]
  · right
    refine ⟨hi, ?_⟩
    generalize (Model.posMaxFinite fmt).toReal = P at hgt ⊢
    generalize (2 : ℝ) ^ (-1074 : ℤ) = a at hη
    linarith only [hgt, e'.2, hη, hη0, h0]

private theorem k4K_spec {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    (Fin64 (k4K x y) ∧ |val (k4K x y) - norm (val x) (val y)| ≤
        (1 / 400 + 1 / 2 ^ 49) * norm (val x) (val y) + 5 * 2 ^ (-1074 : ℤ)) ∨
      (k4K x y = inf64 ∧
        max64 < (1 + (1 / 400 + 1 / 2 ^ 49)) * norm (val x) (val y) + 5 * 2 ^ (-1074 : ℤ)) := by
  obtain ⟨fa, va⟩ := absW_spec hx
  obtain ⟨fb, vb⟩ := absW_spec hy
  have hh0 : 0 ≤ norm (val x) (val y) := Real.sqrt_nonneg _
  unfold k4K
  by_cases hc : absW x < absW y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F64.lt_iff fa fb).1 hc).le
    obtain ⟨f, p, e⟩ := k4h_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rw [va, vb, sq_abs, sq_abs, add_comm (val y ^ 2) (val x ^ 2), ← norm] at e
    exact double_spec f p hh0 e
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F64.lt_iff fa fb).2 h))
    obtain ⟨f, p, e⟩ := k4h_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rw [va, vb, sq_abs, sq_abs, ← norm] at e
    exact double_spec f p hh0 e

set_option maxRecDepth 8000 in
/-- **`hypot` within `2^45` ulp.** -/
theorem hypotP45_spec : HypotSpec64 hypotP45 45 := by
  refine coarse_spec (ε := 1 / 400 + 1 / 2 ^ 49) (K := 5) (fun x y hx hy => k4K_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num)
  intro x y hx hy hx0 hy0
  unfold k4K
  rw [absW_zero hx hx0, absW_zero hy hy0]
  decide

end Mathri.Hypot.F64
