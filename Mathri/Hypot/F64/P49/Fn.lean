/-
`hypot` within `2^49` ulp: `α·max(|x|, |y|) + β·min(|x|, |y|)` (`hypotP49_spec`).

The line is `Mathri.Hypot.ab_real`, within `h/25`; binary64 adds `h/2^50` and `2^-1073`
(`Mathri.Hypot.F64.dot_spec`), and `2^53·(1/25 + 2^-50) + 2 < 2^49`. Near the largest finite
value the last addition may give `+∞`, where `Mathri.Hypot.F64.coarse_spec` allows it.
-/
module

public import Mathri.Hypot.F64.Coarse
public import Mathri.Hypot.F64.Dot
public import Mathri.Hypot.Lines

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The kernel: `α·max + β·min` of `|x|` and `|y|`. -/
def abK (x y : Binary64) : Binary64 :=
  lineF wAlpha wBeta (if decide (absW x < absW y) = true then absW y else absW x)
    (if decide (absW x < absW y) = true then absW x else absW y)

/-- `hypot` within `2^49` ulp. -/
def hypotP49 : Binary64 → Binary64 → Binary64 := hShell abK

set_option maxRecDepth 8000 in
/-- The kernel on `M ≥ m ≥ 0`. -/
private theorem ab_core {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m) (hm0 : 0 ≤ val m)
    (hmM : val m ≤ val M) :
    (Fin64 (lineF wAlpha wBeta M m) ∧ |val (lineF wAlpha wBeta M m) - norm (val M) (val m)| ≤
        (1 / 25 + 1 / 2 ^ 50) * norm (val M) (val m) + 2 * 2 ^ (-1074 : ℤ)) ∨
      (lineF wAlpha wBeta M m = inf64 ∧
        max64 < (1 + (1 / 25 + 1 / 2 ^ 50)) * norm (val M) (val m) + 2 * 2 ^ (-1074 : ℤ)) := by
  obtain ⟨fα, vα⟩ := of_decodes (w := wAlpha) (q := 62943 / 65536) (by decide +kernel)
  obtain ⟨fβ, vβ⟩ := of_decodes (w := wBeta) (q := 3259 / 8192) (by decide +kernel)
  push_cast at vα vβ
  have hd := dot_spec fM fm hm0 hmM fα fβ (by rw [vα]; norm_num) (by rw [vα]; norm_num)
    (by rw [vβ]; norm_num) (by rw [vβ]; norm_num)
  rw [vα, vβ] at hd
  have hab := abs_le.1 (ab_real hm0 hmM)
  have hη := eta_two
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hh0 : 0 ≤ norm (val M) (val m) := Real.sqrt_nonneg _
  unfold norm at hh0 ⊢
  rw [max64_eq]
  unfold lineF
  generalize Real.sqrt (val M ^ 2 + val m ^ 2) = h at *
  generalize 62943 / 65536 * val M + 3259 / 8192 * val m = S at *
  generalize (2 : ℝ) ^ (-1074 : ℤ) = a at *
  rcases hd with ⟨f, -, e⟩ | ⟨hi, hgt⟩
  · left
    refine ⟨f, ?_⟩
    have e' := abs_le.1 e
    generalize val _ = z at e'
    rw [abs_le]; constructor
    · linarith only [e'.1, hab.1, hab.2, hη, hh0]
    · linarith only [e'.2, hab.1, hab.2, hη, hh0]
  · right
    refine ⟨hi, ?_⟩
    generalize (Model.posMaxFinite fmt).toReal = P at hgt ⊢
    linarith only [hgt, hab.2, hη, hh0, hη0]

set_option maxRecDepth 8000 in
private theorem abK_spec {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) :
    (Fin64 (abK x y) ∧ |val (abK x y) - norm (val x) (val y)| ≤
        (1 / 25 + 1 / 2 ^ 50) * norm (val x) (val y) + 2 * 2 ^ (-1074 : ℤ)) ∨
      (abK x y = inf64 ∧
        max64 < (1 + (1 / 25 + 1 / 2 ^ 50)) * norm (val x) (val y) + 2 * 2 ^ (-1074 : ℤ)) := by
  obtain ⟨fa, va⟩ := absW_spec hx
  obtain ⟨fb, vb⟩ := absW_spec hy
  unfold abK
  by_cases hc : absW x < absW y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F64.lt_iff fa fb).1 hc).le
    have := ab_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rwa [norm, va, vb, sq_abs, sq_abs, add_comm (val y ^ 2) (val x ^ 2), ← norm] at this
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F64.lt_iff fa fb).2 h))
    have := ab_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rwa [norm, va, vb, sq_abs, sq_abs, ← norm] at this

set_option maxRecDepth 8000 in
/-- **`hypot` within `2^49` ulp.** -/
theorem hypotP49_spec : HypotSpec64 hypotP49 49 := by
  refine coarse_spec (ε := 1 / 25 + 1 / 2 ^ 50) (K := 2) (fun x y hx hy => abK_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num)
  intro x y hx hy hx0 hy0
  unfold abK
  rw [absW_zero hx hx0, absW_zero hy hy0]
  decide

end Mathri.Hypot.F64
