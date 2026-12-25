/-
`hypotf` within `2^20` ulp: `α·max(|x|, |y|) + β·min(|x|, |y|)` in binary32 (`hypotfP20_spec`).

The line is `Mathri.Hypot.ab_real`, within `h/25`; binary32 adds `h/2^21` and `2^-148`
(`Mathri.Hypot.F32.dot_spec`), and `2^24·(1/25 + 2^-21) + 2 < 2^20`. Near the largest finite value the
last addition may give `+∞`, where `Mathri.Hypot.F32.coarse_spec` allows it.
-/
module

public import Mathri.Hypot.F32.Coarse
public import Mathri.Hypot.F32.Dot
public import Mathri.Hypot.Lines
import Mathri.F32.Decode
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `α = 62943/65536` in binary32. -/
def wAlphaF : Nat := 0x3f75df00

/-- `β = 3259/8192` in binary32. -/
def wBetaF : Nat := 0x3ecbb000

/-- The line `A·M + B·m` of the coefficient words `wa`, `wb`. -/
def lineF32 (wa wb : Nat) (M m : Binary32) : Binary32 :=
  (ExecFloat.Binary.ofNatBits wa : Binary32) * M + (ExecFloat.Binary.ofNatBits wb : Binary32) * m

/-- `|x|`. -/
def absW (x : Binary32) : Binary32 := ExecFloat.Binary.abs x

private theorem absW_spec {x : Binary32} (hx : Fin32 x) : Fin32 (absW x) ∧ val (absW x) = |val x| :=
  ⟨abs_fin hx, val_abs hx⟩

private theorem absW_zero {x : Binary32} (hx : Fin32 x) (h0 : val x = 0) :
    absW x = ExecFloat.Binary.ofNatBits 0 := abs_zero_word hx h0

/-- The kernel: `α·max + β·min` of `|x|` and `|y|`. -/
def abK (x y : Binary32) : Binary32 :=
  lineF32 wAlphaF wBetaF (if decide (absW x < absW y) = true then absW y else absW x)
    (if decide (absW x < absW y) = true then absW x else absW y)

/-- `hypot` within `2^20` ulp. -/
def hypotfP20 : Binary32 → Binary32 → Binary32 := hShell abK

set_option maxRecDepth 8000 in
/-- The kernel on `M ≥ m ≥ 0`. -/
private theorem ab_core {M m : Binary32} (fM : Fin32 M) (fm : Fin32 m) (hm0 : 0 ≤ val m)
    (hmM : val m ≤ val M) :
    (Fin32 (lineF32 wAlphaF wBetaF M m) ∧ |val (lineF32 wAlphaF wBetaF M m) - norm (val M) (val m)| ≤
        (1 / 25 + 1 / 2 ^ 21) * norm (val M) (val m) + 2 * 2 ^ (-149 : ℤ)) ∨
      (lineF32 wAlphaF wBetaF M m = inf32 ∧
        max32 < (1 + (1 / 25 + 1 / 2 ^ 21)) * norm (val M) (val m) + 2 * 2 ^ (-149 : ℤ)) := by
  obtain ⟨fα, vα⟩ := of_decodes (w := wAlphaF) (q := 62943 / 65536) (by decide +kernel)
  obtain ⟨fβ, vβ⟩ := of_decodes (w := wBetaF) (q := 3259 / 8192) (by decide +kernel)
  push_cast at vα vβ
  have hd := dot_spec fM fm hm0 hmM fα fβ (by rw [vα]; norm_num) (by rw [vα]; norm_num)
    (by rw [vβ]; norm_num) (by rw [vβ]; norm_num)
  rw [vα, vβ] at hd
  have hab := abs_le.1 (ab_real hm0 hmM)
  have hη := eta_two
  have hη0 : 0 ≤ η := (two_zpow_pos _).le
  have hh0 : 0 ≤ norm (val M) (val m) := Real.sqrt_nonneg _
  unfold norm at hh0 ⊢
  rw [max32_eq]
  unfold lineF32
  generalize Real.sqrt (val M ^ 2 + val m ^ 2) = h at *
  generalize 62943 / 65536 * val M + 3259 / 8192 * val m = S at *
  generalize (2 : ℝ) ^ (-149 : ℤ) = a at *
  generalize η = e0 at *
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
private theorem abK_spec {x y : Binary32} (hx : Fin32 x) (hy : Fin32 y) :
    (Fin32 (abK x y) ∧ |val (abK x y) - norm (val x) (val y)| ≤
        (1 / 25 + 1 / 2 ^ 21) * norm (val x) (val y) + 2 * 2 ^ (-149 : ℤ)) ∨
      (abK x y = inf32 ∧
        max32 < (1 + (1 / 25 + 1 / 2 ^ 21)) * norm (val x) (val y) + 2 * 2 ^ (-149 : ℤ)) := by
  obtain ⟨fa, va⟩ := absW_spec hx
  obtain ⟨fb, vb⟩ := absW_spec hy
  unfold abK
  by_cases hc : absW x < absW y
  · simp only [hc, decide_true, ite_true]
    have hle := ((F32.lt_iff fa fb).1 hc).le
    have := ab_core fb fa (by rw [va]; exact abs_nonneg _) hle
    rwa [norm, va, vb, sq_abs, sq_abs, add_comm (val y ^ 2) (val x ^ 2), ← norm] at this
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hle := not_lt.1 (fun h => hc ((F32.lt_iff fa fb).2 h))
    have := ab_core fa fb (by rw [vb]; exact abs_nonneg _) hle
    rwa [norm, va, vb, sq_abs, sq_abs, ← norm] at this

set_option maxRecDepth 8000 in
/-- **`hypot` within `2^20` ulp.** -/
theorem hypotfP20_spec : HypotSpec32 hypotfP20 20 := by
  refine coarse_spec (ε := 1 / 25 + 1 / 2 ^ 21) (K := 2) (fun x y hx hy => abK_spec hx hy) ?_
    (by norm_num) (by norm_num) (by norm_num)
  intro x y hx hy hx0 hy0
  unfold abK
  rw [absW_zero hx hx0, absW_zero hy hy0]
  decide

end Mathri.Hypot.F32
