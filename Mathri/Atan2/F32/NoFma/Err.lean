/-
The errors of the general case of the FMA-free `atan2f` programs (`Mathri.Atan2.genFN`) before
the last rounding: with `q` within `2^-53·Q + 2^-200` of `Q = a/b ∈ (0, 1]`, the kernel `t(q)` is
within `(B + 2^-52)·Q + 2^-188` of `arctan Q` (`lo_err`), `B = ε + C + L/2^53` the bound of
`Mathri.Atan.atNT_abs`, and in the quadrants other than `x > 0`, `|y| ≤ |x|` the result
`r = C ∓ t` is within `B + 2^-49` of `G` (`hi_err`).
-/
module

public import Mathri.Atan2.F32.NoFma.Fn
public import Mathri.Atan2.F32.Kernel
import Mathri.Atan.F32.Arc
import Mathri.Atan.F32.P1.Err
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2.NoFma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats
open Mathri.Atan (AtPolyOK atNT atNT_abs wPI2 wPI wPI2_spec wPI_spec)

/-- `C ∓ t(q)` against `c₀ ∓ arctan Q`, `|C - c₀| ≤ 2^-52`. -/
theorem pm_err {t Cw : Binary64} (ft : Fin64 t) (fC : Fin64 Cw) {A c0 B : ℝ}
    (ht : |val t - A| ≤ B + 1 / 2 ^ 51) (hB : B ≤ 1 / 6) (hA0 : 0 ≤ A) (hA1 : A ≤ 1)
    (hC : |val Cw - c0| ≤ 1 / 2 ^ 52) (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 4) :
    (Fin64 (Cw - t) ∧ |val (Cw - t) - (c0 - A)| ≤ B + 1 / 2 ^ 49) ∧
    (Fin64 (Cw + t) ∧ |val (Cw + t) - (c0 + A)| ≤ B + 1 / 2 ^ 49) := by
  have bt : |val t| ≤ 2 := by
    have := abs_le.1 ht; rw [abs_le]; constructor <;> linarith only [this, hB, hA0, hA1]
  have bC : |val Cw| ≤ 5 := by
    have := abs_le.1 hC; rw [abs_le]; constructor <;> linarith only [this, hc0, hc1]
  obtain ⟨fs, es, -⟩ := rn_sub fC ft bC bt (by norm_num)
  obtain ⟨fa, ea, -⟩ := rn_add fC ft bC bt (by norm_num)
  have es' := weaken_η es
  have ea' := weaken_η ea
  have b1 : |val Cw - val t| ≤ 7 := (abs_sub _ _).trans (by linarith only [bC, bt])
  have b2 : |val Cw + val t| ≤ 7 := (abs_add_le _ _).trans (by linarith only [bC, bt])
  have hta := abs_le.1 ht
  have hCa := abs_le.1 hC
  refine ⟨⟨fs, ?_⟩, ⟨fa, ?_⟩⟩
  · have := abs_le.1 es'
    rw [abs_le]; constructor <;> linarith only [this, b1, hta, hCa, abs_nonneg (val Cw - val t)]
  · have := abs_le.1 ea'
    rw [abs_le]; constructor <;> linarith only [this, b2, hta, hCa, abs_nonneg (val Cw + val t)]

section
variable {pe : Binary64 → Binary64} {l : List ℚ} {EP MP L ε C : ℝ}
  (h : AtPolyOK pe l EP MP L ε) (hMP : MP + EP ≤ 1) (hL0 : 0 ≤ L) (hL : L ≤ 2 ^ 9)
  (hC : ((1 * (MP + EP) / 2 ^ 53 + 1 * EP) * (1 + 1 / 2 ^ 53) + 1 * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + 1 * MP) / 2 ^ 53 ≤ C)

include h hMP hL0 hL hC

/-- `t(q)` against `arctan Q`, `q` within `2^-53·Q + 2^-200` of `Q ∈ (0, 1]`. -/
theorem lo_err (hB0 : 0 ≤ ε + C + L / 2 ^ 53) (hB : ε + C + L / 2 ^ 53 ≤ 1 / 6)
    {q : Binary64} (fq : Fin64 q) (hq0 : 0 ≤ val q) (hq1 : val q ≤ 1) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hqQ : |val q - Q| ≤ 1 / 9007199254740992 * Q + 1 / 2 ^ 200) :
    Fin64 (atNT pe q) ∧
      |val (atNT pe q) - Real.arctan Q| ≤ (ε + C + L / 2 ^ 53 + 1 / 2 ^ 52) * Q + 1 / 2 ^ 188 := by
  obtain ⟨ft, et⟩ := atNT_abs h hMP hL0 hL hC fq hq0 hq1
  refine ⟨ft, ?_⟩
  set B := ε + C + L / 2 ^ 53
  have hl := Mathri.Atan.P1.atan_lip (le_refl 0) hq0 hQ0
  rw [show (1 : ℝ) + 0 ^ 2 = 1 by norm_num, div_one] at hl
  have hq := (abs_le.1 hqQ).2
  have k : B * val q ≤ B * (Q + 1 / 9007199254740992 * Q + 1 / 2 ^ 200) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) hB0
  have k2 : B * (1 / 9007199254740992 * Q) ≤ 1 / 9007199254740992 * Q := by
    have := mul_le_mul_of_nonneg_right hB (show 0 ≤ 1 / 9007199254740992 * Q by positivity)
    linarith only [this, hQ0]
  have k3 : B * (1 / 2 ^ 200) ≤ 1 / 2 ^ 200 := by linarith only [hB]
  have tri := abs_sub_le (val (atNT pe q)) (Real.arctan (val q)) (Real.arctan Q)
  linarith only [tri, et, hl, hqQ, k, k2, k3]

/-- `r` in the quadrants other than `x > 0`, `|y| ≤ |x|`: within `B + 2^-49` of `F`. -/
theorem hi_err (hB0 : 0 ≤ ε + C + L / 2 ^ 53) (hB : ε + C + L / 2 ^ 53 ≤ 1 / 6)
    {q : Binary64} (fq : Fin64 q) (hq0 : 0 ≤ val q) (hq1 : val q ≤ 1) {Q : ℝ} (hQ0 : 0 ≤ Q)
    (hQ1 : Q ≤ 1) (hqQ : |val q - Q| ≤ 1 / 9007199254740992 * Q + 1 / 2 ^ 200) (xpos inv : Bool)
    (hk : ¬ (xpos = true ∧ inv = false)) :
    Fin64 (a2fRN pe xpos inv q) ∧
      |val (a2fRN pe xpos inv q) - a2fG xpos inv Q| ≤ ε + C + L / 2 ^ 53 + 1 / 2 ^ 49 := by
  obtain ⟨ft, et⟩ := lo_err h hMP hL0 hL hC hB0 hB fq hq0 hq1 hQ0 hqQ
  have ht : |val (atNT pe q) - Real.arctan Q| ≤ ε + C + L / 2 ^ 53 + 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left hQ1 (by linarith only [hB0] :
      (0 : ℝ) ≤ ε + C + L / 2 ^ 53 + 1 / 2 ^ 52)
    linarith only [et, this]
  have hA0 := Real.arctan_nonneg.2 hQ0
  have hA1 : Real.arctan Q ≤ 1 := (Real.arctan_le_self hQ0).trans hQ1
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_lt_four
  obtain ⟨f2, e2⟩ := wPI2_spec
  obtain ⟨f1, e1⟩ := wPI_spec
  have e2' : |val (f64w wPI2) - Real.pi / 2| ≤ 1 / 2 ^ 52 := e2.trans (by linarith only [hp4])
  have e1' : |val (f64w wPI) - Real.pi| ≤ 1 / 2 ^ 52 := e1.trans (by linarith only [hp4])
  have p2 := pm_err ft f2 ht hB hA0 hA1 e2' (by linarith only [hp3]) (by linarith only [hp4])
  have p1 := pm_err ft f1 ht hB hA0 hA1 e1' (by linarith only [hp3]) (by linarith only [hp4])
  cases xpos <;> cases inv
  · exact p1.1
  · exact p2.2
  · exact absurd ⟨rfl, rfl⟩ hk
  · exact p2.1

end

end Mathri.Atan2.NoFma
