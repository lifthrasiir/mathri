/-
The constants of the binary64 `ctgamma`, as good as `2^-53` allows.
-/
module

public import Mathri.Complex.Tgamma.F64.Core
public import Mathri.Complex.Tgamma.Shift
import Mathri.F64.Ops
import Mathri.Real.Log2Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import FloatLib.Numerics.Enclosure.Elementary.Image

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats
open Mathri.F64 (Fin64 val d64)

/-- `log(2π)/2` and `log(2π)`. -/
theorem hl_ok : (Fin64 (d64 hlW) ∧ |val (d64 hlW) - Real.log (2 * Real.pi) / 2| ≤ 1 / 2 ^ 53) ∧
    |val (d64 hlW)| ≤ 92 / 100 := by
  have h := F64.of_decodes (w := hlW) (q := 8277062471433909 / 9007199254740992) (by decide +kernel)
  obtain ⟨a, b⟩ := Real.log_two_pi_mem
  have e : val (d64 hlW) = 8277062471433909 / 9007199254740992 := h.2.trans (by norm_num)
  refine ⟨⟨h.1, ?_⟩, by rw [e, abs_of_pos (by norm_num)]; norm_num⟩
  rw [e, abs_le]; norm_num at a b ⊢
  constructor <;> linarith only [a, b]

theorem l2_ok : Fin64 (d64 l2W) ∧ |val (d64 l2W) - Real.log (2 * Real.pi)| ≤ 1 / 2 ^ 53 ∧
    Real.log (2 * Real.pi) ≤ 184 / 100 ∧ 183 / 100 ≤ Real.log (2 * Real.pi) := by
  have h := F64.of_decodes (w := l2W) (q := 8277062471433909 / 4503599627370496) (by decide +kernel)
  obtain ⟨a, b⟩ := Real.log_two_pi_mem
  have e : val (d64 l2W) = 8277062471433909 / 4503599627370496 := h.2.trans (by norm_num)
  refine ⟨h.1, ?_, by norm_num at b; linarith only [b], by norm_num at a; linarith only [a]⟩
  rw [e, abs_le]; norm_num at a b ⊢
  constructor <;> linarith only [a, b]

private theorem log2_mem : (693147180559945309417 / 10 ^ 21 : ℝ) - 1 / 2 ^ 62 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180559945309418 / 10 ^ 21 : ℝ) + 1 / 2 ^ 62 := by
  have hc : (FloatLib.Numerics.Enclosure.logInterval ⟨2, 2⟩ 66).lo ≥
        693147180559945309417 / 10 ^ 21 - 1 / 2 ^ 62 ∧
      (FloatLib.Numerics.Enclosure.logInterval ⟨2, 2⟩ 66).hi ≤
        693147180559945309418 / 10 ^ 21 + 1 / 2 ^ 62 := by
    set_option maxRecDepth 100000 in decide +kernel
  have hx : (⟨2, 2⟩ : FloatLib.Numerics.RationalInterval).Contains 2 := by
    unfold FloatLib.Numerics.RationalInterval.Contains
    constructor <;> norm_num
  have := FloatLib.Numerics.Enclosure.contains_logInterval (by norm_num) hx 66
  obtain ⟨c1, c2⟩ := hc
  have c1' : ((693147180559945309417 / 10 ^ 21 - 1 / 2 ^ 62 : ℚ) : ℝ) ≤ _ := Rat.cast_le.2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1' c2'
  exact ⟨c1'.trans this.1, this.2.trans c2'⟩

/-- `log(2^500 π)`. -/
theorem ls_ok : Fin64 (d64 lsW) ∧
    |val (d64 lsW) - (500 * Real.log 2 + Real.log Real.pi)| ≤ 260 * (1 / 2 ^ 53) ∧
    0 ≤ val (d64 lsW) ∧ val (d64 lsW) ≤ 348 := by
  have h := F64.of_decodes (w := lsW) (q := 6117125379408949 / 17592186044416) (by decide +kernel)
  obtain ⟨a, b⟩ := Real.log_two_pi_mem
  obtain ⟨c, d⟩ := log2_mem
  rw [Real.log_mul (by norm_num) Real.pi_ne_zero] at a b
  have e : val (d64 lsW) = 6117125379408949 / 17592186044416 := h.2.trans (by norm_num)
  refine ⟨h.1, ?_, by rw [e]; norm_num, by rw [e]; norm_num⟩
  rw [e, abs_le]; norm_num at a b c d ⊢
  constructor <;> linarith only [a, b, c, d]

private theorem log_c_mem : (-110810614667953272581 / 10 ^ 19 : ℝ) - 1 / 2 ^ 58 ≤
      Real.log (4545648566597531 / 295147905179352825856) ∧
    Real.log (4545648566597531 / 295147905179352825856) ≤
      (-110810614667953272581 / 10 ^ 19 : ℝ) + 1 / 2 ^ 58 := by
  have hc : (FloatLib.Numerics.Enclosure.logInterval
      ⟨4545648566597531 / 295147905179352825856, 4545648566597531 / 295147905179352825856⟩ 66).lo ≥
        -110810614667953272581 / 10 ^ 19 - 1 / 2 ^ 58 ∧
      (FloatLib.Numerics.Enclosure.logInterval
      ⟨4545648566597531 / 295147905179352825856, 4545648566597531 / 295147905179352825856⟩ 66).hi ≤
        -110810614667953272581 / 10 ^ 19 + 1 / 2 ^ 58 := by
    set_option maxRecDepth 100000 in decide +kernel
  have hx : (⟨4545648566597531 / 295147905179352825856, 4545648566597531 / 295147905179352825856⟩ :
      FloatLib.Numerics.RationalInterval).Contains (4545648566597531 / 295147905179352825856) := by
    unfold FloatLib.Numerics.RationalInterval.Contains
    constructor <;> norm_num
  have := FloatLib.Numerics.Enclosure.contains_logInterval (by norm_num) hx 66
  obtain ⟨c1, c2⟩ := hc
  have c1' := (Rat.cast_le (K := ℝ)).2 c1
  have c2' := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at c1' c2'
  exact ⟨c1'.trans this.1, this.2.trans c2'⟩

/-- `√(2π)·e^-12` over its approximation. -/
private theorem c_ratio : ∃ δ : ℝ, |δ| ≤ 1 / 2 ^ 56 ∧
    shiftC = 4545648566597531 / 295147905179352825856 * (1 + δ) := by
  obtain ⟨a, b⟩ := Real.log_two_pi_mem
  obtain ⟨c, d⟩ := log_c_mem
  set t := Real.log (2 * Real.pi) / 2 - 12 - Real.log (4545648566597531 / 295147905179352825856) with ht
  have t1 : |t| ≤ 1 / 2 ^ 57 := by
    rw [abs_le, ht]; norm_num at a b c d ⊢
    constructor <;> linarith only [a, b, c, d]
  refine ⟨Real.exp t - 1, ?_, ?_⟩
  · have h := Real.abs_exp_sub_one_le (t1.trans (by norm_num))
    norm_num at t1 ⊢; linarith only [h, t1]
  · unfold shiftC
    rw [add_sub_cancel, show Real.log (2 * Real.pi) / 2 - 12 =
      Real.log (4545648566597531 / 295147905179352825856) + t by rw [ht]; ring, Real.exp_add,
      Real.exp_log (by norm_num)]

theorem c_pos : 0 < shiftC := Real.exp_pos _

theorem c_ok : Fin64 (d64 cW) ∧ |val (d64 cW) - shiftC| ≤ 1 / 2 * (1 / 2 ^ 53) * shiftC ∧
    1 / 2 ^ 17 ≤ shiftC ∧ shiftC ≤ 1 := by
  have h := F64.of_decodes (w := cW) (q := 4545648566597531 / 295147905179352825856) (by decide +kernel)
  have e : val (d64 cW) = 4545648566597531 / 295147905179352825856 := h.2.trans (by norm_num)
  obtain ⟨δ, h1, h2⟩ := c_ratio
  obtain ⟨a, b⟩ := abs_le.1 h1
  refine ⟨h.1, ?_, ?_, ?_⟩ <;> rw [h2]
  · rw [e, abs_le]; norm_num at a b ⊢
    constructor <;> linarith only [a, b]
  · norm_num at a b ⊢; linarith only [a]
  · norm_num at a b ⊢; linarith only [b]

/-- `π/(√(2π)·e^-12)`. -/
theorem k_ok : Fin64 (d64 kW) ∧
    |val (d64 kW) - Real.pi / shiftC| ≤ 1 / 2 * (1 / 2 ^ 53) * (Real.pi / shiftC) := by
  have h := F64.of_decodes (w := kW) (q := 7008798422754621 / 34359738368) (by decide +kernel)
  have e : val (d64 kW) = 7008798422754621 / 34359738368 := h.2.trans (by norm_num)
  obtain ⟨δ, h1, h2⟩ := c_ratio
  obtain ⟨a, b⟩ := abs_le.1 h1
  refine ⟨h.1, ?_⟩
  have c0 := c_pos
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have q : |val (d64 kW) * shiftC - Real.pi| ≤ 1 / 2 * (1 / 2 ^ 53) * Real.pi := by
    rw [h2, e, abs_le]; norm_num at a b p1 p2 ⊢
    constructor <;> linarith only [a, b, p1, p2]
  rw [show val (d64 kW) - Real.pi / shiftC = (val (d64 kW) * shiftC - Real.pi) / shiftC by field_simp,
    abs_div, abs_of_pos c0, div_le_iff₀ c0, mul_assoc, div_mul_cancel₀ _ c0.ne']
  exact q

end Mathri.Complex.Tgamma.F64
