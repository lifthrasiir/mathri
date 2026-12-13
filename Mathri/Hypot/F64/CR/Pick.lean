/-
The choice of the correctly rounded binary64 `hypot` between the ends of its interval: with
`lo = RN(lr)`, `hi = RN(hr)` and `lr ≤ h ≤ hr`,

- `pick_eq`: if `lo = hi`, `RN(h) = lo`;
- `pick_lt`: if `lo < hi`, with `2^E ≤ lo < 2^(E+1)` and `hr - lr < q = 2^(E-53)`, the midpoint
  `m = lo + q` lies in `[lr, hr]`, `RN(h) = lo` below it and `RN(h) = hi` above it.
-/
module

public import Mathri.F64.Next
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem pick_eq {lo lr hr h : ℝ} (vlo : lo = Model.roundAt fmt lr)
    (vhi : lo = Model.roundAt fmt hr) (hl : lr ≤ h) (hh : h ≤ hr) : Model.roundAt fmt h = lo :=
  le_antisymm (vhi ▸ Model.roundAt_mono fmt hh) (vlo ▸ Model.roundAt_mono fmt hl)

theorem pick_lt {lo hi lr hr h : ℝ} {E : ℤ} (hE : -1022 ≤ E) (glo : OnGrid lo)
    (h1 : (2 : ℝ) ^ E ≤ lo) (h2 : lo < 2 ^ (E + 1))
    (vlo : lo = Model.roundAt fmt lr) (vhi : hi = Model.roundAt fmt hr) (hl : lr ≤ h)
    (hh : h ≤ hr) (hw : hr - lr < 2 ^ (E - 53)) (hlt : lo < hi) :
    lr ≤ lo + 2 ^ (E - 53) ∧ lo + 2 ^ (E - 53) ≤ hr ∧
      (h < lo + 2 ^ (E - 53) → Model.roundAt fmt h = lo) ∧
      (lo + 2 ^ (E - 53) < h → Model.roundAt fmt h = hi) := by
  have hq : (2 : ℝ) ^ (E - 52) = 2 * 2 ^ (E - 53) := by
    rw [show E - 52 = E - 53 + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  have hq0 := two_zpow_pos (E - 53)
  have hlr : lr ≤ lo + 2 ^ (E - 53) := by
    by_contra hc
    push Not at hc
    have := lt_rn_of_gt hE glo h1 h2 hc
    rw [← vlo] at this; exact lt_irrefl _ this
  have hhr : lo + 2 ^ (E - 53) ≤ hr := by
    by_contra hc
    push Not at hc
    have := rn_le_of_lt glo h1 hc
    rw [← vhi] at this; linarith only [this, hlt]
  refine ⟨hlr, hhr, fun hm => ?_, fun hm => ?_⟩
  · exact le_antisymm (rn_le_of_lt glo h1 hm) (vlo ▸ Model.roundAt_mono fmt hl)
  · -- `hi` is the next grid point `lo + 2q`
    have gn := onGrid_next hE glo h1 h2
    have hp := two_zpow_pos E
    have hhi : hi ≤ lo + 2 ^ (E - 52) := by
      rw [vhi]
      refine rn_le_of_lt (E := E) gn (by linarith only [h1, two_zpow_pos (E - 52)]) ?_
      rw [hq]; linarith only [hw, hlr, hq0]
    have hlo : lo < Model.roundAt fmt h := lt_rn_of_gt hE glo h1 h2 hm
    have hge := next_ge glo h1 (onGrid_roundAt h) hlo
    have hle : Model.roundAt fmt h ≤ hi := vhi ▸ Model.roundAt_mono fmt hh
    linarith only [hhi, hge, hle]

end Mathri.Hypot.F64
