/-
The overflowing paths of the binary32 `tgamma`: `rnd(2^200)` rounds in every mode as any real above
the overflow threshold `2^128 - 2^103` does (`huge_isRound`; between the threshold and `2^128`,
both lie in the cell `(2^128 - 2^103, 2^128)`), and `rnd(-2^200)` as any real at most `-2^128`
(`nhuge_isRound`).
-/
module

public import Mathri.Tgamma.F32.Fn
public import Mathri.F32.Directed
import Mathri.F32.Cell
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

private theorem maxR_lt : F32.maxR < 2 ^ 128 := by rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem g128 (m : Mode) : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) m = 2 ^ 128 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) m

private theorem gm128 (m : Mode) : Model.roundAt F32.fmt (-(2 : ℝ) ^ 128) m = -2 ^ 128 :=
  Model.roundAt_of_genericFormat F32.fmt
    ((F32.onGrid_iff _).2 ⟨-1, 128, by norm_num, by norm_num, by norm_num⟩) m

private theorem maxW : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  refine ⟨hMf, ?_⟩
  rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num

private theorem nmaxW : F32.Fin32 (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) = -F32.maxR := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
    (by decide +kernel)
  refine ⟨hMf, ?_⟩
  rw [hMv, F32.maxR, F32.posMax_eq]; push_cast; norm_num

private theorem big_pos (m : Mode) {v : ℝ} (hv : 2 ^ 128 ≤ v) :
    F32.IsRound m v (rndM m (f64w wHuge)) := by
  have hr : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt v m := g128 m ▸ Model.roundAt_mono F32.fmt hv m
  have hmax := maxR_lt
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_left (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wHuge) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wHuge]
    rw [hD]; exact maxW
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wHuge, F32.pinf]

/-- **`rnd(-2^200)`** rounds as a `v ≤ -2^128` does. -/
theorem nhuge_isRound (m : Mode) {v : ℝ} (hv : v ≤ -2 ^ 128) :
    F32.IsRound m v (rndM m (f64w wNHuge)) := by
  have hr : Model.roundAt F32.fmt v m ≤ -2 ^ 128 := gm128 m ▸ Model.roundAt_mono F32.fmt hv m
  have hmax := maxR_lt
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_neg (by linarith only [hr])]; linarith only [hr, hmax]),
    ite_eq_right (by linarith only [hr])]
  split_ifs with hm
  · have hD : rndM m (f64w wNHuge) = ExecFloat.Binary.ofNatBits 0xff7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wNHuge]
    rw [hD]; exact nmaxW
  · cases m <;> first | exact (hm (by decide)).elim | float_decide [rndM, f64w, wNHuge, F32.ninf]

/-! ## The top cell `(2^128 - 2^103, 2^128)` -/

private theorem gTop : F32.g25 4278190079 = 2 ^ 128 - 2 ^ 103 := by unfold F32.g25; norm_num
private theorem gInf : F32.g25 (4278190079 + 1) = 2 ^ 128 := by unfold F32.g25; norm_num
private theorem gMax : F32.g25 4278190078 = F32.maxR := by
  unfold F32.g25; rw [F32.maxR, F32.posMax_eq]; norm_num

/-- **`rnd(2^200)`** rounds as a `v > 2^128 - 2^103` does. -/
theorem huge_isRound (m : Mode) {v : ℝ} (hv : 2 ^ 128 - 2 ^ 103 < v) :
    F32.IsRound m v (rndM m (f64w wHuge)) := by
  rcases le_or_gt (2 ^ 128) v with h | h
  · exact big_pos m h
  have hc := F32.roundAt_cell m 4278190079 (by rw [gTop]; exact hv) (by rw [gInf]; exact h)
  have hmax := maxR_lt
  have hm0 : 0 < F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  unfold F32.IsRound
  rw [hc]
  cases m
  all_goals first
    | (rw [show F32.cellSel .down 4278190079 = 4278190078 from rfl, gMax,
          ite_eq_left (by rw [abs_of_pos hm0])]
       have hD : rndM .down (f64w wHuge) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
         float_decide [rndM, f64w, wHuge]
       rw [hD]; exact ⟨maxW.1, maxW.2, fun h => absurd h hm0.ne'⟩)
    | (rw [show F32.cellSel .towardZero 4278190079 = 4278190078 from rfl, gMax,
          ite_eq_left (by rw [abs_of_pos hm0])]
       have hD : rndM .towardZero (f64w wHuge) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
         float_decide [rndM, f64w, wHuge]
       rw [hD]; exact ⟨maxW.1, maxW.2, fun h => absurd h hm0.ne'⟩)
    | (rw [show ∀ m', m' ≠ Model.IEEERoundingMode.down → m' ≠ .towardZero →
            F32.cellSel m' 4278190079 = 4278190079 + 1 from fun m' h1 h2 => by
              cases m' <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
          ] <;> try decide
       rw [gInf, ite_eq_right (by rw [abs_of_pos (by norm_num)]; linarith only [hmax]),
         ite_eq_left (by norm_num)]
       float_decide [rndM, f64w, wHuge, F32.pinf])

end Mathri.Tgamma
