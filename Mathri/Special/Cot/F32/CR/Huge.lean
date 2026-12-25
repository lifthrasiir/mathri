/-
The overflow of the binary32 `cot` and `csc` (`0 < |x| ≤ 2^-128`): the core returns `±2^200`, whose
rounding to nearest is that of every real beyond the overflow threshold `2^128 - 2^103`
(`huge_rn`, `nhuge_rn`), and whose ends enclose strictly every real beyond the largest finite
binary32 (`huge_enclX`, `nhuge_enclX`).
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.EndsSelEx
public import Mathri.F64.Mode
import Mathri.F32.Cell
import Mathri.F32.EndsX
import Mathri.F32.InShellSpec
import Mathri.F32.Decode
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Special.Cot

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (tail2FM EnclX)

/-- `2^200` and `-2^200` in binary64. -/
def wHuge : Nat := 0x4c70000000000000
def wNHuge : Nat := 0xcc70000000000000

private theorem maxR_eq : F32.maxR = (2 ^ 24 - 1) * 2 ^ 104 := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem round_huge {v : ℝ} (hv : 2 ^ 128 - 2 ^ 103 < v) :
    2 ^ 128 ≤ Model.roundAt F32.fmt v := by
  rcases le_or_gt (2 ^ 128) v with h | h
  · have g : Model.roundAt F32.fmt ((2 : ℝ) ^ 128) = 2 ^ 128 :=
      Model.roundAt_of_genericFormat F32.fmt
        ((F32.onGrid_iff _).2 ⟨1, 128, by norm_num, by norm_num, by norm_num⟩) .nearest
    have := Model.roundAt_mono F32.fmt h .nearest
    exact g ▸ this
  · have hc := F32.roundAt_cell .nearest 4278190079
      (by rw [show F32.g25 4278190079 = 2 ^ 128 - 2 ^ 103 by unfold F32.g25; norm_num]; exact hv)
      (by rw [show F32.g25 (4278190079 + 1) = 2 ^ 128 by unfold F32.g25; norm_num]; exact h)
    rw [hc, show F32.cellSel .nearest 4278190079 = 4278190079 + 1 from rfl]
    unfold F32.g25; norm_num

/-- **`RN(2^200) = +∞`** is the rounding of every `v > 2^128 - 2^103`. -/
theorem huge_rn {v : ℝ} (hv : 2 ^ 128 - 2 ^ 103 < v) :
    F32.IsRound .nearest v (rndM .nearest (f64w wHuge)) := by
  have hr := round_huge hv
  have hm : F32.maxR < 2 ^ 128 := by rw [maxR_eq]; norm_num
  have h0 : (0 : ℝ) < 2 ^ 128 := by norm_num
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_pos (h0.trans_le hr)]; linarith only [hr, hm]),
    ite_eq_left (h0.trans_le hr), ite_eq_right (by decide)]
  decide +kernel

/-- **`RN(-2^200) = -∞`** is the rounding of every `v < -(2^128 - 2^103)`. -/
theorem nhuge_rn {v : ℝ} (hv : v < -(2 ^ 128 - 2 ^ 103)) :
    F32.IsRound .nearest v (rndM .nearest (f64w wNHuge)) := by
  have hr := round_huge (v := -v) (by linarith only [hv])
  rw [Model.roundAt_neg_nearest] at hr
  have hm : F32.maxR < 2 ^ 128 := by rw [maxR_eq]; norm_num
  have h0 : (0 : ℝ) < 2 ^ 128 := by norm_num
  have hn : Model.roundAt F32.fmt v < 0 := by linarith only [hr, h0]
  unfold F32.IsRound
  rw [ite_eq_right (by rw [abs_of_neg hn]; linarith only [hr, hm]),
    ite_eq_right (not_lt.2 hn.le), ite_eq_right (by decide)]
  decide +kernel

private theorem max_enclX {f : ℝ} (h : F32.maxR < f) :
    EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) f := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, maxR_eq]; push_cast; rfl
  have h0 : 0 < F32.maxR := by rw [maxR_eq]; norm_num
  refine F32.enclX_of (F32.encl_max (by rw [hM]; exact h.le)) (fun z hz e => ?_)
    (fun _ _ e => ?_) (fun hn => absurd hn (by linarith only [h, h0]))
  · have := F32.abs_val_le_max hz
    rw [e, abs_of_pos (h0.trans h)] at this
    linarith only [this, h]
  · rw [hM] at e; linarith only [e, h0]

private theorem nmax_enclX {f : ℝ} (h : f < -F32.maxR) :
    EnclX (ExecFloat.Binary.ofNatBits 0xff800000) (ExecFloat.Binary.ofNatBits 0xff7fffff) f := by
  obtain ⟨-, hPv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  obtain ⟨-, hMv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -((2 ^ 24 - 1) * 2 ^ 104))
    (by decide +kernel)
  have hE := F32.encl_neg (F32.encl_max (f := -f) (by
    rw [hPv]; push_cast; rw [maxR_eq] at h; linarith only [h]))
  rw [neg_neg, show -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff800000 by decide,
    show -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) =
      ExecFloat.Binary.ofNatBits 0xff7fffff by decide] at hE
  have h0 : 0 < F32.maxR := by rw [maxR_eq]; norm_num
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) = -F32.maxR := by
    rw [hMv, maxR_eq]; push_cast; ring
  refine F32.enclX_of hE (fun z hz e => ?_) (fun hp => absurd hp (by linarith only [h, h0]))
    (fun _ _ e => ?_)
  · have := F32.abs_val_le_max hz
    rw [e, abs_of_neg (by linarith only [h, h0])] at this
    linarith only [this, h]
  · rw [hM] at e; linarith only [e, h0]

/-- The ends of `2^200`, `[M, +∞]`, enclose strictly every real above the largest finite `M`. -/
theorem huge_enclX {v : ℝ} (h : F32.maxR < v) :
    EnclX (tail2FM .nearest (f64w wHuge)).1 (tail2FM .nearest (f64w wHuge)).2.1 v := by
  rw [show tail2FM .nearest (f64w wHuge) =
    (ExecFloat.Binary.ofNatBits 0x7f7fffff, ExecFloat.Binary.ofNatBits 0x7f800000, ()) by
      decide +kernel]
  exact max_enclX h

/-- The ends of `-2^200`, `[-∞, -M]`, enclose strictly every real below `-M`. -/
theorem nhuge_enclX {v : ℝ} (h : v < -F32.maxR) :
    EnclX (tail2FM .nearest (f64w wNHuge)).1 (tail2FM .nearest (f64w wNHuge)).2.1 v := by
  rw [show tail2FM .nearest (f64w wNHuge) =
    (ExecFloat.Binary.ofNatBits 0xff800000, ExecFloat.Binary.ofNatBits 0xff7fffff, ()) by
      decide +kernel]
  exact nmax_enclX h

end Mathri.Special.Cot
