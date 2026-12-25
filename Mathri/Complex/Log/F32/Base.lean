/-
The three bases of the binary32 complex logarithms: `L = 1`, `log 2` and `log 10`, with the word of
`RN(1/L)` (`scale1`, `scale2`, `scale10`), and the certified real functions of each base in the form
`Mathri.Complex.Log.F32.Re` uses (`logs1`, `logs2`, `logs10`).
-/
module

public import Mathri.Complex.Log.F32.Arg
public import Mathri.Complex.Log.F32.Re
public import Mathri.Log.Spec
public import Mathri.Log2.Spec
public import Mathri.Log10.Spec
public import Mathri.Log1p.Spec
public import Mathri.Log2p1.Spec
public import Mathri.Log10p1.Spec
import Mathri.Log10p1.Real
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val d64)

/-- `RN(1/log 2)` and `RN(1/log 10)`. -/
def wInvLn2 : ℕ := 0x3ff71547652b82fe
def wInvLn10 : ℕ := 0x3fdbcb7b1526e50e

/-! ## The scales -/

theorem scale1 : ScaleOK none 1 where
  lo := by norm_num
  hi := by norm_num
  one _ := rfl
  near c h := by cases h
  zero := by decide

/-- A rational `q` with `|q·L - 1| ≤ 2^-28` is `1/L` to within `2^-28` of itself. -/
private theorem near_inv {w : ℕ} {q : ℚ} {L : ℝ} (hw : F64.decodes w q = true) (hL : 0 < L)
    (h : |(q : ℝ) * L - 1| ≤ 2 ^ (-28 : ℤ)) : Rel (d64 w) (1 / L) (2 ^ (-28 : ℤ)) := by
  obtain ⟨f, v⟩ := F64.of_decodes hw
  refine ⟨f, ?_⟩
  have e : val (d64 w) - 1 / L = ((q : ℝ) * L - 1) / L := by rw [v]; field_simp
  rw [e, abs_div, abs_of_pos hL, abs_of_pos (one_div_pos.2 hL), mul_one_div]
  exact div_le_div_of_nonneg_right h hL.le

theorem scale2 : ScaleOK (some wInvLn2) (Real.log 2) := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  refine ⟨by linarith only [h1], by linarith only [h2], (fun h => by cases h), ?_, by decide⟩
  rintro c ⟨⟩
  refine near_inv (q := 3248660424278399 / 2251799813685248) (by decide +kernel)
    (by linarith only [h1]) ?_
  push_cast
  rw [abs_le]; norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem scale10 : ScaleOK (some wInvLn10) (Real.log 10) := by
  obtain ⟨h1, h2⟩ := _root_.Mathri.Log10p1.log10_mem
  refine ⟨le_trans (by norm_num) h1, h2.trans (by norm_num), (fun h => by cases h), ?_, by decide⟩
  rintro c ⟨⟩
  refine near_inv (q := 3911776933737095 / 9007199254740992) (by decide +kernel)
    (lt_of_lt_of_le (by norm_num) h1) ?_
  push_cast
  rw [abs_le]; norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

/-! ## The real functions -/

set_option maxRecDepth 10000 in
theorem logs1 {lg lp : Binary64 → Binary64} (h : _root_.Mathri.Log.LogSpec64CR lg)
    (h1 : _root_.Mathri.Log1p.Log1pSpec64CR lp) : LogsOK 1 lg lp where
  lg_rn x f hx := by rw [div_one]; exact h.1 x f hx
  lg_zero := h.2.1
  lp_rn x f hx := by rw [div_one]; exact h1.1 x f hx

theorem logs2 {lg lp : Binary64 → Binary64} (h : _root_.Mathri.Log2.Log2Spec64CR lg)
    (h1 : _root_.Mathri.Log2p1.Log2p1Spec64CR lp) : LogsOK (Real.log 2) lg lp where
  lg_rn := h.1
  lg_zero := h.2.1
  lp_rn x f hx := by
    by_cases h0 : val x = 0
    · rw [h1.2.1 x f h0]
      exact ⟨f, by rw [h0, add_zero, Real.log_one, zero_div, F64.roundAt_of_onGrid F64.onGrid_zero]⟩
    · exact h1.1 x f hx h0

theorem logs10 {lg lp : Binary64 → Binary64} (h : _root_.Mathri.Log10.Log10Spec64CR lg)
    (h1 : _root_.Mathri.Log10p1.Log10p1Spec64CR lp) : LogsOK (Real.log 10) lg lp where
  lg_rn := h.1
  lg_zero := h.2.1
  lp_rn := h1.1

end Mathri.Complex.Log
