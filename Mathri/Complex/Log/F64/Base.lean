/-
The three bases of the binary64 complex logarithms: `L = 1`, `log 2` and `log 10`, with the words of
`RN(1/L)` and `RN(600 log 2/L)` (`scale64_1`, `scale64_2`, `scale64_10`).
-/
module

public import Mathri.Complex.Log.F64.Arg
public import Mathri.Complex.Log.F32.Base
import Mathri.Real.Exp2
import Mathri.Log10p1.Real

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats
open Mathri.F64 (val d64)

/-- `RN(600 log 2)`, `600` and `RN(600 log 2/log 10)`. -/
def wShift1 : ℕ := 0x4079fe3682cd3be4
def wShift2 : ℕ := 0x4082c00000000000
def wShift10 : ℕ := 0x406693c6a27ae2f7

/-- A rational `q` with `|q·L - c| ≤ r·c` is `c/L` to within `r` of itself. -/
private theorem near_div {w : ℕ} {q : ℚ} {L c r : ℝ} (hw : F64.decodes w q = true) (hL : 0 < L)
    (hc : 0 < c) (h : |(q : ℝ) * L - c| ≤ r * c) : Rel (d64 w) (c / L) r := by
  obtain ⟨f, v⟩ := F64.of_decodes hw
  refine ⟨f, ?_⟩
  have e : val (d64 w) - c / L = ((q : ℝ) * L - c) / L := by rw [v]; field_simp
  rw [e, abs_div, abs_of_pos hL, abs_of_pos (div_pos hc hL), mul_div_assoc']
  exact div_le_div_of_nonneg_right h hL.le

/-- `log 2` to `10^-30`. -/
private theorem log2_mem : 693147180559945309417232121458 / 10 ^ 30 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180559945309417232121459 / 10 ^ 30 := by
  obtain ⟨h1, h2⟩ := _root_.Mathri.Real.ln2_mem
  unfold _root_.Mathri.Real.ln2Lo at h1
  unfold _root_.Mathri.Real.ln2Hi at h2
  push_cast at h1 h2
  exact ⟨le_trans (by norm_num) h1, h2.trans (by norm_num)⟩

theorem scale64_1 : ScaleOK64 none wShift1 1 := by
  obtain ⟨h1, h2⟩ := log2_mem
  refine ⟨by norm_num, by norm_num, fun _ => rfl, (fun c h => by cases h), by decide +kernel,
    by decide +kernel, ?_⟩
  refine near_div (q := 1829096123485945 / 4398046511104) (by decide +kernel) one_pos
    (by linarith only [h1]) ?_
  push_cast
  rw [abs_le]; norm_num at h1 h2 ⊢
  constructor <;> linarith only [h1, h2]

theorem scale64_2 : ScaleOK64 (some wInvLn2) wShift2 (Real.log 2) := by
  obtain ⟨h1, h2⟩ := log2_mem
  have h0 : 0 < Real.log 2 := by linarith only [h1]
  refine ⟨by linarith only [h1], by linarith only [h2], (fun h => by cases h), ?_,
    by decide +kernel, by decide +kernel, ?_⟩
  · rintro c ⟨⟩
    refine near_div (q := 3248660424278399 / 2251799813685248) (by decide +kernel) h0 one_pos ?_
    push_cast
    rw [abs_le]; norm_num at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  · refine near_div (q := 600) (by decide +kernel) h0 (by linarith only [h0]) ?_
    push_cast
    rw [sub_self, abs_zero]; positivity

theorem scale64_10 : ScaleOK64 (some wInvLn10) wShift10 (Real.log 10) := by
  obtain ⟨h1, h2⟩ := _root_.Mathri.Log10p1.log10_mem
  obtain ⟨h3, h4⟩ := log2_mem
  have h0 : 0 < Real.log 10 := lt_of_lt_of_le (by norm_num) h1
  refine ⟨le_trans (by norm_num) h1, h2.trans (by norm_num), (fun h => by cases h), ?_,
    by decide +kernel, by decide +kernel, ?_⟩
  · rintro c ⟨⟩
    refine near_div (q := 3911776933737095 / 9007199254740992) (by decide +kernel) h0 one_pos ?_
    push_cast
    rw [abs_le]; norm_num at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  · refine near_div (q := 6354930826404599 / 35184372088832) (by decide +kernel) h0
      (by linarith only [h3]) ?_
    push_cast
    rw [abs_le]; norm_num at h1 h2 h3 h4 ⊢
    constructor <;> linarith only [h1, h2, h3, h4]

end Mathri.Complex.Log
