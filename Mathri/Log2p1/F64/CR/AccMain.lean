/-
**The main accurate path of the binary64 `log2p1_cr` rounds right** (`lpAccM_spec`, axiom
`Mathri.TMD.log2p1_tmd`), for finite `x ≥ -1 + 2^-53` with `|x| ≥ 2^-8`, from its error
(`lpAccM_err`, in `Mathri.Log2p1.F64.CR.AccErr`).

With `X + T = 1 + x` (`Mathri.Log1p.log1pT_spec`), log2's reduction of `X = 2^k·z` and the table's
`R`, `log2(1 + x) = k + λ + log2(1 + w)`, `w = (z + T/2^k)·R - 1`. The program's
`P·2^32 ± Tq - 2^128` is `w·2^128` up to the truncation of `Tq` (`lpTq_spec`): below one unit.
The table keeps `|z·R - 1| ≤ 2^-8 - 2^-16` (`lpTabOK`), so `|w| ≤ 2^-8` with room for `T`.
log2's polynomial (`Mathri.Log2.l64M_spec`) and `Λ` then put `S1 - S2` within `0.6·2^-119·|y|·2^256`
of `y·2^256`, `y = log2(1 + x)`, `|y| ≥ 2^-7.5`; log2's output (`Mathri.Log2.l64OutT_spec`) on the
exact `±|S1 - S2|/2^256` rounds a value within `2^-118·|y|` of `y`.
-/
module

public import Mathri.Log2p1.F64.CR.AccErr
public import Mathri.Log2p1.F64.CR.TMD
public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Log1p.F64.P0.Fn
import Mathri.Log1p.F64.P0.Red
import Mathri.Log2p1.F64.Consts
import Mathri.Log2p1.Real
import Mathri.Log2.Red
import Mathri.Log2.Table
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem l64Out_exact (S1 S2 : ℕ) :
    (if decide (S1 < S2) then -1 else 1) * ((if S1 < S2 then S2 - S1 else S1 - S2 : ℕ) : ℝ) =
      (S1 : ℝ) - S2 := by
  by_cases h : S1 < S2
  · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring

/-- **The main accurate path rounds right** (axiom `Mathri.TMD.log2p1_tmd`): on its words, with
`|S1 - S2|` within `0.6·2^-119` of `|y|·2^256`, `l64Out` gives `RN(y)`. -/
theorem lpAccM_out {D : L64AccData} {wX wT : ℕ} {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (h : LpMOK D wX wT (log2p1R (val x))) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpAccM D wX wT) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpAccM D wX wT) : Binary64) =
        Model.roundAt fmt (log2p1R (val x)) := by
  obtain ⟨-, -, -, hS, hy8, hyB⟩ := h
  set y := log2p1R (val x)
  set S := lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)
  set Y : ℝ := ((S.1 : ℝ) - S.2) / 2 ^ 256 with hYd
  have hy0 := abs_nonneg y
  have hYy : |Y - y| ≤ 6 / 10 * (|y| / 2 ^ 119) := by
    have e : Y - y = ((S.1 : ℝ) - S.2 - y * 2 ^ 256) / 2 ^ 256 := by rw [hYd]; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    have e2 : 6 / 10 * (|y| / 2 ^ 119) * 2 ^ 256 = 6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) := by ring
    rw [e2]; exact hS
  have hYa := abs_sub_abs_le_abs_sub Y y
  have hYa' := abs_sub_abs_le_abs_sub y Y
  rw [abs_sub_comm] at hYa'
  have hYlo : 1 / 2 ^ 55 ≤ |Y| := by linarith only [hYa', hYy, hy8]
  have hYhi : |Y| ≤ 1076 + 1 := by linarith only [hYa, hYy, hyB]
  have hYhi' : |Y| ≤ 2 * |y| := by linarith only [hYa, hYy, hy0]
  have hD : |(if decide (S.1 < S.2) then -1 else 1) *
      ((if S.1 < S.2 then S.2 - S.1 else S.1 - S.2 : ℕ) : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [l64Out_exact, hYd, div_mul_cancel₀ _ (by positivity), sub_self, abs_zero]; positivity
  obtain ⟨hf, v, hv, he⟩ := l64OutT_spec (by linarith only [hYhi]) (Or.inr hYlo) hD
  refine ⟨hf, he.trans ?_⟩
  refine round_eq_of_tmd64 (by unfold Mathri.TMD.log2p1B; positivity)
    (Mathri.TMD.log2p1_tmd x hx h1) ?_
  unfold Mathri.TMD.log2p1B
  have t := abs_sub_le v Y y
  have t2 : |Y| / 2 ^ 119 ≤ 2 * |y| / 2 ^ 119 := by gcongr
  rw [show (|y| : ℝ) / 2 ^ 118 = 2 * |y| / 2 ^ 119 by ring]
  -- `|v - y| ≤ |Y|/2^119 + 0.6|y|/2^119`, `|Y| ≤ (1 + 0.6/2^119)|y|`
  have t3 : |Y| / 2 ^ 119 ≤ (|y| + 6 / 10 * (|y| / 2 ^ 119)) / 2 ^ 119 := by
    gcongr; linarith only [hYa, hYy]
  have t4 : (|y| + 6 / 10 * (|y| / 2 ^ 119)) / 2 ^ 119 + 6 / 10 * (|y| / 2 ^ 119) ≤
      2 * |y| / 2 ^ 119 := by
    have : 6 / 10 * (|y| / 2 ^ 119) ≤ |y| / 10 := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ^ 119 ≤ 1 / 6 by norm_num) hy0
      linarith only [this]
    have e : (|y| + 6 / 10 * (|y| / 2 ^ 119)) / 2 ^ 119 + 6 / 10 * (|y| / 2 ^ 119) =
        (|y| + 6 / 10 * (|y| / 2 ^ 119) + 6 / 10 * |y|) / 2 ^ 119 := by ring
    rw [e]; gcongr; linarith only [this, hy0]
  linarith only [t, hv, hYy, t3, t4]

/-- **The main accurate path is `RN(log2(1 + x))`** (axiom `Mathri.TMD.log2p1_tmd`), for finite
`x ≥ -1 + 2^-53` with `|x| ≥ 2^-8`, on the words of `log1pT x`. -/
theorem lpAccM_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hTab : lpTabOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|) :
    Fin64 (ExecFloat.Binary.ofNatBits (lpAccM D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
        (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lpAccM D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
        (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2)) : Binary64) =
        Model.roundAt fmt (log2p1R (val x)) :=
  lpAccM_out hx (by linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity])
    (lpAccM_err hI hD hTab hx h1 h8 (word_normal (le_trans (by norm_num) h8)))

/-- `S1` and `S2` of the main accurate path are at least `2^194` apart. -/
theorem lpMOK_gap {D : L64AccData} {wX wT : ℕ} {y : ℝ} (h : LpMOK D wX wT y) :
    2 ^ 194 + (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 ≤
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 ∨
      2 ^ 194 + (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 ≤
        (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 := by
  obtain ⟨-, -, -, hS, hy8, -⟩ := h
  generalize (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).1 = S1 at hS ⊢
  generalize (lpS D (l64AccRed wX).1 (l64AccRed wX).2.1 (lpAW D wX wT)).2 = S2 at hS ⊢
  have hy0 := abs_nonneg y
  have t1 := abs_sub_abs_le_abs_sub (y * 2 ^ 256) ((S1 : ℝ) - S2)
  have t0 : |y * 2 ^ 256 - ((S1 : ℝ) - S2)| = |(S1 : ℝ) - S2 - y * 2 ^ 256| := abs_sub_comm _ _
  rw [t0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at t1
  have t2 : 6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) ≤ |y| * 2 ^ 256 / 2 := by
    have := mul_nonneg hy0 (by positivity : (0 : ℝ) ≤ 2 ^ 256)
    have e : 6 / 10 * (|y| * 2 ^ 256 / 2 ^ 119) = (|y| * 2 ^ 256) * (6 / 10 / 2 ^ 119) := by ring
    rw [e]; nlinarith only [this]
  have t3 : (2 : ℝ) ^ 194 ≤ |y| * 2 ^ 256 / 2 := by
    have := mul_le_mul_of_nonneg_right hy8 (by positivity : (0 : ℝ) ≤ 2 ^ 256 / 2)
    have e : (1 : ℝ) / 2 ^ 8 * (2 ^ 256 / 2) = 2 ^ 247 := by norm_num
    have e2 : |y| * (2 ^ 256 / 2) = |y| * 2 ^ 256 / 2 := by ring
    linarith only [this, e, e2, show (2 : ℝ) ^ 194 ≤ 2 ^ 247 by norm_num]
  have t4 : |y| * 2 ^ 256 - |y| * 2 ^ 256 / 2 = |y| * 2 ^ 256 / 2 := by ring
  have t5 : |y| * 2 ^ 256 / 2 ≤ |(S1 : ℝ) - S2| := by
    have t6 := t1.trans (hS.trans t2)
    generalize |y| * 2 ^ 256 = Y at t6 ⊢
    linarith only [t6]
  have hd : (2 : ℝ) ^ 194 ≤ |(S1 : ℝ) - S2| := t3.trans t5
  rcases le_or_gt S2 S1 with h | h
  · left
    have h' : (S2 : ℝ) ≤ S1 := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith only [h'])] at hd
    have : ((2 ^ 194 + S2 : ℕ) : ℝ) ≤ S1 := by push_cast; linarith only [hd]
    exact_mod_cast this
  · right
    have h' : (S1 : ℝ) < S2 := by exact_mod_cast h
    rw [abs_of_neg (by linarith only [h'])] at hd
    have : ((2 ^ 194 + S1 : ℕ) : ℝ) ≤ S2 := by push_cast; linarith only [hd]
    exact_mod_cast this

end Mathri.Log2p1
