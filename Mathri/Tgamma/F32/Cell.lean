/-
A binary64 and a real strictly inside one cell of the 25-bit grid, of one sign (`CellOK`): the data
that both the rounding (`isRound_of_cellOK`, by `Mathri.F32.isRound_of_cell_signed`) and the
interval ends (`Mathri.Tgamma.F32.IN.Tail`) of `tgammaf` need. The paths of the binary32 `tgamma`
prove their cell once (`pow2_cell`, `negTiny_cell`, `Mathri.Tgamma.tgCR_ker_cell`).
-/
module

public import Mathri.F32.Directed
public import Mathri.F32.Cell
public import Mathri.F64.Ops
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F32.CellNeg

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The binary64 `a`, at most the largest binary32 in magnitude, and the real `v` have one sign
and magnitudes strictly inside the cell `n` of the 25-bit grid. -/
structure CellOK (n : ℕ) (a : Binary64) (v : ℝ) : Prop where
  fin : Fin64 a
  ne : val a ≠ 0
  sgn : val a < 0 ↔ v < 0
  max : |val a| ≤ F32.maxR
  a1 : F32.g25 n < |val a|
  a2 : |val a| < F32.g25 (n + 1)
  v1 : F32.g25 n < |v|
  v2 : |v| < F32.g25 (n + 1)

/-- **A cell**: `rnd` of `a` is the rounding of `v` in every mode. -/
theorem isRound_of_cellOK (m : Mode) {n : ℕ} {a : Binary64} {v : ℝ} (h : CellOK n a v) :
    F32.IsRound m v (rndM m a) :=
  F32.isRound_of_cell_signed m n h.fin h.ne h.sgn h.max h.a1 h.a2 h.v1 h.v2

end Mathri.Tgamma
