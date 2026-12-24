/-
The checks of the rows of `arctan` (`Mathri.Atan.F32.CR.Row.Data`) by the kernel: every row is within
`2^-50` relatively (`rows`), and at the axiom's listed inputs the kernel's value lies in the listed
cell (`near`).
-/
module

public import Mathri.Atan.F32.CR.Row.Data
public import Mathri.Atan.F32.CR.Row.Spec
public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.Atan.F32.CR.Row.Rows0
import Mathri.Atan.F32.CR.Row.Rows1
import Mathri.Atan.F32.CR.Row.Rows2
import Mathri.Atan.F32.CR.Row.Rows3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Atan.F32.CR.Row

open Mathri.Atan.Row Data

/-- Every row passes. -/
theorem rows : ∀ i < 112, rowOK 50 (2 ^ 256) 0 T i = true := by
  intro i hi
  have e : i = 14 * (i / 14) + i % 14 := by omega
  have h : i / 14 < 8 := by omega
  have h' : i % 14 < 14 := Nat.mod_lt _ (by norm_num)
  generalize i / 14 = a at e h
  generalize i % 14 = b at e h'
  subst e
  interval_cases a
  · exact rows0a b h'
  · exact rows0b b h'
  · exact rows1a b h'
  · exact rows1b b h'
  · exact rows2a b h'
  · exact rows2b b h'
  · exact rows3a b h'
  · exact rows3b b h'

set_option maxRecDepth 100000 in
theorem near : nearOK T Mathri.TMD.atanfCellNear = true := by decide +kernel

end Mathri.Atan.F32.CR.Row
