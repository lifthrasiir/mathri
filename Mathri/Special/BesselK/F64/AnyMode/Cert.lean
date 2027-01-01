/-
The rounding errors of the rows of `k0`, `k1`, `k0e` and `k1e` in any rounding mode, checked by the kernel, a dozen rows at a time.
-/
module

public import Mathri.Special.BesselI.F64.FarM
public import Mathri.Special.BesselK.F64.Data

@[expose] public section

namespace Mathri.Special.BesselK.F64.AnyMode.Cert

open Mathri.Special.BesselI.F64 Mathri.Special.BesselK.F64

set_option maxRecDepth 100000

/-! ## `Data.T0` -/

private theorem rows0_0 : rowsMOK Data.T0 16272 48 0 12 = true := by decide +kernel
private theorem rows0_1 : rowsMOKc Data.T0 16272 48 0 12 12 = true := by decide +kernel
private theorem rows0_2 : rowsMOKc Data.T0 16272 48 0 24 12 = true := by decide +kernel
private theorem rows0_3 : rowsMOKc Data.T0 16272 48 0 36 12 = true := by decide +kernel
private theorem rows0_4 : rowsMOKc Data.T0 16272 48 0 48 12 = true := by decide +kernel
private theorem rows0_5 : rowsMOKc Data.T0 16272 48 0 60 12 = true := by decide +kernel
private theorem rows0_6 : rowsMOKc Data.T0 16272 48 0 72 12 = true := by decide +kernel
private theorem rows0_7 : rowsMOKc Data.T0 16272 48 0 84 12 = true := by decide +kernel
private theorem rows0_8 : rowsMOKc Data.T0 16272 48 0 96 12 = true := by decide +kernel
private theorem rows0_9 : rowsMOKc Data.T0 16272 48 0 108 12 = true := by decide +kernel
private theorem rows0_10 : rowsMOKc Data.T0 16272 48 0 120 12 = true := by decide +kernel
private theorem rows0_11 : rowsMOKc Data.T0 16272 48 0 132 12 = true := by decide +kernel
private theorem rows0_12 : rowsMOKc Data.T0 16272 48 0 144 12 = true := by decide +kernel
private theorem rows0_13 : rowsMOKc Data.T0 16272 48 0 156 12 = true := by decide +kernel
private theorem rows0_14 : rowsMOKc Data.T0 16272 48 0 168 8 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows0 : rowsMOK Data.T0 16272 48 0 176 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows0_0 rows0_1) rows0_2) rows0_3) rows0_4) rows0_5) rows0_6) rows0_7) rows0_8) rows0_9) rows0_10) rows0_11) rows0_12) rows0_13) rows0_14

theorem rows0Far : farMOK Data.T0 176 = true := by decide +kernel

/-! ## `Data.T1` -/

private theorem rows1_0 : rowsMOK Data.T1 16272 48 0 12 = true := by decide +kernel
private theorem rows1_1 : rowsMOKc Data.T1 16272 48 0 12 12 = true := by decide +kernel
private theorem rows1_2 : rowsMOKc Data.T1 16272 48 0 24 12 = true := by decide +kernel
private theorem rows1_3 : rowsMOKc Data.T1 16272 48 0 36 12 = true := by decide +kernel
private theorem rows1_4 : rowsMOKc Data.T1 16272 48 0 48 12 = true := by decide +kernel
private theorem rows1_5 : rowsMOKc Data.T1 16272 48 0 60 12 = true := by decide +kernel
private theorem rows1_6 : rowsMOKc Data.T1 16272 48 0 72 12 = true := by decide +kernel
private theorem rows1_7 : rowsMOKc Data.T1 16272 48 0 84 12 = true := by decide +kernel
private theorem rows1_8 : rowsMOKc Data.T1 16272 48 0 96 12 = true := by decide +kernel
private theorem rows1_9 : rowsMOKc Data.T1 16272 48 0 108 12 = true := by decide +kernel
private theorem rows1_10 : rowsMOKc Data.T1 16272 48 0 120 12 = true := by decide +kernel
private theorem rows1_11 : rowsMOKc Data.T1 16272 48 0 132 12 = true := by decide +kernel
private theorem rows1_12 : rowsMOKc Data.T1 16272 48 0 144 12 = true := by decide +kernel
private theorem rows1_13 : rowsMOKc Data.T1 16272 48 0 156 12 = true := by decide +kernel
private theorem rows1_14 : rowsMOKc Data.T1 16272 48 0 168 8 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows1 : rowsMOK Data.T1 16272 48 0 176 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows1_0 rows1_1) rows1_2) rows1_3) rows1_4) rows1_5) rows1_6) rows1_7) rows1_8) rows1_9) rows1_10) rows1_11) rows1_12) rows1_13) rows1_14

theorem rows1Far : farMOK Data.T1 176 = true := by decide +kernel

end Mathri.Special.BesselK.F64.AnyMode.Cert
