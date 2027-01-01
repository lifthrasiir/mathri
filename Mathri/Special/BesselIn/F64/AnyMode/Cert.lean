/-
The rounding errors of the rows of `i0`, `i1`, `i2`, `i0e` and `i1e` in any rounding mode, checked by the kernel, a dozen rows at a time.
-/
module

public import Mathri.Special.BesselI.F64.FarM
public import Mathri.Special.BesselIn.F64.Data

@[expose] public section

namespace Mathri.Special.BesselIn.F64.AnyMode.Cert

open Mathri.Special.BesselI.F64 Mathri.Special.BesselIn.F64

set_option maxRecDepth 100000

/-! ## `Data.T0` -/

private theorem rows0_0 : rowsMOK Data.T0 32784 47 3 12 = true := by decide +kernel
private theorem rows0_1 : rowsMOKc Data.T0 32784 47 3 12 12 = true := by decide +kernel
private theorem rows0_2 : rowsMOKc Data.T0 32784 47 3 24 12 = true := by decide +kernel
private theorem rows0_3 : rowsMOKc Data.T0 32784 47 3 36 12 = true := by decide +kernel
private theorem rows0_4 : rowsMOKc Data.T0 32784 47 3 48 12 = true := by decide +kernel
private theorem rows0_5 : rowsMOKc Data.T0 32784 47 3 60 12 = true := by decide +kernel
private theorem rows0_6 : rowsMOKc Data.T0 32784 47 3 72 12 = true := by decide +kernel
private theorem rows0_7 : rowsMOKc Data.T0 32784 47 3 84 12 = true := by decide +kernel
private theorem rows0_8 : rowsMOKc Data.T0 32784 47 3 96 12 = true := by decide +kernel
private theorem rows0_9 : rowsMOKc Data.T0 32784 47 3 108 7 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows0 : rowsMOK Data.T0 32784 47 3 115 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows0_0 rows0_1) rows0_2) rows0_3) rows0_4) rows0_5) rows0_6) rows0_7) rows0_8) rows0_9

theorem rows0Far : farMOK Data.T0 115 = true := by decide +kernel

/-! ## `Data.T1` -/

private theorem rows1_0 : rowsMOK Data.T1 32784 47 3 12 = true := by decide +kernel
private theorem rows1_1 : rowsMOKc Data.T1 32784 47 3 12 12 = true := by decide +kernel
private theorem rows1_2 : rowsMOKc Data.T1 32784 47 3 24 12 = true := by decide +kernel
private theorem rows1_3 : rowsMOKc Data.T1 32784 47 3 36 12 = true := by decide +kernel
private theorem rows1_4 : rowsMOKc Data.T1 32784 47 3 48 12 = true := by decide +kernel
private theorem rows1_5 : rowsMOKc Data.T1 32784 47 3 60 12 = true := by decide +kernel
private theorem rows1_6 : rowsMOKc Data.T1 32784 47 3 72 12 = true := by decide +kernel
private theorem rows1_7 : rowsMOKc Data.T1 32784 47 3 84 12 = true := by decide +kernel
private theorem rows1_8 : rowsMOKc Data.T1 32784 47 3 96 12 = true := by decide +kernel
private theorem rows1_9 : rowsMOKc Data.T1 32784 47 3 108 7 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows1 : rowsMOK Data.T1 32784 47 3 115 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows1_0 rows1_1) rows1_2) rows1_3) rows1_4) rows1_5) rows1_6) rows1_7) rows1_8) rows1_9

theorem rows1Far : farMOK Data.T1 115 = true := by decide +kernel

/-! ## `Data.T2` -/

private theorem rows2_0 : rowsMOK Data.T2 32784 47 3 12 = true := by decide +kernel
private theorem rows2_1 : rowsMOKc Data.T2 32784 47 3 12 12 = true := by decide +kernel
private theorem rows2_2 : rowsMOKc Data.T2 32784 47 3 24 12 = true := by decide +kernel
private theorem rows2_3 : rowsMOKc Data.T2 32784 47 3 36 12 = true := by decide +kernel
private theorem rows2_4 : rowsMOKc Data.T2 32784 47 3 48 12 = true := by decide +kernel
private theorem rows2_5 : rowsMOKc Data.T2 32784 47 3 60 12 = true := by decide +kernel
private theorem rows2_6 : rowsMOKc Data.T2 32784 47 3 72 12 = true := by decide +kernel
private theorem rows2_7 : rowsMOKc Data.T2 32784 47 3 84 12 = true := by decide +kernel
private theorem rows2_8 : rowsMOKc Data.T2 32784 47 3 96 12 = true := by decide +kernel
private theorem rows2_9 : rowsMOKc Data.T2 32784 47 3 108 7 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows2 : rowsMOK Data.T2 32784 47 3 115 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows2_0 rows2_1) rows2_2) rows2_3) rows2_4) rows2_5) rows2_6) rows2_7) rows2_8) rows2_9

theorem rows2Far : farMOK Data.T2 115 = true := by decide +kernel

end Mathri.Special.BesselIn.F64.AnyMode.Cert
