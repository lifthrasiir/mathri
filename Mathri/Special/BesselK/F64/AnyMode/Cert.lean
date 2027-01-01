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

private theorem rows0_0 : rowsMOK Data.T0 16336 48 0 12 = true := by decide +kernel
private theorem rows0_1 : rowsMOKc Data.T0 16336 48 0 12 12 = true := by decide +kernel
private theorem rows0_2 : rowsMOKc Data.T0 16336 48 0 24 12 = true := by decide +kernel
private theorem rows0_3 : rowsMOKc Data.T0 16336 48 0 36 12 = true := by decide +kernel
private theorem rows0_4 : rowsMOKc Data.T0 16336 48 0 48 12 = true := by decide +kernel
private theorem rows0_5 : rowsMOKc Data.T0 16336 48 0 60 12 = true := by decide +kernel
private theorem rows0_6 : rowsMOKc Data.T0 16336 48 0 72 12 = true := by decide +kernel
private theorem rows0_7 : rowsMOKc Data.T0 16336 48 0 84 12 = true := by decide +kernel
private theorem rows0_8 : rowsMOKc Data.T0 16336 48 0 96 12 = true := by decide +kernel
private theorem rows0_9 : rowsMOKc Data.T0 16336 48 0 108 4 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows0 : rowsMOK Data.T0 16336 48 0 112 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows0_0 rows0_1) rows0_2) rows0_3) rows0_4) rows0_5) rows0_6) rows0_7) rows0_8) rows0_9

theorem rows0Far : farMOK Data.T0 112 = true := by decide +kernel

/-! ## `Data.T1` -/

private theorem rows1_0 : rowsMOK Data.T1 16336 48 0 12 = true := by decide +kernel
private theorem rows1_1 : rowsMOKc Data.T1 16336 48 0 12 12 = true := by decide +kernel
private theorem rows1_2 : rowsMOKc Data.T1 16336 48 0 24 12 = true := by decide +kernel
private theorem rows1_3 : rowsMOKc Data.T1 16336 48 0 36 12 = true := by decide +kernel
private theorem rows1_4 : rowsMOKc Data.T1 16336 48 0 48 12 = true := by decide +kernel
private theorem rows1_5 : rowsMOKc Data.T1 16336 48 0 60 12 = true := by decide +kernel
private theorem rows1_6 : rowsMOKc Data.T1 16336 48 0 72 12 = true := by decide +kernel
private theorem rows1_7 : rowsMOKc Data.T1 16336 48 0 84 12 = true := by decide +kernel
private theorem rows1_8 : rowsMOKc Data.T1 16336 48 0 96 12 = true := by decide +kernel
private theorem rows1_9 : rowsMOKc Data.T1 16336 48 0 108 4 = true := by decide +kernel

/-- The rounding errors of the rows in any mode. -/
theorem rows1 : rowsMOK Data.T1 16336 48 0 112 = true :=
  rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add (rowsMOKc_add rows1_0 rows1_1) rows1_2) rows1_3) rows1_4) rows1_5) rows1_6) rows1_7) rows1_8) rows1_9

theorem rows1Far : farMOK Data.T1 112 = true := by decide +kernel

end Mathri.Special.BesselK.F64.AnyMode.Cert
