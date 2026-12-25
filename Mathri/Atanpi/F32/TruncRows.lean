/-
The checks of `Mathri.Atanpi.Trunc.trOK` on the rows of `mathri_atanpif_cr`: the polynomials of degree 4, 3
and 1 are within `2^-28`, `9/2^26` and `3/2^13` of the whole ones.
-/
module

public import Mathri.Atanpi.F32.Trunc
public import Mathri.Atanpi.F32.CR.Row.Data

@[expose] public section

namespace Mathri.Atanpi.F32.TruncRows

open Mathri.Atanpi.Trunc

theorem lenT : CR.Row.Data.T.length = 1024 := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows4 : ∀ i < 112, trOK ops4 4 1 28 CR.Row.Data.T i = true :=
  trAll_ok (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rows3 : ∀ i < 112, trOK ops3 3 9 26 CR.Row.Data.T i = true :=
  trAll_ok (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rows1 : ∀ i < 112, trOK ops1 1 3 13 CR.Row.Data.T i = true :=
  trAll_ok (by decide +kernel)

end Mathri.Atanpi.F32.TruncRows
