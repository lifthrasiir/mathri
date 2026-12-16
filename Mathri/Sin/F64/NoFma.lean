/-
The binary64 `sin` for targets without FMA.

* `mathri_sin_p0`, `p2`, `p9` and `p26` have their own programs (`Mathri.Sin.F64.P0.NoFma` and so
  on): Cody–Waite below 64, Payne–Hanek above (`Mathri.Sin.F64.NoFma.FnCW`).
* `mathri_sin_cr` runs `nfCRFn` (`Mathri.Sin.F64.CR.NoFma.Fn`): the same reductions and the kernel
  with split products, Ziv's test, and the integer accurate path of `mathri_sin_cr_acc` when the
  test fails. Correctly rounded under the axiom `Mathri.TMD.sin_tmd` (`nfCRFn_spec`), which only
  the accurate path uses.
-/
module

public import Mathri.Sin.F64.CR.NoFma.Fn
public import Mathri.Sin.F64.NoFma.FnIR

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin

/-- The variant of a correctly rounded binary64 function. -/
def sinCROf (c : CertifiedSin64CR) : CertifiedSin64CR :=
  ⟨nfCRFn c.fn.name, "Mathri.NoFma.nfCRFn_spec", nfCRFn_spec c.fn.name⟩

end Mathri.NoFma
