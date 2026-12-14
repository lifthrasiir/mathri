/-
The FMA-free variant of the correctly rounded binary64 `log2` (`l64nCRFn`): `cr`'s program around
log2's kernel without FMA (`Mathri.Log2.l64dKer`, Dekker's products in place of the three FMAs),
which keeps the kernel's bound, `37·2^-69` (`l64dMain_ok`), so Ziv's test and the accurate path are
`cr`'s. Correctly rounded under the axiom `Mathri.TMD.log2_tmd` (`l64nCRFn_spec`).
-/
module

public import Mathri.Log2.F64.CR.Spec
public import Mathri.Log2.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `cr` without FMA: its program around the kernel without FMA. -/
def l64nCRFn (W : L64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  l64CRFnK (l64dKerIR W) acc name

/-- **`cr` without FMA is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem l64nCRFn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : L64AccSpec accF) (name : String) :
    Log2Spec64CR (l64nCRFn W acc name).run :=
  l64CRFnK_spec (fun x a ρ => l64dKerIR_eval W _ x a ρ) (l64dMain_ok hI) hacc hA name

end Mathri.Log2
