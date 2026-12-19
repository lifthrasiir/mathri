/-
The order of the table of `log2_cr` (`Mathri.Log2.F64.Data.W`) that the body of `pow_p0`'s fast path
(`Mathri.Pow.F64.Ln.pfBody`) needs: every entry but the one around `1` has `2·|z·R - 1| + 2^-40 ≤ |Lh|`.
-/
module

public import Mathri.Log2.F64.Spec
public import Mathri.Log2.F64.Data

@[expose] public section

namespace Mathri.Pow.F64.Ln

theorem pfOrdOK :
    Log2.l64OrdOK Log2.F64.Data.W.R Log2.F64.Data.W.Lh Log2.F64.Data.W.Ll = true := by
  decide +kernel

end Mathri.Pow.F64.Ln
