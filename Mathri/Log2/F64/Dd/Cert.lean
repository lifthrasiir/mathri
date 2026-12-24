/-
The kernel checks of the data of the binary64 double-double mid path (`Mathri.Log2.F64.Dd.Fn`,
`Mathri.Exp2.DdExp`): the coefficient words (`ddQ_ok`), and `log2`'s fast-path tables a second
time, to `2^-96` (`ddTab_ok`, the words measured within `2^-97.0`).
-/
module

public import Mathri.Log2.F64.Dd.Data
public import Mathri.Log2.F64.Data
public import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Log2

open Mathri.F64



set_option maxRecDepth 100000 in
theorem ddQ_ok : ddQOK Mathri.Log2.F64.Dd.Data.Q = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem ddTab_ok : l2TabOKG 42 (1 / 2 ^ 43) (1 / 2 ^ 96) 60 Mathri.Log2.F64.Data.W.R
    Mathri.Log2.F64.Data.W.Lh Mathri.Log2.F64.Data.W.Ll = true := by decide +kernel

end Mathri.Log2
