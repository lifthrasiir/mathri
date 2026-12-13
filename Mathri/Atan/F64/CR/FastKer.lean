/-
The core of the binary64 `atan`/`asin`/`acos` fast path: `K2(qh, ql) = (H, L)` within
`2^-68·arctan q` of `arctan q`, `q = qh + ql`: the Taylor branch below `2^-8·(1 + 2^-7)`
(`Mathri.Atan.a64K2T_spec`, in `FastKerTF`), the table branch above (`Mathri.Atan.a64K2B_spec`,
in `FastKerB`).
-/
module

import Mathri.Atan.F64.CR.FastKerB
public import Mathri.Atan.F64.CR.FastKerTF
import Mathri.Atan.F64.CR.FastKerW

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats

theorem a64K2_spec {W : A64CRWords} (hI : A64CRInst W) {qh ql : Binary64} (fqh : Fin64 qh)
    (fql : Fin64 ql) (h0 : 1 / 2 ^ 56 ≤ val qh) (h1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50) :
    Fin64 (a64K2 W qh ql).1 ∧ Fin64 (a64K2 W qh ql).2 ∧
      0 ≤ val (a64K2 W qh ql).1 ∧ val (a64K2 W qh ql).1 ≤ 4 / 5 ∧
      |val (a64K2 W qh ql).2| ≤ Real.arctan (val qh + val ql) / 2 ^ 14 ∧
      |val (a64K2 W qh ql).1 + val (a64K2 W qh ql).2 - Real.arctan (val qh + val ql)| ≤
        Real.arctan (val qh + val ql) / 2 ^ 68 := by
  unfold a64K2
  split_ifs with hb
  · exact a64K2T_spec hI fqh fql h0 (a64_tay2_lt fqh h0 hb).le hl
  · exact a64K2B_spec hI fqh fql h0 h1 hl hb

end Mathri.Atan
