/-
`mathri_xlogy_p0`: the binary64 `xlogy` within one ulp, with no axiom (`Mathri.F64.XLog.xl_spec`):
`x·log(y)` rounded
once, the logarithm a double-double. No FMA is used, so both builds run it.
-/
module

public import Mathri.Special.Xlogy.Spec
public import Mathri.Special.F64.XLogDdFn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Xlogy.F64.P0.Gen

open Mathri.Special.Xlogy Mathri.F64 Mathri.F64.XLog

/-- With and without FMA. -/
def certified : CertifiedXlogy where
  fn := krFn "xlogy" "_dd" 0 0x3ff0000000000000 (xlKerIR "xlogy_dd") "mathri_xlogy_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlogy.F64.P0.Gen.certified"
  sound := krFn_spec _ _
    (by
      exact_mod_cast of_decodes (w := 0) (q := 0) (by decide +kernel))
    (by
      exact_mod_cast of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel))
    (by norm_num) (fun x y => xlKerIR_eval _ x y) (fun fx hx fy hy => xl_spec fx hx fy hy) _

end Mathri.Special.Xlogy.F64.P0.Gen
