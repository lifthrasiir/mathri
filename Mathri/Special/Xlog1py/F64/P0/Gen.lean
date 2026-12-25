/-
`mathri_xlog1py_p0`: the binary64 `xlog1py` within one ulp, with no axiom
(`Mathri.F64.XLog.xl1_spec`): `x·log(1 + y)` rounded
once, the logarithm a double-double. No FMA is used, so both builds run it.
-/
module

public import Mathri.Special.Xlog1py.Spec
public import Mathri.Special.F64.XLogDdFn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Xlog1py.F64.P0.Gen

open Mathri.Special.Xlog1py Mathri.F64 Mathri.F64.XLog

/-- With and without FMA. -/
def certified : CertifiedXlog1py where
  fn := krFn "xlog1py" "_dd" 0xbff0000000000000 0 (xl1KerIR "xlog1py_dd") "mathri_xlog1py_p0"
  p := 0
  theorem_ := "Mathri.Special.Xlog1py.F64.P0.Gen.certified"
  sound := krFn_spec _ _
    (by
      exact_mod_cast of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel))
    (by
      exact_mod_cast of_decodes (w := 0) (q := 0) (by decide +kernel))
    (by norm_num) (fun x y => xl1KerIR_eval _ x y) (fun fx hx fy hy => xl1_spec fx hx fy hy) _

end Mathri.Special.Xlog1py.F64.P0.Gen
