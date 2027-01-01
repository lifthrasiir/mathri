/-
`mathri_cos_cr`: the correctly rounded binary64 `cos` on every input, in two stages. For
`2^-27 ≤ |x| < 2^30`, a kernel with a plain binary64 tail and a rounding test that is not on the path of
the result; on every other input the same kernel after a Payne–Hanek reduction (`Mathri.Sin.farFn`), with a
rounding test too; where a test fails, the program with a double-double kernel and the accurate path
(`mathri_cos_cr_dd`). Axiom: `Mathri.TMD.cos_tmd`.
-/
module

public import Mathri.Cos.F64.CR.GenDd
public import Mathri.Cos.F64.CR.QuickFn
public import Mathri.Cos.F64.CR.Far
import Mathri.Sin.F64.CR.FastTable

@[expose] public section

namespace Mathri.Cos.F64.CR.Gen

open Mathri.Cos Mathri.Sin

set_option compiler.extract_closed false in
/-- The certified function. -/
def certified : CertifiedCos64CR where
  fn := qkFn "mathri_cos_cr" 0x3e40000000000000#64 64#32 Mathri.Sin.F64.TableData.T.ws "cos_cr_stage2" "cos_cr_far"
    GenDd.certified.fn
    (farFn Mathri.Sin.F64.TableData.T.ws true 0x3e40000000000000#64 "mathri_cos_cr_far" "cos_cr_stage2" GenDd.certified.fn)
  theorem_ := "Mathri.Cos.F64.CR.Gen.certified"
  sound := qkCos_spec _ _ _ GenDd.certified.sound
    (farCos_spec _ _ GenDd.certified.sound Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)
    Mathri.Sin.F64.TableData.T_ok d1TabCR_ok

end Mathri.Cos.F64.CR.Gen
