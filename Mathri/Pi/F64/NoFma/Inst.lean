/-
The binary64 `cospi` within `2^26` and `2^9` ulps without FMA, on the table of the binary64 `sin`
(`Mathri.Sin.F64.TableData`), with no axiom: the short reduction (`rh = t·P1`, `Mathri.Pi.ppn1FnK`) on the
kernels `d5nKer` and `d3nKer`, which accept `2^-52` relative. x86 without FMA runs them in scalar code,
beside the table-free programs (`Mathri.Pi.F64.P26.Inst`, `P3.Inst`).
-/
module

public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.NoFma.Short
public import Mathri.Pi.F64.Fast
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.NoFma.Fn
public import Mathri.Sin.F64.NoFma.FnIR
import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Pi.F64.NoFma.Inst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Cos Mathri.Tan Mathri.IR Mathri.F64 FloatLib.Floats

def cospi_p26 : CertifiedPi64 where
  which := .cos
  fn := fastPiShortFn true (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32)
    (ppn1FnK (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32) .cos "mathri_cospi_p26") "mathri_cospi_p26"
  p := some 26
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.cospi_p26"
  sound := fastPiShortFn_spec true (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)) (d5nKer_ok T_ok) _
    (ppn1FnK_spec .cos (kerCallAt_eval _ _ (d5nKerIR_eval T.ws))
      (ppKerOKe_cos (d5nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

def cospi_p9 : CertifiedPi64 where
  which := .cos
  fn := fastPiShortFn true (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32)
    (ppn1FnK (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32) .cos "mathri_cospi_p9") "mathri_cospi_p9"
  p := some 9
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.cospi_p9"
  sound := fastPiShortFn_spec true (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)) (d3nKer_ok T_ok) _
    (ppn1FnK_spec .cos (kerCallAt_eval _ _ (d3nKerIR_eval T.ws))
      (ppKerOKe_cos (d3nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

end Mathri.Pi.F64.NoFma.Inst
