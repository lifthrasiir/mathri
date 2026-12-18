/-
The binary64 `sinpi`, `cospi` and `tanpi` within `2^p` ulps without FMA, on the table of the
binary64 `sin` (`Mathri.Sin.F64.TableData`), with no axiom:

- `p = 26, 9` for `sinpi` and `cospi`, `p = 27, 10` for `tanpi`: the short reduction (`rh = t·P1`,
  `Mathri.Pi.ppn1FnK`) on the kernels `d5nKer` and `d3nKer`, which accept `2^-52` relative;
- `p = 2`: the double-double `t·π/128` without FMA (`Mathri.Pi.ppnFnK`) on `d2nKer` for `sinpi` and
  `cospi`, and on the quotient of two faithful kernels without FMA (`Mathri.NoFma.nfKer`) for
  `tanpi`.
-/
module

public import Mathri.Pi.F64.NoFma
public import Mathri.Pi.F64.NoFma.Short
public import Mathri.Pi.F64.Fast
public import Mathri.Sin.F64.P26.NoFma.Kernel
public import Mathri.Sin.F64.P9.NoFma.Kernel
public import Mathri.Sin.F64.P2.NoFma.Kernel
public import Mathri.Sin.F64.NoFma.Fn
public import Mathri.Sin.F64.NoFma.FnIR
import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Pi.F64.NoFma.Inst

open Mathri.Sin Mathri.Sin.F64.TableData Mathri.Cos Mathri.Tan Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## `p = 26` and `p = 27` -/

def sinpi_p26 : CertifiedPi64 where
  which := .sin
  fn := fastPiShortFn false (kerCall "sin_p26_nf_kernel" (d5nKerIR T.ws))
    (ppn1FnK (kerCall "sin_p26_nf_kernel" (d5nKerIR T.ws)) .sin "mathri_sinpi_p26") "mathri_sinpi_p26"
  p := some 26
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.sinpi_p26"
  sound := fastPiShortFn_spec false (kerCall_eval _ (d5nKerIR_eval T.ws)) (d5nKer_ok T_ok) _
    (ppn1FnK_spec .sin (kerCall_eval _ (d5nKerIR_eval T.ws))
      (ppKerOKe_sin (d5nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

def cospi_p26 : CertifiedPi64 where
  which := .cos
  fn := fastPiShortFn true (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32)
    (ppn1FnK (kerCallAt "sin_p26_nf_kernel" (d5nKerIR T.ws) 64#32) .cos "mathri_cospi_p26") "mathri_cospi_p26"
  p := some 26
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.cospi_p26"
  sound := fastPiShortFn_spec true (kerCallAt_eval _ _ (d5nKerIR_eval T.ws)) (d5nKer_ok T_ok) _
    (ppn1FnK_spec .cos (kerCallAt_eval _ _ (d5nKerIR_eval T.ws))
      (ppKerOKe_cos (d5nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

def tanpi_p27 : CertifiedPi64 where
  which := .tan
  fn := ppn1FnK (kerCall "tan_p27_nf_kernel" (tanKerDIR "sin_p26_nf_kernel" (d5nKerIR T.ws))) .tan
    "mathri_tanpi_p27"
  p := some 27
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.tanpi_p27"
  sound := ppn1FnK_spec .tan (kerCall_eval _ (tanKerDIR_eval _ (d5nKerIR_eval T.ws)))
    (ppKerOKe_tanD (d5nKer_rel T_ok) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) _

/-! ## `p = 9` and `p = 10` -/

def sinpi_p9 : CertifiedPi64 where
  which := .sin
  fn := fastPiShortFn false (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws))
    (ppn1FnK (kerCall "sin_p9_nf_kernel" (d3nKerIR T.ws)) .sin "mathri_sinpi_p9") "mathri_sinpi_p9"
  p := some 9
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.sinpi_p9"
  sound := fastPiShortFn_spec false (kerCall_eval _ (d3nKerIR_eval T.ws)) (d3nKer_ok T_ok) _
    (ppn1FnK_spec .sin (kerCall_eval _ (d3nKerIR_eval T.ws))
      (ppKerOKe_sin (d3nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

def cospi_p9 : CertifiedPi64 where
  which := .cos
  fn := fastPiShortFn true (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32)
    (ppn1FnK (kerCallAt "sin_p9_nf_kernel" (d3nKerIR T.ws) 64#32) .cos "mathri_cospi_p9") "mathri_cospi_p9"
  p := some 9
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.cospi_p9"
  sound := fastPiShortFn_spec true (kerCallAt_eval _ _ (d3nKerIR_eval T.ws)) (d3nKer_ok T_ok) _
    (ppn1FnK_spec .cos (kerCallAt_eval _ _ (d3nKerIR_eval T.ws))
      (ppKerOKe_cos (d3nKer_ok T_ok) le_rfl (by norm_num)) (by norm_num) _) _

def tanpi_p10 : CertifiedPi64 where
  which := .tan
  fn := ppn1FnK (kerCall "tan_p10_nf_kernel" (tanKerDIR "sin_p9_nf_kernel" (d3nKerIR T.ws))) .tan
    "mathri_tanpi_p10"
  p := some 10
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.tanpi_p10"
  sound := ppn1FnK_spec .tan (kerCall_eval _ (tanKerDIR_eval _ (d3nKerIR_eval T.ws)))
    (ppKerOKe_tanD (d3nKer_rel T_ok) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) _

/-! ## `p = 2` -/

def sinpi_p2 : CertifiedPi64 where
  which := .sin
  fn := fastPiNfFn false (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws))
    (ppnFnK (kerCall "sin_p2_nf_kernel" (d2nKerIR T.ws)) .sin "mathri_sinpi_p2") "mathri_sinpi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.sinpi_p2"
  sound := fastPiNfFn_spec false (by norm_num) (kerCall_eval _ (d2nKerIR_eval T.ws)) (d2nKer_ok T_ok) _
    (ppnFnK_spec .sin (kerCall_eval _ (d2nKerIR_eval T.ws))
      (ppKerOKe_sin (d2nKer_ok T_ok) (by norm_num) (by norm_num)) (by norm_num) _) _

def cospi_p2 : CertifiedPi64 where
  which := .cos
  fn := fastPiNfFn true (kerCallAt "sin_p2_nf_kernel" (d2nKerIR T.ws) 64#32)
    (ppnFnK (kerCallAt "sin_p2_nf_kernel" (d2nKerIR T.ws) 64#32) .cos "mathri_cospi_p2") "mathri_cospi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.cospi_p2"
  sound := fastPiNfFn_spec true (by norm_num) (kerCallAt_eval _ _ (d2nKerIR_eval T.ws)) (d2nKer_ok T_ok) _
    (ppnFnK_spec .cos (kerCallAt_eval _ _ (d2nKerIR_eval T.ws))
      (ppKerOKe_cos (d2nKer_ok T_ok) (by norm_num) (by norm_num)) (by norm_num) _) _

def tanpi_p2 : CertifiedPi64 where
  which := .tan
  fn := ppnFnK (kerCall "tan_p2_nf_kernel" (tanKerDIR "sin_nf_kernel" (Mathri.NoFma.nfKerIR T.ws)))
    .tan "mathri_tanpi_p2"
  p := some 2
  theorem_ := "Mathri.Pi.F64.NoFma.Inst.tanpi_p2"
  sound := ppnFnK_spec .tan (kerCall_eval _ (tanKerDIR_eval _ (Mathri.NoFma.nfKerIR_eval T.ws)))
    (ppKerOKe_tanD (Mathri.NoFma.nfKer_rel T_ok) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) _

end Mathri.Pi.F64.NoFma.Inst
