/-
`mathri_{sin,cos,tan}pif_p0_wide`: the faithful binary32 functions in round-to-nearest on the table-free
binary64 kernels (`Mathri.Pi.wideFn`), `sinpi` and `cospi` within `2^26` ulps of binary64 and `tanpi`
within `2^19`, with FMA and without. In the other modes `mathri_{sin,cos,tan}pif_p0` runs.
-/
module

public import Mathri.Pi.F32.Wide
public import Mathri.Pi.F64.P26.Inst
public import Mathri.Pi.F64.P19.Inst

@[expose] public section

namespace Mathri.Pi.F32.P0.WideInst

open Mathri.Pi.Mod1D Mathri.Pi.F64

def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := wideFn (sinMainIR (P26.Kernel.kSIR false)) "pi32_sin_p26" "mathri_sinpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.sinpif_p0"
  sound := wideFn_spec (w := .sin) (p := 26) (sinMainIR_eval (P26.Kernel.kSIR_eval false)) (by norm_num)
    (fun _ hx hd hh => sinMain_spec P26.Kernel.kS_ok (P26.Inst.ok.trans (by norm_num)) hx hd hh) _ _

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := wideFn (cosMainIR (P26.Kernel.kCIR false)) "pi32_cos_p26" "mathri_cospif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.cospif_p0"
  sound := wideFn_spec (w := .cos) (p := 26) (cosMainIR_eval (P26.Kernel.kCIR_eval false)) (by norm_num)
    (fun _ hx hd hh => cosMain_spec P26.Kernel.kC_ok (P26.Inst.ok) (by norm_num) hx hd hh) _ _

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := wideFn (tanMainIR (P19.TanKernel.kTIR false)) "pi32_tan_p19" "mathri_tanpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.tanpif_p0"
  sound := wideFn_spec (w := .tan) (p := 19) (tanMainIR_eval (P19.TanKernel.kTIR_eval false)) (by norm_num)
    (fun _ hx hd hh => tanMain_spec P19.TanKernel.kT_ok (by unfold P19.TanKernel.ε; norm_num) hx hd hh) _ _

def sinpif_p0NoFma : CertifiedPi32 where
  which := .sin
  fn := wideFn (sinMainIR (P26.Kernel.kSIR true)) "pi32_sin_p26_nf" "mathri_sinpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.sinpif_p0NoFma"
  sound := wideFn_spec (w := .sin) (p := 26) (sinMainIR_eval (P26.Kernel.kSIR_eval true)) (by norm_num)
    (fun _ hx hd hh => sinMain_spec P26.Kernel.kS_ok (P26.Inst.ok.trans (by norm_num)) hx hd hh) _ _

def cospif_p0NoFma : CertifiedPi32 where
  which := .cos
  fn := wideFn (cosMainIR (P26.Kernel.kCIR true)) "pi32_cos_p26_nf" "mathri_cospif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.cospif_p0NoFma"
  sound := wideFn_spec (w := .cos) (p := 26) (cosMainIR_eval (P26.Kernel.kCIR_eval true)) (by norm_num)
    (fun _ hx hd hh => cosMain_spec P26.Kernel.kC_ok (P26.Inst.ok) (by norm_num) hx hd hh) _ _

def tanpif_p0NoFma : CertifiedPi32 where
  which := .tan
  fn := wideFn (tanMainIR (P19.TanKernel.kTIR true)) "pi32_tan_p19_nf" "mathri_tanpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.tanpif_p0NoFma"
  sound := wideFn_spec (w := .tan) (p := 19) (tanMainIR_eval (P19.TanKernel.kTIR_eval true)) (by norm_num)
    (fun _ hx hd hh => tanMain_spec P19.TanKernel.kT_ok (by unfold P19.TanKernel.ε; norm_num) hx hd hh) _ _

end Mathri.Pi.F32.P0.WideInst
