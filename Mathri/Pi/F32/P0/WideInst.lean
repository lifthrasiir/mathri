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

def sinpif_p0 : CertifiedPi32 where
  which := .sin
  fn := wideFn F64.P26.Inst.sinpi_p26.fn "pi64_sin_p26" "mathri_sinpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.sinpif_p0"
  sound := wideFn_spec (by norm_num) F64.P26.Inst.sinpi_p26.sound _ _

def cospif_p0 : CertifiedPi32 where
  which := .cos
  fn := wideFn F64.P26.Inst.cospi_p26.fn "pi64_cos_p26" "mathri_cospif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.cospif_p0"
  sound := wideFn_spec (by norm_num) F64.P26.Inst.cospi_p26.sound _ _

def tanpif_p0 : CertifiedPi32 where
  which := .tan
  fn := wideFn F64.P19.Inst.tanpi_p19.fn "pi64_tan_p19" "mathri_tanpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.tanpif_p0"
  sound := wideFn_spec (by norm_num) F64.P19.Inst.tanpi_p19.sound _ _

def sinpif_p0NoFma : CertifiedPi32 where
  which := .sin
  fn := wideFn F64.P26.Inst.sinpi_p26NoFma.fn "pi64_sin_p26_nf" "mathri_sinpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.sinpif_p0NoFma"
  sound := wideFn_spec (by norm_num) F64.P26.Inst.sinpi_p26NoFma.sound _ _

def cospif_p0NoFma : CertifiedPi32 where
  which := .cos
  fn := wideFn F64.P26.Inst.cospi_p26NoFma.fn "pi64_cos_p26_nf" "mathri_cospif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.cospif_p0NoFma"
  sound := wideFn_spec (by norm_num) F64.P26.Inst.cospi_p26NoFma.sound _ _

def tanpif_p0NoFma : CertifiedPi32 where
  which := .tan
  fn := wideFn F64.P19.Inst.tanpi_p19NoFma.fn "pi64_tan_p19_nf" "mathri_tanpif_p0_wide"
  p := some 0
  theorem_ := "Mathri.Pi.F32.P0.WideInst.tanpif_p0NoFma"
  sound := wideFn_spec (by norm_num) F64.P19.Inst.tanpi_p19NoFma.sound _ _

end Mathri.Pi.F32.P0.WideInst
