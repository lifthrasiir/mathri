/-
The faithful binary32 `asind`, `acosd` and `atand`, `mathri_{asin,acos,atan}df_p0`, with no axiom:
the faithful binary64 `asin`, `acos` and `atan` without FMA (`Mathri.Atan.F64.P0.Inst`), times
`RN(180/π)`.
-/
module

public import Mathri.Special.ArcDeg.F32.P0.Fn
public import Mathri.Atan.F64.P0.Inst

@[expose] public section

namespace Mathri.Special.ArcDeg.F32.P0.Inst

open Mathri.Atan.F64.P0.Inst

def asindf_p0 : CertifiedArcDeg32 where
  which := .sin
  fn := arcFn .sin "asin_p0_kernel" asin_p0NoFma.fn.body "mathri_asindf_p0"
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F32.P0.Inst.asindf_p0"
  sound := arcFn_spec (fn := .sin) (n64 := "mathri_asin_p0") (body := asin_p0NoFma.fn.body)
    asin_p0NoFma.sound _ _

def acosdf_p0 : CertifiedArcDeg32 where
  which := .cos
  fn := arcFn .cos "acos_p0_kernel" acos_p0NoFma.fn.body "mathri_acosdf_p0"
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F32.P0.Inst.acosdf_p0"
  sound := arcFn_spec (fn := .cos) (n64 := "mathri_acos_p0") (body := acos_p0NoFma.fn.body)
    acos_p0NoFma.sound _ _

def atandf_p0 : CertifiedArcDeg32 where
  which := .tan
  fn := arcFn .tan "atan_p0_kernel" atan_p0NoFma.fn.body "mathri_atandf_p0"
  p := 0
  theorem_ := "Mathri.Special.ArcDeg.F32.P0.Inst.atandf_p0"
  sound := arcFn_spec (fn := .tan) (n64 := "mathri_atan_p0") (body := atan_p0NoFma.fn.body)
    atan_p0NoFma.sound _ _

end Mathri.Special.ArcDeg.F32.P0.Inst
