/-
The programs of the binary64 `asinpi` and `acospi` `_pN` without FMA outside round-to-nearest: those of
`asin` and `acos` (`Mathri.Atan.F64.AnyMode.NoFma.Pn`) times `1/π`, the tight ones by `ivMulN` and
`fixDD`, the loose ones by one product.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.Pn.Fn
public import Mathri.Atanpi.F64.AnyMode.NoFma.Fn

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Geo Mathri.Atanpi Mathri.Atanpi.F64.AnyMode
  Mathri.Atan.F64.AnyMode.NoFma.Pn FloatLib.Floats

/-- `(h + l)/π` rounded faithfully, on `[l, h, …]`. -/
def ivFixIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (ts := [.f64, .f64]) (names := ["p", "s"]) ivMulNIR fixDDIR

/-- Below `2^-27`, round the product by the upper approximation to `1/π` toward zero. -/
def tinyIR : Exp [.f64] .f64 := truncMulIR wIvH

/-- The loose tier can round the product directly in the caller's mode. -/
def tinyLoIR : Exp [.f64] .f64 := .mul64 (v# 0) (.f64 wIvH)

/-- `2^-27`. -/
def wLoP : BitVec 64 := 0x3e40000000000000#64

/-- `2^-53`, below which `acospi` is `1/2 - y`. -/
def wLoCP : BitVec 64 := 0x3ca0000000000000#64

/-- `asinpi`, faithful. -/
def asinpiFn (name : String) : Fn1D :=
  shellIR wLoP wHiS (cols8 Atan.F64.P0.GeoAsinData.T Atan.F64.P0.GeoAsinData.U) asinOps
    (hlIR _ 20 0 ivFixIR) tinyIR (ansFn "mathri_asinpi_full_any_nf") "asinpi_full_any_nf" name

/-- `acospi`, faithful. -/
def acospiFn (name : String) : Fn1D :=
  shellIR wLoCP wHiS (cols8 Atan.F64.P0.GeoAsinData.T Atan.F64.P0.GeoAsinData.U) acosOps
    (hlIR _ 4 0 ivFixIR) ancNearIR (ancFn "mathri_acospi_full_any_nf") "acospi_full_any_nf" name

/-- The product of the last value by `RN(1/π)`. -/
def mulIvIR {Γ : List Ty} (n : ℕ) : Exp (SL.Ctx Γ n) .f64 := .mul64 (SL.varIR n 0) (.f64 wIvH)

/-- `asinpi` within `2^19` ulp. -/
def asinpiLoFn (name : String) : Fn1D :=
  shellIR wLoP wHiS (cols4 Atan.F64.P18.GeoAsinData.T Atan.F64.P18.GeoAsinData.U) ops4n (mulIvIR _) tinyLoIR
    (ansFn "mathri_asinpi_full_any_nf") "asinpi_full_any_nf" name

/-- `acospi` within `2^20` ulp. -/
def acospiLoFn (name : String) : Fn1D :=
  shellIR wLoCP wHiS (cols4 Atan.F64.P18.GeoAsinData.T Atan.F64.P18.GeoAsinData.U) ops4nc (mulIvIR _)
    ancNearIR (ancFn "mathri_acospi_full_any_nf") "acospi_full_any_nf" name

end Mathri.Atanpi.F64.AnyMode.NoFma.Pn
