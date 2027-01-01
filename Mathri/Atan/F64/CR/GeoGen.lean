/-
`mathri_asin_cr` and `mathri_acos_cr` in scalar code with FMA (docs/atan.md, "Cells of x²"): one polynomial
for each cell of `x²` and a rounding test (`Mathri.Atan.Geo.crFn`) where `2^-26 ≤ |x| < 0.998` (`asin`) and
`2^-55 ≤ |x| < 0.998` (`acos`). The programs of `Mathri.Atan.F64.CR.Inst` are the slow path, and they alone
need the axioms `Mathri.TMD.asin_tmd` and `acos_tmd`. Below those ranges the result is `x` or `RN(π/2)`, tested for
first (`Mathri.Atan.tinyFirst`).

`atan_cr` is the same for `2^-27 ≤ |x| < 255`, with the program `mathri_atan_cr` runs (`ZInst.atan_cr`) as the
slow path. It is a work version: it has less latency than that one and less throughput.
-/
module

public import Mathri.Atan.F64.CR.GeoAsinData
public import Mathri.Atan.F64.CR.GeoAtanData
public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.CR.TinyFirst
public import Mathri.Atan.F64.CR.ZInst
public import Mathri.Atan.Geo.Atan4Fine

@[expose] public section

namespace Mathri.Atan.F64.CR.GeoGen

open Mathri.Atan Mathri.Atan.Geo

/-- `mathri_asin_cr`. -/
def asin_cr : CertifiedAsinCR where
  fn := tinyFirst wLoS asinTinyRN
    (crFn false wLoS wHiS GeoAsinData.T GeoAsinData.U Inst.asin_cr.fn "asin_rest" "mathri_asin_cr")
  theorem_ := "Mathri.Atan.F64.CR.GeoGen.asin_cr"
  sound := asinTiny_spec (crAsin_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.ok Inst.asin_cr.sound _ _)

/-- `mathri_acos_cr`. -/
def acos_cr : CertifiedAcosCR where
  fn := tinyFirst wLoC acosTinyRN
    (crFn true wLoC wHiS GeoAsinData.T GeoAsinData.U Inst.acos_cr.fn "acos_rest" "mathri_acos_cr")
  theorem_ := "Mathri.Atan.F64.CR.GeoGen.acos_cr"
  sound := acosTiny_spec (crAcos_spec (A := Asin4.A) ⟨rfl, rfl⟩ rfl Asin4.ok GeoAsinData.okc Inst.acos_cr.sound _ _)

/-- `mathri_atan_cr_cells`, on a table of its own. -/
def atan_cr : CertifiedAtanCR where
  fn := crFn false wLoT wHiT GeoAtanData.T GeoAtanData.U ZInst.atan_cr.fn "atan_z" "mathri_atan_cr_cells" false
  theorem_ := "Mathri.Atan.F64.CR.GeoGen.atan_cr"
  sound := crAtan_spec (A := Atan4.A) ⟨rfl, rfl⟩ rfl Atan4Fine.ok GeoAtanData.ok ZInst.atan_cr.sound _ _

end Mathri.Atan.F64.CR.GeoGen
