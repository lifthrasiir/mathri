/-
`mathri_atan_in`, `mathri_asin_in` and `mathri_acos_in` with FMA: the first stages of the `cr` programs with
the neighbour test (`Mathri.Atan.F64.IN.Near`), `atan` with its own programs outside the first stage's range
(`Mathri.Atan.F64.IN.Far`), and the programs of `Mathri.Atan.F64.IN.Inst` as the slow
path, which alone need the axioms `Mathri.TMD.atan_in_tmd`, `asin_in_tmd` and `acos_in_tmd`. `asin` and `acos` test
for the arguments below the first stage first (`Mathri.Atan.F64.IN.TinyIn`).
-/
module

public import Mathri.Atan.F64.IN.Inst
public import Mathri.Atan.F64.IN.Far
public import Mathri.Atan.F64.IN.TinyIn
public import Mathri.Atan.F64.CR.RowGen

@[expose] public section

namespace Mathri.Atan.F64.IN.NearInst

open Mathri.Atan

/-- `mathri_atan_in`. -/
def atan_in : CertifiedAtanIn where
  fn := atanInFn XData.W Inst.atan_in.fn "atan_in_full" "mathri_atan_in"
  theorem_ := "Mathri.Atan.F64.IN.NearInst.atan_in"
  sound := atanInFn_spec XData.inst Inst.atan_in.sound _ _

/-- `mathri_asin_in`. -/
def asin_in : CertifiedAsinIn where
  fn := tinyFirstIn 0x3e50000000000000#64 asinTinyEnds (asinRkInFn CR.RowGen.W Inst.asin_in.fn "asin_in_full" "mathri_asin_in")
  theorem_ := "Mathri.Atan.F64.IN.NearInst.asin_in"
  sound := asinTinyIn_spec (by rw [asinRkInFn_run]; exact asinRkIn_spec CR.RowGen.inst Inst.asin_in.sound)

/-- `mathri_acos_in`. -/
def acos_in : CertifiedAcosIn where
  fn := tinyFirstIn 0x3c80000000000000#64 acosTinyEnds (acosRkInFn CR.RowGen.W Inst.acos_in.fn "acos_in_full" "mathri_acos_in")
  theorem_ := "Mathri.Atan.F64.IN.NearInst.acos_in"
  sound := acosTinyIn_spec (by rw [acosRkInFn_run]; exact acosRkIn_spec CR.RowGen.inst Inst.acos_in.sound)

end Mathri.Atan.F64.IN.NearInst
