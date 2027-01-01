/-
The binary32 programs on cells of `x²` (`Mathri.Atan.Geo32.fn`) keep their promise in every rounding
mode: outside round-to-nearest they run `mathri_atanf_p0_rows`, `mathri_asinf_cr` or `mathri_acosf_cr`
(`Mathri.Registry.altModes32`), proved in every mode.
-/
module

public import Mathri.Atan.F32.CrAlt
public import Mathri.Atan.F32.P0.RowDirInst
public import Mathri.Atan.F32.P0.GeoInst
public import Mathri.Atan.F32.P3.AsinGen
public import Mathri.Atan.F32.P6.AcosGen
public import Mathri.Atan.F32.P6.AtanGen

@[expose] public section

namespace Mathri.Atan.F32.Geo.Alt

open Mathri.Atan

theorem atanf_p0_any (m : Mathri.IR.Mode) :
    AtanSpec32 (P0.GeoInst.atanf_p0.fn.runAlt P0.RowDirInst.atanf_p0.fn m) 0 :=
  atanf_alt P0.GeoInst.atanf_p0 P0.RowDirInst.atanf_p0 P0.RowDirInst.any (by decide) m

theorem asinf_p0_any (m : Mathri.IR.Mode) :
    AsinSpec32 (P0.GeoInst.asinf_p0.fn.runAlt CrAlt.asinfSq.fn m) 0 :=
  asinf_alt P0.GeoInst.asinf_p0 CrAlt.asinfSq CrAlt.asinfSq_any (by decide) m

theorem acosf_p0_any (m : Mathri.IR.Mode) :
    AcosSpec32 (P0.GeoInst.acosf_p0.fn.runAlt CrAlt.acosfSq.fn m) 0 :=
  acosf_alt P0.GeoInst.acosf_p0 CrAlt.acosfSq CrAlt.acosfSq_any (by decide) m

theorem atanf_p6_any (m : Mathri.IR.Mode) :
    AtanSpec32 (P6.AtanGen.certified.fn.runAlt P0.RowDirInst.atanf_p0.fn m) 6 :=
  atanf_alt P6.AtanGen.certified P0.RowDirInst.atanf_p0 P0.RowDirInst.any (by decide) m

theorem asinf_p3_any (m : Mathri.IR.Mode) :
    AsinSpec32 (P3.AsinGen.certified.fn.runAlt CrAlt.asinfSq.fn m) 3 :=
  asinf_alt P3.AsinGen.certified CrAlt.asinfSq CrAlt.asinfSq_any (by decide) m

theorem acosf_p6_any (m : Mathri.IR.Mode) :
    AcosSpec32 (P6.AcosGen.certified.fn.runAlt CrAlt.acosfSq.fn m) 6 :=
  acosf_alt P6.AcosGen.certified CrAlt.acosfSq CrAlt.acosfSq_any (by decide) m

end Mathri.Atan.F32.Geo.Alt
