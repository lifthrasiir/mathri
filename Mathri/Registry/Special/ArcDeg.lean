/-
The arc sine, arc cosine and arc tangent in degrees: `asindf`, `acosdf`, `atandf`. The programs have
no FMA, and serve both ladders.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.ArcDeg.Promise
public import Mathri.Special.ArcDeg.F32.P0.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- A family of one program for both kinds of targets. -/
def arcDegFam (c : ArcDeg.CertifiedArcDeg32) : Fam where
  F := ArcDeg.arcDeg32 c.which
  ladder := [{ impl := ArcDeg.ofArcDeg32 c }]
  ladderNoFma := [{ impl := ArcDeg.ofArcDeg32 c }]

/-- The inverse functions in degrees. -/
def arcDegEntries : Entries where
  fams := [arcDegFam ArcDeg.F32.P0.Inst.asindf_p0, arcDegFam ArcDeg.F32.P0.Inst.acosdf_p0,
    arcDegFam ArcDeg.F32.P0.Inst.atandf_p0]

end Mathri.Registry
