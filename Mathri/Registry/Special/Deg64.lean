/-
The binary64 sine, cosine and tangent of an angle in degrees: `sind`, `cosd`, `tand`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Deg.F64.Promise
public import Mathri.Special.Deg.F64.P0.Inst
public import Mathri.Special.Deg.F64.NoFma

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- A binary64 program of its own family. -/
def deg64 (c : Deg.CertifiedDeg64) : Rung (Deg.deg64 c.which) := { impl := Deg.ofDeg64 c }

def sind : Fam where
  F := Deg.deg64 .sin
  ladder := [deg64 Deg.F64.P0.Inst.sind_p0]
  ladderNoFma := [deg64 Deg.F64.NoFma.sind_p0]

def cosd : Fam where
  F := Deg.deg64 .cos
  ladder := [deg64 Deg.F64.P0.Inst.cosd_p0]
  ladderNoFma := [deg64 Deg.F64.NoFma.cosd_p0]

def tand : Fam where
  F := Deg.deg64 .tan
  ladder := [deg64 Deg.F64.P0.Inst.tand_p0]
  ladderNoFma := [deg64 Deg.F64.NoFma.tand_p0]

/-- The binary64 functions of degrees. -/
def deg64Entries : Entries where
  fams := [sind, cosd, tand]

end Mathri.Registry
