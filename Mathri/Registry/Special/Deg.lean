/-
The sine, cosine and tangent of an angle in degrees: `sindf`, `cosdf`, `tandf`. The programs have no
FMA, and serve both ladders.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Deg.Promise
public import Mathri.Special.Deg.F32.Inst
public import Mathri.Special.Deg.F32.IN.Inst

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- A binary32 program of its own family. -/
def deg32 (c : Deg.CertifiedDeg32) : Rung (Deg.deg32 c.which) := { impl := Deg.ofDeg32 c }

/-- The programs of `sindf`: the faithful one, with no axiom, for the `_pN` names. -/
def sindf : Fam where
  F := Deg.deg32 .sin
  ladder := [deg32 Deg.F32.Inst.sindf_p0,
    deg32 Deg.F32.Inst.sindf_cr]
  ladderNoFma := [deg32 Deg.F32.Inst.sindf_p0,
    deg32 Deg.F32.Inst.sindf_cr]

def cosdf : Fam where
  F := Deg.deg32 .cos
  ladder := [deg32 Deg.F32.Inst.cosdf_p0,
    deg32 Deg.F32.Inst.cosdf_cr]
  ladderNoFma := [deg32 Deg.F32.Inst.cosdf_p0,
    deg32 Deg.F32.Inst.cosdf_cr]

def tandf : Fam where
  F := Deg.deg32 .tan
  ladder := [deg32 Deg.F32.Inst.tandf_p0,
    deg32 Deg.F32.Inst.tandf_cr]
  ladderNoFma := [deg32 Deg.F32.Inst.tandf_p0,
    deg32 Deg.F32.Inst.tandf_cr]

/-- The functions of degrees. -/
def degEntries : Entries where
  fams := [sindf, cosdf, tandf]
  inFams := [⟨Deg.deg32In .sin, Deg.ofDeg32In Deg.F32.IN.Inst.sindf_in⟩,
    ⟨Deg.deg32In .cos, Deg.ofDeg32In Deg.F32.IN.Inst.cosdf_in⟩,
    ⟨Deg.deg32In .tan, Deg.ofDeg32In Deg.F32.IN.Inst.tandf_in⟩]
  dirs32 := [Deg.degDir32 Deg.F32.IN.Inst.sindf_in, Deg.degDir32 Deg.F32.IN.Inst.cosdf_in,
    Deg.degDir32 Deg.F32.IN.Inst.tandf_in]

end Mathri.Registry
