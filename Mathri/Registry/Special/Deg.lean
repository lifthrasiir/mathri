/-
The sine, cosine and tangent of an angle in degrees: `sindf`, `cosdf`, `tandf`. The faithful programs
come with FMA and without; the correctly rounded ones have none and serve both ladders. Outside
round-to-nearest the faithful ones run `Mathri.Special.Deg.F32.P0.Any`, one program for both ladders,
without a change of mode.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Deg.Promise
public import Mathri.Special.Deg.F32.Inst
public import Mathri.Special.Deg.F32.IN.Inst
public import Mathri.Special.Deg.F32.P0.Any
public import Mathri.Special.Deg.F32.IN.AnyModeFma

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
  ladderNoFma := [deg32 Deg.F32.Inst.sindf_p0NoFma,
    deg32 Deg.F32.Inst.sindf_cr]
  work := [deg32 (Deg.F32.P0.Any.certified .sin)]
  workNoFma := [deg32 (Deg.F32.P0.Any.certified .sin)]

def cosdf : Fam where
  F := Deg.deg32 .cos
  ladder := [deg32 Deg.F32.Inst.cosdf_p0,
    deg32 Deg.F32.Inst.cosdf_cr]
  ladderNoFma := [deg32 Deg.F32.Inst.cosdf_p0NoFma,
    deg32 Deg.F32.Inst.cosdf_cr]
  work := [deg32 (Deg.F32.P0.Any.certified .cos)]
  workNoFma := [deg32 (Deg.F32.P0.Any.certified .cos)]

def tandf : Fam where
  F := Deg.deg32 .tan
  ladder := [deg32 Deg.F32.Inst.tandf_p0,
    deg32 Deg.F32.Inst.tandf_cr]
  ladderNoFma := [deg32 Deg.F32.Inst.tandf_p0NoFma,
    deg32 Deg.F32.Inst.tandf_cr]
  work := [deg32 (Deg.F32.P0.Any.certified .tan)]
  workNoFma := [deg32 (Deg.F32.P0.Any.certified .tan)]

/-- The functions of degrees. -/
def degEntries : Entries where
  fams := [sindf, cosdf, tandf]
  inFams := [⟨Deg.deg32In .sin, Deg.ofDeg32In Deg.F32.IN.Inst.sindf_in⟩,
    ⟨Deg.deg32In .cos, Deg.ofDeg32In Deg.F32.IN.Inst.cosdf_in⟩,
    ⟨Deg.deg32In .tan, Deg.ofDeg32In Deg.F32.IN.Inst.tandf_in⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [.sin, .cos, .tan].map Deg.F32.IN.AnyMode.tryInFma
  tryInsNoFma := [.sin, .cos, .tan].map Deg.F32.IN.AnyMode.tryIn
  dirs32 := [Deg.degDir32 Deg.F32.IN.Inst.sindf_in, Deg.degDir32 Deg.F32.IN.Inst.cosdf_in,
    Deg.degDir32 Deg.F32.IN.Inst.tandf_in]
  anyModes32 := [Deg.F32.P0.Any.alt .sin, Deg.F32.P0.Any.alt .cos, Deg.F32.P0.Any.alt .tan]
  altModes32 := [Deg.F32.P0.Any.altSin, Deg.F32.P0.Any.altCos, Deg.F32.P0.Any.altTan]
  altModes32NoFma := [Deg.F32.P0.Any.altSinNoFma, Deg.F32.P0.Any.altCosNoFma,
    Deg.F32.P0.Any.altTanNoFma]

end Mathri.Registry
