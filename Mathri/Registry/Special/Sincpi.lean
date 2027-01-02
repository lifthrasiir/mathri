/-
The `sincpif` and `sincpi` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sincpi.Promise
public import Mathri.Special.Sincpi.F32.P0.Gen
public import Mathri.Special.Sincpi.F32.P0.Any
public import Mathri.Special.Sincpi.F32.P0.Row
public import Mathri.Special.Sincpi.F32.CR.Gen
public import Mathri.Special.Sincpi.F32.IN.Gen
public import Mathri.Special.Sincpi.F64.P0.Gen
public import Mathri.Special.Sincpi.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sincpif_*`. -/
def sincpif : Fam where
  F := Sincpi.sincpif
  ladder := [prog Sincpi.ofSincpif Sincpi.F32.P0.Row.certified,
    prog Sincpi.ofSincpifCR Sincpi.F32.CR.Gen.certified]
  ladderNoFma := [prog Sincpi.ofSincpif Sincpi.F32.P0.Gen.noFma,
    prog Sincpi.ofSincpifCR Sincpi.F32.CR.NoFma.certified]
  work := [prog Sincpi.ofSincpif Sincpi.F32.P0.Any.certified]
  workNoFma := [prog Sincpi.ofSincpif Sincpi.F32.P0.Any.certified]

/-- `mathri_sincpi_*`. -/
def sincpi : Fam where
  F := Sincpi.sincpi
  ladder := [prog Sincpi.ofSincpi Sincpi.F64.P0.Gen.certifiedFma]
  ladderNoFma := [prog Sincpi.ofSincpi Sincpi.F64.P0.Gen.certified]

def sincpiEntries : Entries where
  fams := [sincpif, sincpi]
  -- `mathri_sincpif_p0` with FMA, and what the one without runs outside round-to-nearest
  anyModes32 := [Sincpi.F32.P0.Row.any, Sincpi.F32.P0.Any.alt]
  altModes32NoFma := [Sincpi.F32.P0.Any.altP0NoFma]
  inFams := [⟨Sincpi.sincpifIn, Sincpi.ofSincpifIn Sincpi.F32.IN.Gen.certified Sincpi.F32.IN.NoFma.certified⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Sincpi.F32.IN.AnyMode.tryInFma]
  tryInsNoFma := [Sincpi.F32.IN.AnyMode.tryIn]
  dirs32 := [⟨"sincpif", .mk Sincpi.sincpiR, fun _ => True, Sincpi.sincpifIn,
    Sincpi.ofSincpifIn Sincpi.F32.IN.Gen.certified Sincpi.F32.IN.NoFma.certified,
    fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
