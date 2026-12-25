/-
The `sincpif` and `sincpi` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sincpi.Promise
public import Mathri.Special.Sincpi.F32.P0.Gen
public import Mathri.Special.Sincpi.F32.CR.Gen
public import Mathri.Special.Sincpi.F32.IN.Gen
public import Mathri.Special.Sincpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_sincpif_*`. -/
def sincpif : Fam where
  F := Sincpi.sincpif
  ladder := [prog Sincpi.ofSincpif Sincpi.F32.P0.Gen.certified,
    prog Sincpi.ofSincpifCR Sincpi.F32.CR.Gen.certified]
  ladderNoFma := [prog Sincpi.ofSincpif Sincpi.F32.P0.Gen.certified,
    prog Sincpi.ofSincpifCR Sincpi.F32.CR.Gen.certified]

/-- `mathri_sincpi_*`: one program, with no FMA. -/
def sincpi : Fam where
  F := Sincpi.sincpi
  ladder := [prog Sincpi.ofSincpi Sincpi.F64.P0.Gen.certified]
  ladderNoFma := [prog Sincpi.ofSincpi Sincpi.F64.P0.Gen.certified]

def sincpiEntries : Entries where
  fams := [sincpif, sincpi]
  inFams := [⟨Sincpi.sincpifIn, Sincpi.ofSincpifIn Sincpi.F32.IN.Gen.certified⟩]
  dirs32 := [⟨"sincpif", .mk Sincpi.sincpiR, fun _ => True, Sincpi.sincpifIn,
    Sincpi.ofSincpifIn Sincpi.F32.IN.Gen.certified,
    fun _ h x hx _ => by rw [Erased.out_mk]; exact h.1 x hx⟩]

end Mathri.Registry
