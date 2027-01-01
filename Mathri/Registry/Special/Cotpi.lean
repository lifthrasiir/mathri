/-
The `cotpif` and `cotpi` families (docs/cotpi.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cotpi.Promise
public import Mathri.Special.Cotpi.F32.P0.Gen
public import Mathri.Special.Cotpi.F32.Any
public import Mathri.Special.Cotpi.F32.P0.Row
public import Mathri.Special.Cotpi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cotpif_*`. -/
def cotpif : Fam where
  F := Cotpi.cotpif
  ladder := [progV Cotpi.ofCotpif Cotpi.F32.P0.Row.certified Cotpi.F32.P0.Row.lanes]
  ladderNoFma := [prog Cotpi.ofCotpif Cotpi.F32.P0.Gen.p0NoFma]
  work := [prog Cotpi.ofCotpif Cotpi.F32.Any.certified]
  workNoFma := [prog Cotpi.ofCotpif Cotpi.F32.Any.certified]

/-- `mathri_cotpi_*`. -/
def cotpi : Fam where
  F := Cotpi.cotpi
  ladder := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0]
  ladderNoFma := [prog Cotpi.ofCotpi Cotpi.F64.P0.Gen.p0NoFma]

def cotpiEntries : Entries where
  fams := [cotpif, cotpi]
  -- `mathri_cotpif_p0` with FMA, and what the one without runs outside round-to-nearest
  anyModes32 := [Cotpi.F32.P0.Row.any, Cotpi.F32.Any.alt]
  anyModes32Spmd := [Cotpi.F32.P0.Row.anyLanes]
  altModes32NoFma := [Cotpi.F32.Any.altP0NoFma]

end Mathri.Registry
