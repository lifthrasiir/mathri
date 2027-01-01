/-
The registration of `jincpif` and `jincpi` (docs/jincpi.md). Outside round-to-nearest `jincpif` runs its scheme in the caller's mode,
and `jincpi` tries a program of that mode.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Jincpi.Promise
public import Mathri.Special.Jincpi.F32.P0.Gen
public import Mathri.Special.Jincpi.F32.P0.Any
public import Mathri.Special.Jincpi.F64.Promise
public import Mathri.Special.Jincpi.F64.P0.Gen
public import Mathri.Special.Jincpi.F64.P0.Any

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_jincpif_*`. -/
def jincpif : Fam where
  F := Jincpi.jincpif
  ladder := [prog Jincpi.ofJincpif Jincpi.F32.P0.Gen.jincpif_p0]
  ladderNoFma := [prog Jincpi.ofJincpif Jincpi.F32.P0.Gen.jincpif_p0NoFma]
  work := [prog Jincpi.ofJincpif (Jincpi.F32.P0.Any.cert true)]
  workNoFma := [prog Jincpi.ofJincpif (Jincpi.F32.P0.Any.cert false)]

/-- `mathri_jincpi_*`. -/
def jincpi : Fam where
  F := Jincpi.F64.jincpi
  ladder := [prog Jincpi.F64.ofJincpi Jincpi.F64.P0.Gen.jincpi_p0]
  ladderNoFma := [prog Jincpi.F64.ofJincpi Jincpi.F64.P0.Gen.jincpi_p0NoFma]

def jincpiEntries : Entries where
  fams := [jincpif, jincpi]
  -- what `jincpi_p0` tries outside round-to-nearest
  tryModes := [Jincpi.F64.P0.Any.jincpi]
  -- what `jincpif_p0` runs outside round-to-nearest
  anyModes32 := [Jincpi.F32.P0.Any.anyMode true]
  anyModes32NoFma := [Jincpi.F32.P0.Any.anyMode false]
  altModes32 := [Jincpi.F32.P0.Any.altFma]
  altModes32NoFma := [Jincpi.F32.P0.Any.altNoFma]

end Mathri.Registry
