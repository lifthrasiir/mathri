/-
The `sinhcf` family (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Sinhc.Promise
public import Mathri.Sinhc.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

/-- `mathri_sinhcf_*`. -/
def sinhcf : Fam where
  F := Sinhc.sinhcf
  ladder := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.certified]
  ladderNoFma := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.certified]

def sinhcEntries : Entries where
  fams := [sinhcf]

end Mathri.Registry
