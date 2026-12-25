/-
The `sinhcf` and `sinhc` families (`Mathri.Registry.Entries`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Sinhc.Promise
public import Mathri.Sinhc.F32.P0.Gen
public import Mathri.Sinhc.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

/-- `mathri_sinhcf_*`. -/
def sinhcf : Fam where
  F := Sinhc.sinhcf
  ladder := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.certified]
  ladderNoFma := [prog Sinhc.ofSinhcf Sinhc.F32.P0.Gen.certified]

/-- `sinhc` has one program, with no FMA. -/
def sinhc : Fam where
  F := Sinhc.sinhc
  ladder := [prog Sinhc.ofSinhc Sinhc.F64.P0.Gen.certified]
  ladderNoFma := [prog Sinhc.ofSinhc Sinhc.F64.P0.Gen.certified]

def sinhcEntries : Entries where
  fams := [sinhcf, sinhc]

end Mathri.Registry
