/-
The registration of `logcoshf` (docs/logcosh.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Logcosh.Promise
public import Mathri.Special.Logcosh.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri Mathri.Special

/-- `mathri_logcoshf_p0`, without FMA, serves both ladders. -/
def logcoshf : Fam where
  F := Logcosh.logcoshf
  ladder := [prog Logcosh.of32 Logcosh.F32.P0.Gen.certified]
  ladderNoFma := [prog Logcosh.of32 Logcosh.F32.P0.Gen.certified]

/-- What the family registers. -/
def logcoshEntries : Entries where
  fams := [logcoshf]

end Mathri.Registry
