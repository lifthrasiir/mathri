/-
The registration of `log_ndtrf` (docs/log_ndtrf.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.LogNdtr.F32.P0.Gen

@[expose] public section

namespace Mathri.Registry

/-- `log_ndtrf`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def logNdtrfFam : Fam where
  F := LogNdtr.logNdtrf
  ladder := [prog LogNdtr.ofLogNdtrf LogNdtr.F32.P0.Gen.p0]
  ladderNoFma := [prog LogNdtr.ofLogNdtrf LogNdtr.F32.P0.Gen.p0]

/-- What this module registers. -/
def logNdtrEntries : Entries where
  fams := [logNdtrfFam]

end Mathri.Registry
