/-
The registration of `log_ndtrf` (docs/log_ndtrf.md) and `log_ndtr` (docs/log_ndtr.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.LogNdtr.F32.P0.Gen
public import Mathri.Special.LogNdtr.F64.P5.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `log_ndtrf`: one program, with no FMA, for every accuracy on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def logNdtrfFam : Fam where
  F := LogNdtr.logNdtrf
  ladder := [prog LogNdtr.ofLogNdtrf LogNdtr.F32.P0.Gen.p0]
  ladderNoFma := [prog LogNdtr.ofLogNdtrf LogNdtr.F32.P0.Gen.p0]

/-- `log_ndtr`: one program within 32 ulp, with no FMA, on every target. It is proved in
round-to-nearest, which the C sets for the call. -/
def logNdtrFam : Fam where
  F := LogNdtr.logNdtr64
  ladder := [prog LogNdtr.ofLogNdtr LogNdtr.F64.P5.Gen.p5]
  ladderNoFma := [prog LogNdtr.ofLogNdtr LogNdtr.F64.P5.Gen.p5]
  minP := 5

/-- What this module registers. -/
def logNdtrEntries : Entries where
  fams := [logNdtrfFam, logNdtrFam]

end Mathri.Registry
