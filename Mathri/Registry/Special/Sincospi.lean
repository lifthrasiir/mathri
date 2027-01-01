/-
The `sincospif` and `sincospi` families (docs/sincospi.md): programs that return a sine and a cosine
(`Mathri.InFamily.sincos`).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Sincospi.Promise
public import Mathri.Special.Sincospi.F32.P0.Gen
public import Mathri.Special.Sincospi.F64.P0.Gen

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

def sincospiEntries : Entries where
  inFams := [⟨Sincospi.sincospif, Sincospi.ofSincospif Sincospi.F32.P0.Gen.p0 Sincospi.F32.P0.Gen.p0NoFma⟩,
    ⟨Sincospi.sincospi, Sincospi.ofSincospi Sincospi.F64.P0.Gen.p0 Sincospi.F64.P0.Gen.p0NoFma⟩]
  -- with FMA, in every mode without the guard
  anyModesIn := [Sincospi.F32.P0.Gen.any]

end Mathri.Registry
