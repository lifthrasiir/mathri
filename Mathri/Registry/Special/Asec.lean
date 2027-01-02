/-
`asecf` and `asec`: one program each, without FMA, `asecf_in`, from which `asecf_cr` takes the directed
modes, and the work version `asec_p3`.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Asec.Promise
public import Mathri.Special.Asec.F32.CR.Gen
public import Mathri.Special.Asec.F32.IN.Gen
public import Mathri.Special.Asec.F64.P0.Gen
public import Mathri.Special.Asec.F64.P3.Gen
public import Mathri.Special.Asec.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `asecf` and `asec`: without FMA. -/
def asecEntries : Entries where
  fams := [
    { F := Asec.asecf
      ladder := [prog Asec.ofAsecfCR Asec.F32.CR.Gen.certified]
      ladderNoFma := [prog Asec.ofAsecfCR Asec.F32.CR.Gen.certified] },
    { F := Asec.asec
      ladder := [prog Asec.ofAsec Asec.F64.P0.Gen.certified]
      ladderNoFma := [prog Asec.ofAsec Asec.F64.P0.Gen.certified]
      work := [prog Asec.ofAsec Asec.F64.P3.Gen.certified]
      workNoFma := [prog Asec.ofAsec Asec.F64.P3.Gen.certified] }]
  inFams := [⟨Asec.asecfIn, Asec.ofAsecfIn Asec.F32.IN.Gen.certified⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Asec.F32.IN.AnyMode.asecfTryInFma]
  tryInsNoFma := [Asec.F32.IN.AnyMode.asecfTryIn]
  dirs32 := [⟨"asecf", .mk Asec.asecR, fun v => 1 ≤ |v| ∧ v ≠ 1, Asec.asecfIn,
    Asec.ofAsecfIn Asec.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd.1 hd.2⟩]

end Mathri.Registry
