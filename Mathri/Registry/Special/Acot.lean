/-
`acotf` and `acot`: one program each, without FMA, and `acotf_in`, from which `acotf_cr` takes the
directed rounding modes.
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Acot.Promise
public import Mathri.Special.Acot.F32.CR.Gen
public import Mathri.Special.Acot.F32.IN.Gen
public import Mathri.Special.Acot.F64.P0.Gen
public import Mathri.Special.Acot.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- The registrations of `acotf` and `acot`. -/
def acotEntries : Entries where
  fams := [
    { F := Acot.acotf
      ladder := [prog Acot.ofAcotfCR Acot.F32.CR.Gen.cr]
      ladderNoFma := [prog Acot.ofAcotfCR Acot.F32.CR.Gen.cr] },
    { F := Acot.acot
      ladder := [prog Acot.ofAcot Acot.F64.P0.Gen.certified]
      ladderNoFma := [prog Acot.ofAcot Acot.F64.P0.Gen.certified] }]
  inFams := [⟨Acot.acotfIn, Acot.ofAcotfIn Acot.F32.IN.Gen.certified⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryIns := [Acot.F32.IN.AnyMode.acotfTryInFma]
  tryInsNoFma := [Acot.F32.IN.AnyMode.acotfTryIn]
  dirs32 := [⟨"acotf", .mk Acot.acotR, fun v => v ≠ 0, Acot.acotfIn,
    Acot.ofAcotfIn Acot.F32.IN.Gen.certified,
    fun _ h x hx hd => by rw [Erased.out_mk]; exact h.1 x hx hd⟩]

end Mathri.Registry
