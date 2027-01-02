/-
The `cathetusf` and `cathetus` families (docs/cathetus.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Cathetus.Promise
public import Mathri.Special.Cathetus.F32.CR.Gen
public import Mathri.Special.Cathetus.F32.IN.Gen
public import Mathri.Special.Cathetus.F64.P0.Gen
public import Mathri.Special.Cathetus.F64.AnyMode
public import Mathri.Special.Cathetus.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_cathetusf_*`: one program, without FMA. -/
def cathetusf : Fam where
  F := Cathetus.cathetusf
  ladder := [prog Cathetus.ofCathetusfCR Cathetus.F32.CR.Gen.cr]
  ladderNoFma := [prog Cathetus.ofCathetusfCR Cathetus.F32.CR.Gen.cr]

/-- `mathri_cathetus_*`. -/
def cathetus : Fam where
  F := Cathetus.cathetus
  ladder := [prog Cathetus.ofCathetus Cathetus.F64.P0.Gen.p0]
  ladderNoFma := [prog Cathetus.ofCathetus Cathetus.F64.P0.Gen.p0NoFma]

def cathetusEntries : Entries where
  fams := [cathetusf, cathetus]
  inFams := [⟨Cathetus.cathetusfIn, Cathetus.ofCathetusfIn Cathetus.F32.IN.Gen.cathetusf_in⟩]
  -- what `mathri_cathetus_p0` runs outside round-to-nearest, with FMA
  tryModes := [Cathetus.F64.AnyMode.alt]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryInsNoFma := [Cathetus.F32.IN.AnyMode.cathetusfTryIn]
  altInsFma := [("cathetusf_in", .both [1, 4, 8, 16])]
  dirs32Of2 := [
    ⟨"cathetusf", .mk Cathetus.cath, fun x y => |y| ≤ |x|, Cathetus.cathetusfIn,
      Cathetus.ofCathetusfIn Cathetus.F32.IN.Gen.cathetusf_in,
      fun _ h x y hx hy hd => by rw [Erased.out_mk]; exact h.1 x y hx hy hd⟩]

end Mathri.Registry
