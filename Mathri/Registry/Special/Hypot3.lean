/-
The `hypot3f` and `hypot3` families (docs/hypot3.md).
-/
module

public import Mathri.Registry.Base
public import Mathri.Special.Hypot3.Promise
public import Mathri.Special.Hypot3.F32.CR.Gen
public import Mathri.Special.Hypot3.F32.IN.Gen
public import Mathri.Special.Hypot3.F64.P0.Gen
public import Mathri.Special.Hypot3.F32.IN.AnyMode

@[expose] public section

namespace Mathri.Registry

open Mathri.Special

/-- `mathri_hypot3f_*`: one program, without FMA. -/
def hypot3f : Fam where
  F := Hypot3.hypot3f
  ladder := [prog Hypot3.ofHypot3fCR Hypot3.F32.CR.Gen.cr]
  ladderNoFma := [prog Hypot3.ofHypot3fCR Hypot3.F32.CR.Gen.cr]

/-- `mathri_hypot3_*`. -/
def hypot3 : Fam where
  F := Hypot3.hypot3
  ladder := [prog Hypot3.ofHypot3 Hypot3.F64.P0.Gen.p0]
  ladderNoFma := [prog Hypot3.ofHypot3 Hypot3.F64.P0.Gen.p0NoFma]

def hypot3Entries : Entries where
  fams := [hypot3f, hypot3]
  inFams := [⟨Hypot3.hypot3fIn, Hypot3.ofHypot3fIn Hypot3.F32.IN.Gen.hypot3f_in⟩]
  -- what the interval versions try in the caller's mode outside round-to-nearest
  tryInsNoFma := [Hypot3.F32.IN.AnyMode.hypot3fTryIn]
  altInsFma := [("hypot3f_in", .both [1, 4, 8, 16])]
  dirs32Of3 := [
    ⟨"hypot3f", .mk Hypot3.norm3, fun _ _ _ => True, Hypot3.hypot3fIn,
      Hypot3.ofHypot3fIn Hypot3.F32.IN.Gen.hypot3f_in,
      fun _ h x y z hx hy hz _ => by rw [Erased.out_mk]; exact h.1 x y z hx hy hz⟩]

end Mathri.Registry
