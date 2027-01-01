/-
What `mathri_digamma_p0a` tries first in the directed modes (`MATHRI_RM_TRYN`): `anyFn`, with FMA and without.
-/
module

public import Mathri.Special.Digamma.Promise
public import Mathri.Special.Digamma.F64.P0A.Gen
public import Mathri.Special.Digamma.F64.AnyMode.Spec
import Mathri.Special.Digamma.F64.AnyMode.Cert

@[expose] public section

namespace Mathri.Special.Digamma.F64.AnyMode.Inst

/-- The entry of the directed modes for the program `c`, with FMA (`b`) or without. -/
def altOf (b : Bool) (c : Certified64) (hc : c.p = 0) (thm : String) : TryModeN where
  F := digamma
  onRun f _ := fun
    | .cr => False
    | .p n => Spec64 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofDigamma c
  alt := anyFn b Data.T
  anyMode m hm := by
    change Spec64 (Kind.runTryN .f64 c.fn (anyFn b Data.T) m) c.p
    have h := c.sound
    rw [hc] at h ⊢
    exact tryN_spec b rowsAny h m hm
  theorem_ := thm

def altP0 : TryModeN := altOf true P0A.Gen.p0 rfl "Mathri.Special.Digamma.F64.AnyMode.Inst.altP0"

def altP0NoFma : TryModeN := altOf false P0A.Gen.p0NoFma rfl "Mathri.Special.Digamma.F64.AnyMode.Inst.altP0NoFma"

end Mathri.Special.Digamma.F64.AnyMode.Inst
