/-
What `mathri_trigamma_p0` tries first in the directed modes (`MATHRI_RM_TRY`): `anyFn`, which has no FMA.
-/
module

public import Mathri.Special.Trigamma.Promise64
public import Mathri.Special.Trigamma.F64.P0.Gen
public import Mathri.Special.Trigamma.F64.AnyMode.Spec
import Mathri.Special.Trigamma.F64.AnyMode.Cert

@[expose] public section

namespace Mathri.Special.Trigamma.F64.AnyMode.Inst

/-- The entry of the directed modes for the program `c`. -/
def altOf (c : CertifiedTrigamma) (hc : c.p = 0) (thm : String) : TryMode where
  F := trigamma
  onRun f _ := fun
    | .cr => False
    | .p n => TrigammaSpec64 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofTrigamma c
  alt := anyFn Data.T
  anyMode m hm := by
    change TrigammaSpec64 (Kind.runTry .f64 c.fn (anyFn Data.T) m) c.p
    have h := c.sound
    rw [hc] at h ⊢
    exact try_spec rowsAny h m hm
  theorem_ := thm

def altP0 : TryMode := altOf P0.Gen.p0 rfl "Mathri.Special.Trigamma.F64.AnyMode.Inst.altP0"

end Mathri.Special.Trigamma.F64.AnyMode.Inst
