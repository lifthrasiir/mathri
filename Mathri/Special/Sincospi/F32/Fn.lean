/-
The binary32 `sincospif` without FMA: a `sinpif` and a `cospif` on the whole range, one after the other.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Sincospi

open Mathri.IR FloatLib.Floats

/-- The two whole programs, one after the other. -/
def bothFn (sinS cosS : Fn1) (sname cname name : String) : Fn1I :=
  ⟨name, .tcons (.call (ps := [.f32]) sname .hot sinS.body (.tcons (v# 0) .tnil) (params := ["x"]))
    (.tcons (.call (ps := [.f32]) cname .hot cosS.body (.tcons (v# 0) .tnil) (params := ["x"])) .tnil)⟩

theorem bothFn_run (sinS cosS : Fn1) (sname cname name : String) (x : Binary32) :
    (bothFn sinS cosS sname cname name).run x = (sinS.run x, cosS.run x) := rfl

end Mathri.Special.Sincospi
