/-
The modes other than round-to-nearest of `erf_cr` and `erfc_cr` with FMA (docs/erf.md): `rowRn`, as
`Mathri.IR.Fn1D.fastRn`, whose call the SPMD versions run on all lanes at once.
-/
module

public import Mathri.IR.Cold

@[expose] public section

namespace Mathri.Erf

open Mathri.IR FloatLib.Floats

section

variable {Γ : List Ty}

/-- The program `g` as a function `dir`, on `x`, not a cold one: the SPMD versions run `g` itself on
all lanes, where a cold call runs the scalar function lane by lane. -/
def dirCall (g : Fn1D) (dir : String) (x : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["x"]) dir .dontCare g.body (.tcons x .tnil)

end

/-- `fast` in round-to-nearest-even; in the other modes `g`, called as `dir`. As `Fn1D.fastRn`, but
for the SPMD versions, whose lanes all take the call: a cold one would cost them `L` scalar runs. -/
def rowRn (name dir : String) (fast : Exp [.f64] .f64) (g : Fn1D) : Fn1D :=
  ⟨name, .ite (.expect .isRn true) fast (dirCall g dir (v# 0))⟩

theorem rowRn_run (name dir : String) (fast : Exp [.f64] .f64) (g : Fn1D) (x : Binary64) :
    (rowRn name dir fast g).run x = fast.eval (.cons x .nil) := rfl

theorem rowRn_runM (name dir : String) {m : Mode} (hm : m ≠ .nearest) (fast : Exp [.f64] .f64)
    (g : Fn1D) (x : Binary64) : (rowRn name dir fast g).runM m x = g.runM m x := by
  simp only [Fn1D.runM, rowRn, dirCall, Exp.evalM, hm, decide_false]; rfl

end Mathri.Erf
