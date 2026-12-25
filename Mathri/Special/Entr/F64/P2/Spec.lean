/-
**The binary64 `entr` is within 4 ulp** (`entr_spec`), as the binary64 `xlogy`, whose logarithm and
signed product it runs, at `(-x, x)`.
-/
module

public import Mathri.Special.Entr.F64.P2.Fn
public import Mathri.Special.Xlogy.F64.P2.Spec
import Mathri.F64.Sign
import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Entr.F64

open Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog FloatLib.Floats

/-- **The binary64 `entr`**, around a binary64 `log` within one ulp. -/
theorem entr_spec (nm sfx : String) {l : IR.Fn1D} (h : Log.LogSpec64 l.run 0) (name : String) :
    EntrSpec64 (entrFn sfx (Xlogy.F64.lnIR nm l.body) name).run 2 := by
  rw [show (entrFn sfx (Xlogy.F64.lnIR nm l.body) name).run =
    shell (fun x => sprod (-x) ((Xlogy.F64.lnIR nm l.body).eval (.cons x .nil))) from
      funext fun x => entrFn_run sfx _ name x]
  refine ⟨fun x fx hx => ?_, shell_ends _⟩
  unfold shell
  rw [ite_eq_left (decide_eq_true ((main_iff' x).2 ⟨fx, hx⟩))]
  obtain ⟨f, e⟩ := Xlogy.F64.isLog nm h x fx hx
  have := sprod_spec (neg_fin fx) f (by rw [val_neg fx]; linarith only [hx]) e
  rwa [val_neg fx, neg_mul] at this

end Mathri.Special.Entr.F64
