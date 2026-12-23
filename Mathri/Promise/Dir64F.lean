/-
The directed roundings of a binary64 family of two arguments whose interval version may fail
(`InFamily.mayFail`: `pow_in`, `powr_in`), as `Mathri.Dir64Of2` for one that cannot and
`Mathri.Dir64N` for `pown`: its promise implies a strict enclosure of `F x y` on the finite inputs
of `dom` where a run does not fail. A failing run stops in `mathri_fail` (c/internal.h) and returns
nothing.
-/
module

public import Mathri.Promise
public import Mathri.IR.IntervalFails

@[expose] public section

namespace Mathri

open FloatLib.Floats

/-- The directed roundings of a binary64 family of two arguments from an interval version that may
fail. -/
structure Dir64Of2F where
  func : String
  F : Erased (ℝ → ℝ → ℝ)
  dom : ℝ → ℝ → Prop
  inF : InFamily IR.Fn2DI
  impl : InImpl inF
  strict : ∀ f, inF.promise f → ∀ x y : Binary64, F64.Fin64 x → F64.Fin64 y →
    dom (F64.val x) (F64.val y) → f.fails x y = false →
    F64.EnclX (f.run x y).1 (f.run x y).2 (F.out (F64.val x) (F64.val y))

namespace Dir64Of2F

/-- **The directed roundings** of a function of two arguments, on a run that does not fail
(`Dir64.isRound`). -/
theorem isRound (d : Dir64Of2F) {m : IR.Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x y : Binary64} (hx : F64.Fin64 x) (hy : F64.Fin64 y) (hd : d.dom (F64.val x) (F64.val y))
    (hf : d.impl.fn.fails x y = false) (h0 : d.F.out (F64.val x) (F64.val y) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) (F64.val y))
      (F64.sel m (d.impl.fn.run x y).1 (d.impl.fn.run x y).2) :=
  F64.sel_spec hm (d.strict _ d.impl.sound x y hx hy hd hf) h0

/-- The same for the FMA-free variant of the interval version. -/
theorem isRound_nf (d : Dir64Of2F) {v : InNf d.inF} (_ : d.impl.nf = some v) {m : IR.Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x y : Binary64} (hx : F64.Fin64 x)
    (hy : F64.Fin64 y) (hd : d.dom (F64.val x) (F64.val y)) (hf : v.fn.fails x y = false)
    (h0 : d.F.out (F64.val x) (F64.val y) ≠ 0) :
    F64.IsRound m (d.F.out (F64.val x) (F64.val y)) (F64.sel m (v.fn.run x y).1 (v.fn.run x y).2) :=
  F64.sel_spec hm (d.strict _ v.sound x y hx hy hd hf) h0

/-- **The inexact flag**: on a finite input of the domain and a run that does not fail, the ends of
a program that keeps the interval promise are equal exactly when the result is a binary64 value
(`Mathri.F64.enclX_eq_iff`). -/
theorem exact_iff (d : Dir64Of2F) {f : IR.Fn2DI} (hf : d.inF.promise f) {x y : Binary64}
    (hx : F64.Fin64 x) (hy : F64.Fin64 y) (hd : d.dom (F64.val x) (F64.val y))
    (hnf : f.fails x y = false) :
    (f.run x y).1 = (f.run x y).2 ↔
      ∃ z : Binary64, F64.Fin64 z ∧ F64.val z = d.F.out (F64.val x) (F64.val y) :=
  F64.enclX_eq_iff (d.strict f hf x y hx hy hd hnf)

end Dir64Of2F

end Mathri
