/-
The binary64 complex powers with a complex exponent keep the promise `CpowSpec64` within
`32·(1 + κ)` ulp of the modulus (`core_spec`).
-/
module

public import Mathri.Complex.Pow.F64.Core
import Mathri.Complex.Pow.F64.Main
import Mathri.Complex.Pow.F64.Ends

@[expose] public section

namespace Mathri.Complex.Pow.F64

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (off CLogSpec64 isNegZero64 clogV)

theorem core_spec (name sp : String) (powr : Bool) {lg ex : Fn2DI}
    (hl : CLogSpec64 false 1 lg.run 3) (he : Exp.CexpSpec64 ex.run 3) :
    CpowSpec64 powr (coreFn name false powr sp lg ex).run 5 := by
  refine ⟨fun x y c d hx hy hc hd hz hκ => ?_, core_zero, core_ends⟩
  by_cases h0 : NzW c d
  · exact core_near hl he ⟨hx, hy, hz⟩ ⟨hc, hd⟩ h0 (w := c64 (c, d))
      (by rw [show (c64 (c, d)).re = val c from rfl, sub_self, abs_zero]; positivity)
      (by rw [show (c64 (c, d)).im = val d from rfl, sub_self, abs_zero]; positivity)
      (fun h => Bool.noConfusion h) hκ
  · -- the exact result is 1
    have h1 : val c = 0 := by by_contra h; exact h0 (.inl h)
    have h2 : val d = 0 := by by_contra h; exact h0 (.inr h)
    have hz' : val x ≠ 0 ∨ val y ≠ 0 := by simpa [off] using hz
    have hr := core_zero (powr := powr) (name := name) (sp := sp) (lg := lg) (ex := ex)
      (one := false) x y c d hc hd h1 h2
    rw [ite_eq_right (fun h => h.2 ⟨hx, hy, hz'⟩)] at hr
    have w0 : c64 (c, d) = 0 := Complex.ext h1 h2
    have hv : powV false (val x) (val y) (isNegZero64 y) (c64 (c, d)) = 1 := by
      unfold powV; rw [w0, zero_mul, Complex.exp_zero]
    have hk := powK_nonneg false (val x) (val y) (isNegZero64 y) (c64 (c, d))
    rw [hr, hv]
    exact nclose_one (by positivity)

end Mathri.Complex.Pow.F64
