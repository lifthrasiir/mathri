/-
`mathri_log10p1_cr` with FMA in the directed modes (`Mathri.AltDir64`): `Mathri.Log1p.AnyMode.crAllFn`, printed as
`mathri_log10p1_cr_any`, for `|x|` from `2^-1020` on, where no result is subnormal.
-/
module

public import Mathri.Log1p.F64.AnyMode.CrAll
public import Mathri.Log10p1.F64.AnyMode.Inst
public import Mathri.Log10p1.F64.AnyMode.NoFma.Inst
import Mathri.Log1p.F64.AnyMode.NoFma.Run

@[expose] public section

namespace Mathri.Log10p1.F64.AnyMode.CrInst

open Mathri.Log10p1.F64.AnyMode.Inst (args ok)
open Mathri.Log10p1.F64.AnyMode.NoFma.Inst (A hA hB)
open Mathri.Log1p.AnyMode Mathri.Log1p.AnyMode.NoFma Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `mathri_log10p1_cr` in the directed modes, `2^-1020 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "log10p1"
  F := .mk (Log10p1.l10p1)
  alt := crAllFn (args true) A "mathri_log10p1_cr_any"
  lo := 0x0030000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hlo _ => by
    rw [Erased.out_mk]
    have h := crAllFn_spec (ok true) rfl hA m hm "mathri_log10p1_cr_any" hx (fun t => by
      have h1 := tiny_le hx t
      exact tinyCr_b hA rfl m hx h1 (hB.sub rfl x hx h1 hlo) _)
    change _ ∨ IsRound m (Real.logb 10 (1 + val x)) _
    unfold Real.logb
    exact h
  theorem_ := "Mathri.Log10p1.F64.AnyMode.CrInst.altDir"

end Mathri.Log10p1.F64.AnyMode.CrInst
