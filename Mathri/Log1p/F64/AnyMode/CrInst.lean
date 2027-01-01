/-
`mathri_log1p_cr` with FMA in the directed modes (`Mathri.AltDir64`): `Mathri.Log1p.AnyMode.crAllFn`, printed as
`mathri_log1p_cr_any`, for `|x|` from `2^-1021` on, where no result is subnormal.
-/
module

public import Mathri.Log1p.F64.AnyMode.CrAll
public import Mathri.Log1p.F64.AnyMode.Inst
public import Mathri.Log1p.F64.AnyMode.NoFma.Inst
public import Mathri.Log1p.F64.AnyMode.CrSpmd
import Mathri.Log1p.F64.AnyMode.NoFma.Run

@[expose] public section

namespace Mathri.Log1p.F64.AnyMode.CrInst

open Mathri.Log1p.F64.AnyMode.Inst (args ok)
open Mathri.Log1p.F64.AnyMode.NoFma.Inst (A hA)
open Mathri.Log1p.AnyMode Mathri.Log1p.AnyMode.NoFma Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- NaN or `log(1 + x)` rounded in the mode. -/
private theorem crAll_ok (m : IR.Mode) (hm : m = .down ∨ m = .up ∨ m = .towardZero) (x : Binary64) (hx : Fin64 x)
    (hlo : ¬ alt64Cond 0x0020000000000000#64 x) :
    (crAllFn (args true) A "mathri_log1p_cr_any").runM m x = altNaN64 ∨
      IsRound m (Real.log (1 + val x)) ((crAllFn (args true) A "mathri_log1p_cr_any").runM m x) := by
    have h := crAllFn_spec (ok true) rfl hA m hm "mathri_log1p_cr_any" hx (fun t => by
      refine .inr ?_
      have h1 := tiny_le hx t
      have low : (2 : ℝ) ^ (-1021 : ℤ) ≤ |val x| := by
        have := le_abs_of_ax hx (T := 2) (by norm_num) (by norm_num) (show 2 * 2 ^ 52 ≤
          ExecFloat.Binary.toNatBits x % 2 ^ 63 by
          have := hlo
          unfold alt64Cond at this
          rw [ax_toNat] at this
          exact not_lt.1 this)
        rwa [show (((2 : ℕ) : ℤ) - 1023) = -1021 by norm_num] at this
      rw [div_one]
      exact tinyCr_e rfl m hm hx h1 low _)
    simp only [div_one] at h
    exact h

/-- `mathri_log1p_cr` in the directed modes, `2^-1021 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "log1p"
  F := .mk (fun v => Real.log (1 + v))
  alt := crAllFn (args true) A "mathri_log1p_cr_any"
  lo := 0x0020000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hlo _ => by rw [Erased.out_mk]; exact crAll_ok m hm x hx hlo
  spmd := some ⟨crAllSFn (args true) A "mathri_log1p_cr_any", fun m hm x hx hlo _ => by
    rw [Erased.out_mk, crAllSFn_runM _ rfl]; exact crAll_ok m hm x hx hlo⟩
  theorem_ := "Mathri.Log1p.F64.AnyMode.CrInst.altDir"

end Mathri.Log1p.F64.AnyMode.CrInst
