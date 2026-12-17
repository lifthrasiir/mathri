/-
**The binary64 `log2p1_p0` is faithful** (`lp0F_faithful`), with no axiom, with FMA or without, on
the kernel data of the binary64 `log2` (`Mathri.Log2.L64Inst`, `l64PolyOK7`): the shell
(`Mathri.Log2p1.lpShell64_ends`, `lpShell64_dom`) around the arms of `Mathri.Log2p1.F64.P0.Err`.
-/
module

public import Mathri.Log2p1.F64.P0.Fn
public import Mathri.Log2.F64.Kernel
import Mathri.Log2p1.F64.P0.Main
import Mathri.Log2p1.F64.Consts
import Mathri.Log2.F64.P0.Kernel
import Mathri.Log2.F64.P0.NoFma.Kernel
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem wa_40 : wordAbs 0x3d70000000000000 = 1 / 2 ^ 40 := by unfold wordAbs; norm_num
private theorem wa_56 : wordAbs 0x3c70000000000000 = 1 / 2 ^ 56 := by unfold wordAbs; norm_num

/-- **`log2p1_p0` is faithful**, with no axiom. -/
theorem lp0F_faithful (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    Log2p1Spec64 (lp0F nf W) 0 := by
  have hB : L64BodyOK (lp0Body nf W) (1 / 2 ^ 55) (1 / 256) := by
    cases nf
    · exact l64pBody_ok hI hP
    · exact l64nBody_ok hI hP
  have hz : ∀ x, Fin64 x → val x = 0 → lp0Tiny nf x = x := by
    intro x hx h0
    have := sp64_zero hx h0
    unfold lp0Tiny
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [sp64_absW]; omega))]
    exact zero_mulK hx h0
  refine ⟨fun x hx h1 h0 => ?_, lpShell64_ends (by norm_num) (by norm_num) hz⟩
  rw [zpow_zero, one_mul]
  refine lpShell64_dom
    (Q := fun x y => Fin64 y ∧ |val y - log2p1R (val x)| ≤ ulp (log2p1R (val x)))
    (by norm_num) (by norm_num) (fun x hx _ h0 hs => ?_) (fun x hx h1 hs => ?_) hx h1 h0
  · unfold lp0Tiny
    rw [sp64_absW]
    have k1 := (word_cmp hx (by norm_num)).1 hs
    rw [wa_40] at k1
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have := (word_cmp hx (by norm_num)).1 ht
      rw [wa_56] at this
      exact tiny_spec hx this.le
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
      have k0 := word_ge hx (by norm_num) ht
      rw [wa_56] at k0
      exact small_spec nf hx k0 k1
  · have k0 := word_ge hx (c := 0x3d70000000000000) (by norm_num) (by omega)
    rw [wa_40] at k0
    exact main_spec nf hB hI.tab hx h1 k0 (by omega)

end Mathri.Log2p1
