/-
**`mathri_cbrtf_cr` with FMA rounds `∛x` in every mode** (`d3Fn_spec`), with no axiom: the kernel is
within `3·2^-40·|∛x|` (`d3_err`), below `2^15` words of `y`; the fast path rounds `y` when its word is
`2^15` words away from the 25-bit grid (`fast_cellE`), and the cold path decides the side of the grid
point exactly (`hard_cellE`). Subnormals, `±0`, `±∞` and NaN go to the program without FMA.
-/
module

public import Mathri.Cbrt.F32.CR.FastD3
public import Mathri.Cbrt.F32.CR.Spec
import Mathri.Cbrt.F32.CR.D3Err
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.F32 (inf32 ninf32)

/-- The range test holds on normal finite `x` only. -/
private theorem d3_range {x : Binary32}
    (h : ((bits32 x &&& 0x7fffffff#32) - 0x800000#32).toNat < (0x7f000000#32).toNat) :
    2 ^ 23 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ Mathri.F32.Fin32 x := by
  have hw := Mathri.F32.bits32_lt x
  have ha : (bits32 x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.ax_toNat x
  rw [BitVec.toNat_sub, ha, show (0x800000#32).toNat = 0x800000 from rfl,
    show (0x7f000000#32).toNat = 0x7f000000 from rfl] at h
  refine ⟨by omega, (Mathri.F32.fin_iff_word x).2 (by omega)⟩

/-- The test of the program on the 28 low bits of `y`'s word. -/
private theorem d3_test (y : Binary64) :
    ((bits64 y + 0x8000#64) &&& 0xfffffff#64).toNat < (0x10000#64).toNat ↔
      ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 < 2 ^ 15 ∨
        2 ^ 28 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 % 2 ^ 28 + 2 ^ 15 := by
  have hw := toNatBits_lt64 y
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (0x8000#64).toNat = 2 ^ 15 from rfl, show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (0x10000#64).toNat = 2 ^ 16 from rfl]
  omega

/-- **The program on finite nonzero inputs.** -/
theorem cbD3F_isRound (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x ≠ 0) : Mathri.F32.IsRound m (cbrt (Mathri.F32.val x)) (cbD3F m x) := by
  unfold cbD3F
  by_cases hr : ((bits32 x &&& 0x7fffffff#32) - 0x800000#32).toNat < (0x7f000000#32).toNat
  · rw [ite_eq_left hr]
    obtain ⟨fy, hy⟩ := d3_err m hx (d3_range hr).1
    obtain ⟨hT1, hT2⟩ := cbrt_range hx h0
    generalize uY m (bits32 x) = y at *
    by_cases ht : ((bits64 y + 0x8000#64) &&& 0xfffffff#64).toNat < (0x10000#64).toNat
    · rw [ite_eq_left ht]
      unfold cbHard
      rcases hard_cellE m (δ := 3 / 2 ^ 40) (W := 2 ^ 15) (by norm_num) (by norm_num) (by norm_num)
        le_rfl hx h0 fy hT1 hT2 hy ((d3_test y).1 ht) with c | e
      · exact c.isRound m
      · exact e.isRound m
    · rw [ite_eq_right ht]
      rw [d3_test] at ht
      exact (fast_cellE (δ := 3 / 2 ^ 40) (W := 2 ^ 15) fy (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) le_rfl (wide_bounds hT1 hT2).1 (wide_bounds hT1 hT2).2 hy (by omega)
        (by omega)).isRound m
  · rw [ite_eq_right hr]; exact cbF_isRound m hx h0

/-- Off the range the program is the one without FMA. -/
private theorem cbD3F_eq (m : Mode) {x : Binary32}
    (h : ¬ ((bits32 x &&& 0x7fffffff#32) - 0x800000#32).toNat < (0x7f000000#32).toNat) :
    cbD3F m x = cbF m x := by
  unfold cbD3F; rw [ite_eq_right h]

/-- **`mathri_cbrtf_cr` with FMA in every mode.** -/
theorem d3Fn_spec (m : Mode) : CbrtSpec32RM m (d3Fn.runM m) := by
  rw [show d3Fn.runM m = cbD3F m from funext (d3Fn_runM m)]
  obtain ⟨i1, i2⟩ := cbF_inf m
  refine ⟨fun x hx hx0 => cbD3F_isRound m hx hx0, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [cbD3F_eq m (by unfold bits32 inf32; decide)]; exact i1
  · rw [cbD3F_eq m (by unfold bits32 ninf32; decide)]; exact i2
  · rw [cbD3F_eq m fun h => ?_]
    · exact cbF_nan m hx
    · have h1 := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (h1.symm.trans (d3_range h).2)
  · rw [cbD3F_eq m fun h => ?_]
    · exact cbF_zero m hx h0
    · exact (Mathri.F32.val_word_sign x hx).2.2.1 (by have := (d3_range h).1; omega) h0

/-- **`mathri_cbrtf_cr` with FMA in round-to-nearest**, as the family promises. -/
theorem d3Fn_cr : CbrtSpec32CR d3Fn.run := by
  have e : d3Fn.run = d3Fn.runM .nearest := funext fun x => (Fn1.runM_nearest _ x).symm
  rw [e]
  exact cr_of_nearest (d3Fn_spec .nearest)

end Mathri.Cbrt.F32
