/-
**`cbrtf_cr` rounds `∛x` in every mode**, with no axiom (`cbF_isRound`, `fn_spec`): the kernel is
within `2^-49·|∛x|` (`ker_err`); the fast path rounds `y` when its word is 32 words away from the
25-bit grid (`fast_round`), the cold path decides the side of the grid point exactly
(`hard_round`). `±∞`, NaN and `±0` go through `x + x`.
-/
module

public import Mathri.Cbrt.F32.CR.HardRound
public import Mathri.Cbrt.F32.Ker
public import Mathri.Cbrt.Spec
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Dual
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Cbrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.F32 (inf32 ninf32)

set_option exponentiation.threshold 2000

/-- `|∛x|` for a finite nonzero `x`: between `2^-50` and `2^43`. -/
theorem cbrt_range {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    (2 : ℝ) ^ (-50 : ℤ) ≤ |cbrt (Mathri.F32.val x)| ∧ |cbrt (Mathri.F32.val x)| ≤ 2 ^ 43 := by
  have h3 : |cbrt (Mathri.F32.val x)| ^ 3 = |Mathri.F32.val x| := by rw [← abs_pow, cbrt_pow3]
  have hlo := abs_ge_149 hx h0
  have hhi := Mathri.F32.abs_val_lt x hx
  constructor
  · rw [← pow3_strictMono.le_iff_le]
    show ((2 : ℝ) ^ (-50 : ℤ)) ^ 3 ≤ |cbrt (Mathri.F32.val x)| ^ 3
    rw [h3, ← zpow_natCast, ← zpow_mul]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo
  · rw [← pow3_strictMono.le_iff_le]
    show |cbrt (Mathri.F32.val x)| ^ 3 ≤ ((2 : ℝ) ^ 43) ^ 3
    rw [h3]
    refine hhi.le.trans ?_
    rw [← pow_mul, show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- The test of the program on the 28 low bits of `y`'s word. -/
theorem test_iff (wyn : ℕ) (hw : wyn < 2 ^ 64) :
    ((BitVec.ofNat 64 wyn + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat ↔
      wyn % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨ 2 ^ 28 - 32 ≤ wyn % 2 ^ 63 % 2 ^ 28 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (32#64).toNat = 32 from rfl, show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (64#64).toNat = 64 from rfl]
  omega

/-- **The kernel rounds `∛x`** on every finite nonzero `x`, in every mode. -/
theorem cbKer_isRound (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x ≠ 0) : Mathri.F32.IsRound m (cbrt (Mathri.F32.val x)) (cbKer m x) := by
  obtain ⟨fy, hy⟩ := ker_err m hx h0
  obtain ⟨hT1, hT2⟩ := cbrt_range hx h0
  unfold cbKer
  simp only
  set y := cbY m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extM m x)))
  by_cases ht : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 32#64) &&& 0xfffffff#64).toNat <
      (64#64).toNat
  · rw [ite_eq_left ht]
    exact hard_round m hx h0 fy hT1 hT2 hy ((test_iff _ (toNatBits_lt64 y)).1 ht)
  · rw [ite_eq_right ht]
    rw [test_iff _ (toNatBits_lt64 y)] at ht
    exact fast_round m fy (wide_bounds hT1 hT2).1 (wide_bounds hT1 hT2).2 hy (by omega) (by omega)

/-- `x + x` is a NaN on a NaN. -/
theorem add_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) (m : Mode) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.add x x m) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_add]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

/-- The first test of the program holds on every finite nonzero input. -/
theorem cb_test {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x ≠ 0) :
    ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat := by
  have hw := Mathri.F32.bits32_lt x
  have hfin := (Mathri.F32.fin_iff_word x).1 hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h =>
    h0 ((Mathri.F32.val_word_sign x hx).2.2.2 h)
  have := Mathri.F32.ax_toNat x
  rw [BitVec.toNat_sub, this, show (1#32).toNat = 1 from rfl,
    show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

/-- **`cbrtf` on finite nonzero inputs.** -/
theorem cbF_isRound (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (h0 : Mathri.F32.val x ≠ 0) : Mathri.F32.IsRound m (cbrt (Mathri.F32.val x)) (cbF m x) := by
  unfold cbF
  simp only
  rw [ite_eq_left (cb_test hx h0)]
  exact cbKer_isRound m hx h0

/-- The ends: `±∞`. -/
theorem cbF_inf (m : Mode) : cbF m inf32 = inf32 ∧ cbF m ninf32 = ninf32 := by
  constructor <;>
  · unfold cbF
    simp +decide only [Mathri.F32.inf32, Mathri.F32.ninf32, ite_false]
    cases m <;> decide

/-- The first test of the program fails on a NaN. -/
theorem cb_test_nan {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ¬ ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 1#32).toNat <
      (0x7f7fffff#32).toNat := by
  have hn := Mathri.F32.nan_ax hx
  have := Mathri.F32.ax_toNat x
  rw [BitVec.toNat_sub, this, show (1#32).toNat = 1 from rfl,
    show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  rw [this, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
  omega

/-- NaN. -/
theorem cbF_nan (m : Mode) {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (cbF m x) = true := by
  unfold cbF
  simp only
  rw [ite_eq_right (cb_test_nan hx)]
  exact add_nan hx m

/-- `±0`. -/
theorem cbF_zero (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x) (h0 : Mathri.F32.val x = 0) :
    cbF m x = x := by
  have hw := Mathri.F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra hc; exact (Mathri.F32.val_word_sign x hx).2.2.1 hc h0
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold cbF
    simp +decide only [ite_false]
    cases m <;> decide

/-- **`mathri_cbrtf_cr` in every mode.** -/
theorem fn_spec (m : Mode) : CbrtSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = cbF m from funext (fn_runM m)]
  obtain ⟨i1, i2⟩ := cbF_inf m
  exact ⟨fun x hx hx0 => cbF_isRound m hx hx0, i1, i2,
    fun x hx => cbF_nan m hx, fun x hx h0 => cbF_zero m hx h0⟩

/-- The promise in the mode `.nearest` is the family's correct rounding. -/
theorem cr_of_nearest {f : Binary32 → Binary32} (h : CbrtSpec32RM .nearest f) : CbrtSpec32CR f := by
  refine ⟨fun x hx => ?_, h.2⟩
  by_cases h0 : Mathri.F32.val x = 0
  · rw [h.2.2.2.2 x hx h0, h0, show cbrt 0 = 0 from cbrt_zero,
      Model.roundAt_of_genericFormat Mathri.F32.fmt ((Mathri.F32.onGrid_iff _).2
        ⟨0, 0, by norm_num, by norm_num, by norm_num⟩)]
    exact ⟨hx, rfl⟩
  · have hM : |cbrt (Mathri.F32.val x)| ≤ Mathri.F32.maxR := by
      refine (cbrt_range hx h0).2.trans ?_
      rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]; norm_num
    exact Mathri.F32.rn_of_isRound_nearest hM (h.1 x hx h0)

/-- **`mathri_cbrtf_cr` in round-to-nearest**, as the family promises. -/
theorem fn_cr : CbrtSpec32CR fn.run := by
  have e : fn.run = fn.runM .nearest := funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  exact cr_of_nearest (fn_spec .nearest)

end Mathri.Cbrt.F32
