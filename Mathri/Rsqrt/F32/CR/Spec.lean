/-
**`rsqrtf_cr` rounds `1/√x` in every mode**, with no axiom (`rsF_isRound`, `fn_spec`): the kernel
is within `2^-49·(1/√x)` (`ker_err`); the fast path rounds `y` when its word is 32 words away from
the 25-bit grid (`Mathri.Cbrt.F32.fast_round`), the cold path decides the side of the grid point
exactly (`hard_round`). `±0`, `+∞` and the inputs that give NaN are constants.
-/
module

public import Mathri.Rsqrt.F32.CR.HardRound
public import Mathri.Rsqrt.F32.Shell
public import Mathri.Rsqrt.F32.CR.Ker
public import Mathri.Cbrt.F32.CR.Round
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Dual
import Mathri.F32.Bits

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Cbrt.F32 (fast_round)

set_option exponentiation.threshold 2000

/-- `1/√x` for a finite `x > 0`: between `2^-64` and `2^75`. -/
theorem rsqrt_range {x : Binary32} (hx : Mathri.F32.Fin32 x) (hpos : 0 < Mathri.F32.val x) :
    (2 : ℝ) ^ (-100 : ℤ) ≤ |rsqrtR (Mathri.F32.val x)| ∧ |rsqrtR (Mathri.F32.val x)| ≤ 2 ^ 100 := by
  set v := Mathri.F32.val x
  have hlo : (1 : ℝ) / 2 ^ 150 ≤ v := by
    have := Mathri.Cbrt.F32.abs_ge_149 hx hpos.ne'
    rw [abs_of_pos hpos] at this
    norm_num at this ⊢; linarith only [this]
  have hhi : v ≤ 2 ^ 128 := by
    have := Mathri.F32.abs_val_lt x hx
    rw [abs_of_pos hpos] at this
    norm_num at this ⊢; exact this.le
  have ha : 0 < Real.sqrt v := Real.sqrt_pos.2 hpos
  have ha1 : (1 : ℝ) / 2 ^ 75 ≤ Real.sqrt v := by
    rw [Real.le_sqrt (by positivity) hpos.le]; norm_num at hlo ⊢; linarith only [hlo]
  have ha2 : Real.sqrt v ≤ 2 ^ 64 := by
    rw [Real.sqrt_le_left (by positivity)]; norm_num at hhi ⊢; linarith only [hhi]
  unfold rsqrtR
  rw [abs_of_pos (inv_pos.2 ha)]
  constructor
  · have := inv_anti₀ (by positivity) ha2
    refine le_trans ?_ this; norm_num
  · have := inv_anti₀ (by positivity) ha1
    refine this.trans ?_; norm_num

/-- The test of the program on the 28 low bits of `y`'s word. -/
theorem test_iff (wyn : ℕ) (hw : wyn < 2 ^ 64) :
    ((BitVec.ofNat 64 wyn + 32#64) &&& 0xfffffff#64).toNat < (64#64).toNat ↔
      wyn % 2 ^ 63 % 2 ^ 28 ≤ 31 ∨ 2 ^ 28 - 32 ≤ wyn % 2 ^ 63 % 2 ^ 28 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (32#64).toNat = 32 from rfl, show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show (64#64).toNat = 64 from rfl]
  omega

/-- **The kernel rounds `1/√x`** on every finite `x > 0`, in every mode. -/
theorem rsKer_isRound (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (hpos : 0 < Mathri.F32.val x) :
    Mathri.F32.IsRound m (rsqrtR (Mathri.F32.val x)) (rsKer m x) := by
  obtain ⟨fy, hy⟩ := ker_err m hx hpos
  obtain ⟨hT1, hT2⟩ := rsqrt_range hx hpos
  have hT0 : 0 ≤ rsqrtR (Mathri.F32.val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
  have hy' : |val (rsY m (extM m x)) - rsqrtR (Mathri.F32.val x)| ≤
      1 / 2 ^ 49 * |rsqrtR (Mathri.F32.val x)| := by rw [abs_of_nonneg hT0]; exact hy
  unfold rsKer
  simp only
  set y := rsY m (extM m x)
  by_cases ht : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + 32#64) &&& 0xfffffff#64).toNat <
      (64#64).toNat
  · rw [ite_eq_left ht]
    exact hard_round m hx hpos fy hT1 hT2 hy' ((test_iff _ (toNatBits_lt64 y)).1 ht)
  · rw [ite_eq_right ht]
    rw [test_iff _ (toNatBits_lt64 y)] at ht
    exact fast_round m fy hT1 hT2 hy' (by omega) (by omega)

/-- **`rsqrtf` on finite positive inputs.** -/
theorem rsF_isRound (m : Mode) {x : Binary32} (hx : Mathri.F32.Fin32 x)
    (hpos : 0 < Mathri.F32.val x) :
    Mathri.F32.IsRound m (rsqrtR (Mathri.F32.val x)) (rsF m x) := by
  have hw := Mathri.F32.bits32_lt x
  obtain ⟨-, h2, -, h4⟩ := Mathri.F32.val_word_sign x hx
  have hfw := (Mathri.F32.fin_iff_word x).1 hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h; linarith only [h2 (not_lt.1 h), hpos]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := by
    intro h; linarith only [h4 h, hpos]
  have hc := (test_pos _ hw).2 ⟨by omega, by omega⟩
  unfold rsF
  rw [ite_eq_left hc]
  exact rsKer_isRound m hx hpos

/-- The ends. -/
theorem rsF_ends (m : Mode) : RsqrtEnds32 (rsF m) := rsShellF_ends (rsKer m)

/-- **`mathri_rsqrtf_cr` in every mode.** -/
theorem fn_spec (m : Mode) : RsqrtSpec32RM m (fn.runM m) := by
  rw [show fn.runM m = rsF m from funext (fn_runM m)]
  exact ⟨fun x hx hpos => rsF_isRound m hx hpos, rsF_ends m⟩

/-- **`mathri_rsqrtf_cr` in round-to-nearest**, as the family promises. -/
theorem fn_cr : RsqrtSpec32CR fn.run := by
  have e : fn.run = fn.runM .nearest := funext fun x => (Mathri.IR.Fn1.runM_nearest _ x).symm
  rw [e]
  have h := fn_spec .nearest
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hM : |rsqrtR (Mathri.F32.val x)| ≤ Mathri.F32.maxR := by
    refine (rsqrt_range hx hpos).2.trans ?_
    rw [Mathri.F32.maxR, Mathri.F32.posMax_eq]; norm_num
  exact Mathri.F32.rn_of_isRound_nearest hM (h.1 x hx hpos)

end Mathri.Rsqrt.F32
