/-
`cos` without FMA in every rounding mode: the programs of `Mathri.Sin.F64.AnyMode.NoFma.Fn` at the row `i + 64`.
`anNfF` is faithful in the directed modes (`anNfCos_spec`).
-/
module

public import Mathri.Sin.F64.AnyMode.NoFma.Spec
public import Mathri.Cos.F64.AnyMode.NoFma.In
public import Mathri.Cos.F64.AnyMode.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem anNfCos_near {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    NearDD (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 64#32 x).1 (anNfHL T.ws m 64#32 x).2
      (Real.cos (val x)) (384 / 2 ^ 69) (336 / 2 ^ 69) := by
  have e : Real.sin (val x + (64#32).toNat * Real.pi / 128) = Real.cos (val x) := by
    rw [show val x + (64#32).toNat * Real.pi / 128 = val x + Real.pi / 2 by
      rw [show (64#32).toNat = 64 from rfl]; push_cast; ring, Real.sin_add_pi_div_two]
  have := anNfHL_near hok hcr m 64#32 hx hlo (by
    rw [e]; exact d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  rwa [e] at this

/-- **`cos` in the directed modes without FMA**, faithful. -/
theorem anNfCos_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x) :
    Fin64 (anNfF T.ws true m x) ∧
      |val (anNfF T.ws true m x) - Real.cos (val x)| ≤ ulp (Real.cos (val x)) := by
  have e : anNfF T.ws true m x = if alt64Cond wAnLo x then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
      else fixDD m (anNfHL T.ws m 64#32 x).1 (anNfHL T.ws m 64#32 x).2 := rfl
  rw [e]
  split_ifs with h
  · exact cos_tiny_ulp ((anLo_cond hx).1 h)
  · exact (anNfCos_near hok hcr m hx ((anLo_cond hx).2 h)).faithful (by norm_num) hm

/-- **`cos` in the directed modes without FMA**, rounded or NaN, everywhere but at `±0`: one step below `1`
under `2^-27`. -/
theorem anNfCosCR_spec {T : D1Tab} (hok : T.ok = true)
    (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond 1#64 x) :
    (if alt64Cond wAnLo x then oneStepM m false
      else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 64#32 x).1 (anNfHL T.ws m 64#32 x).2) =
        ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (Real.cos (val x))
        (if alt64Cond wAnLo x then oneStepM m false
          else zivDDN m (ExecFloat.Binary.ofNatBits wAnE) (anNfHL T.ws m 64#32 x).1
            (anNfHL T.ws m 64#32 x).2) := by
  split_ifs with h
  swap
  · exact zivDDN_spec m (anNfCos_near hok hcr m hx ((anLo_cond hx).2 h))
  refine .inr (oneStepM_isRound hm ?_ ?_)
  all_goals
    have hlt := (anLo_cond hx).1 h
    have hx0 : val x ≠ 0 := by
      refine (val_word_sign x hx).2.2.1 ?_
      unfold alt64Cond at hl
      rw [word64_abs_toNat, show (1#64).toNat = 1 from rfl] at hl
      omega
    have h1 := abs_le.1 (hlt.le.trans (by norm_num : (1 : ℝ) / 2 ^ 27 ≤ 1))
    have hπ := Real.pi_gt_three
    have lt1 : Real.cos (val x) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun e => hx0 ?_
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith only [h1.1, hπ])
        (by linarith only [h1.2, hπ])).1 e
  · rw [ite_eq_right Bool.false_ne_true]
    exact mul_pos_of_neg_of_neg (by linarith only [lt1]) (by norm_num)
  · have low := Real.one_sub_sq_div_two_le_cos (x := val x)
    have h2 := mul_le_mul hlt.le hlt.le (abs_nonneg (val x)) (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 27)
    rw [abs_mul_abs_self] at h2
    rw [abs_of_neg (by linarith only [lt1])]
    linarith only [low, h2]

end Mathri.Cos
