/-
`mathri_exp2m1f_p0` (`Mathri.Exp2m1.p0Fn`) is faithful in every rounding mode (`p0Fn_spec`): the
kernel is within `2^-47·|2^x - 1|` of `2^x - 1` (`Mathri.Exp2m1.tinyM_spec`, `mainM_spec`, exact at
the integers up to `53`), and rounding it on the words (`Mathri.F32.rndWF`, as round-to-nearest
whatever the mode) gives a neighbour of `2^x - 1`. Below `-25` the program returns `-1`, within
`2^x < 2^-25` of `2^x - 1`; from `128` up `+∞`.
-/
module

public import Mathri.Exp2m1.F32.Shell
public import Mathri.Exp2m1.F32.MainInt
public import Mathri.F32.RndW
import Mathri.Exp2m1.F32.CR.Ker
import Mathri.Exp2m1.F32.CR.Spec
import Mathri.Exp2.F32.Spec
import Mathri.F32.Cmp
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.Decode
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.F32 (inf32 ninf32 zero32)

set_option exponentiation.threshold 2000

/-- The kernel within `2^-47·|2^x - 1|` of `2^x - 1`, for a finite `x ≠ 0` with `-25 ≤ x < 128`. -/
theorem kerM_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0)
    (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) :
    Fin64 (kerM m x) ∧
      |val (kerM m x) - ((2 : ℝ) ^ F32.val x - 1)| ≤ 1 / 2 ^ 47 * |(2 : ℝ) ^ F32.val x - 1| := by
  have hw := F32.bits32_lt x
  have hc := F32.word_cmp32 hx (c := 0x3c000000) (by norm_num)
  have hcv : F32.wordAbs32 0x3c000000 = 1 / 128 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  have hA := abs_nonneg ((2 : ℝ) ^ F32.val x - 1)
  unfold kerM
  rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wTiny32).toNat = 0x3c000000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c000000
  · rw [ite_eq_left hs]
    obtain ⟨fy, ey⟩ := tinyM_spec m hx hx0 (hc.1 hs).le
    exact ⟨fy, ey.trans (mul_le_mul_of_nonneg_right (by norm_num) hA)⟩
  · rw [ite_eq_right hs]
    have h7 : 1 / 128 ≤ |F32.val x| := by
      rcases Nat.lt_or_ge 0x3c000000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact (hc.2.2 h').le
      · exact (hc.2.1 (by omega)).ge
    exact mainM_spec m hx h7 hlo hhi

/-- `±0` on the words: `±0` in every mode. -/
theorem p0_zero (m : Mode) :
    F32.rndWF (kerM m zero32) = zero32 ∧ F32.rndWF (kerM m nzero32) = nzero32 := by
  cases m <;> constructor <;> float_decide [kerM, tinyM, mainM, p2M, extM, F32.rndWF, f64w, wC1H,
    wC1L, wC2, wC3, wC4, wC5, wC6, wC7, wTiny32, zero32, nzero32]

set_option maxHeartbeats 1000000 in
/-- **`mathri_exp2m1f_p0` is faithful in every mode**, as a model. -/
theorem p0F_spec (m : Mode) : Exp2m1Spec32 (p0F m) 0 := by
  obtain ⟨hN, hI, hNI⟩ := shellF_special (ExecFloat.Binary.ofNatBits 0xbf800000)
    (ExecFloat.Binary.ofNatBits 0x7f800000) (fun x => F32.rndWF (kerM m x))
  obtain ⟨hz1, hz2⟩ := shellF_zero (ExecFloat.Binary.ofNatBits 0xbf800000)
    (ExecFloat.Binary.ofNatBits 0x7f800000) (fun x => F32.rndWF (kerM m x))
  refine ⟨fun x hx hhi => ?_, ⟨fun x hx hge => ?_, hN, hI, hNI, ?_, ?_⟩⟩
  · unfold p0F
    rw [zpow_zero, one_mul]
    by_cases hx0 : F32.val x = 0
    · rcases zero_cases hx hx0 with rfl | rfl
      · rw [hz1, (p0_zero m).1, hx0, Real.rpow_zero, sub_self]
        exact ⟨by unfold zero32; decide, by
          rw [sub_zero, abs_zero]; exact (F32.ulp_spec 0).elim fun c h => h.2.1 ▸ (zpow_pos (by norm_num) c).le⟩
      · rw [hz2, (p0_zero m).2, hx0, Real.rpow_zero, sub_self]
        exact ⟨by unfold nzero32; decide, by
          rw [sub_zero, abs_zero]; exact (F32.ulp_spec 0).elim fun c h => h.2.1 ▸ (zpow_pos (by norm_num) c).le⟩
    rcases lt_or_ge (F32.val x) (-25) with hlo | hlo
    · rw [shellF_neg _ _ _ hx hlo]
      obtain ⟨hf, hv⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
      refine ⟨hf, ?_⟩
      rw [hv]
      have h2 : (2 : ℝ) ^ F32.val x < 1 / 2 ^ 25 := by
        have : (2 : ℝ) ^ F32.val x < 2 ^ ((-25 : ℤ) : ℝ) := two_rpow_lt (by push_cast; exact hlo)
        rw [two_rpow_int] at this; norm_num at this ⊢; exact this
      have h0 := two_rpow_pos (F32.val x)
      have hu := F32.ulp_ge ((2 : ℝ) ^ F32.val x - 1)
      rw [abs_of_neg (by linarith)] at hu
      push_cast
      rw [show (-1 : ℝ) - ((2 : ℝ) ^ F32.val x - 1) = -(2 : ℝ) ^ F32.val x by ring, abs_neg,
        abs_of_pos h0]
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
      linarith
    · have hX128 := Mathri.Exp2.f32_lt_128 hx hhi
      have hmid : shellF (ExecFloat.Binary.ofNatBits 0xbf800000) (ExecFloat.Binary.ofNatBits 0x7f800000)
          (fun x => F32.rndWF (kerM m x)) x = F32.rndWF (kerM m x) := by
        exact shellF_mid _ _ _ hx hlo hhi
      rw [hmid]
      obtain ⟨fy, ey⟩ := kerM_err m hx hx0 hlo hhi
      refine F32.rndWF_faithful fy ?_ (ey.trans ?_)
      · have := range47 hX128 ey
        rw [F32.maxR, F32.posMax_eq] at this
        exact this
      · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  · unfold p0F; rw [shellF_big _ _ _ hx hge]; rfl
  · unfold p0F; rw [hz1, (p0_zero m).1]
  · unfold p0F; rw [hz2, (p0_zero m).2]

/-- **`mathri_exp2m1f_p0` is faithful in every mode.** -/
theorem p0Fn_spec (name : String) (m : Mode) : Exp2m1Spec32 ((p0Fn name).runM m) 0 := by
  rw [show (p0Fn name).runM m = p0F m from funext (p0Fn_runM m name)]
  exact p0F_spec m

end Mathri.Exp2m1
