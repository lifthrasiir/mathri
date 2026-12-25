/-
`mathri_invgdf_p0` is faithful (`Mathri.Special.Invgd.p0_spec`): the shell `Mathri.Special.Gd.shIR` on the kernel
`Mathri.Special.Invgd.igK` (`Mathri.Special.Invgd.igK_spec`). The greatest binary32 below `π/2` is `0x3fc90fda`.
-/
module

public import Mathri.Special.Invgd.Spec
public import Mathri.Special.Invgd.F32.P0.Fn
import Mathri.Special.Invgd.F32.P0.Kernel
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Invgd

open Mathri.IR Mathri.F64 Mathri.Special.Gd FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The shell's parameters: NaN from `0x3fc90fdb` on. -/
def sh : Sh := ⟨0x3fc90fdb#32, 0#32, 0#32, true⟩

/-- The program. -/
def ir : Exp [.f32] .f32 := shIR sh igKIR

private theorem run_eq (name : String) (x : Binary32) : (⟨name, ir⟩ : Fn1).run x = shF sh igK x :=
  shIR_run sh igKIR_evalM name x

private theorem at_zero (name : String) :
    (⟨name, ir⟩ : Fn1).run F32.zero32 = F32.zero32 ∧
    (⟨name, ir⟩ : Fn1).run (ExecFloat.Binary.ofNatBits 0x80000000) =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  rw [run_eq, run_eq]
  constructor <;> decide +kernel

/-- The domain, on the word. -/
private theorem dom_iff (x : Binary32) :
    (F32.Fin32 x ∧ |F32.val x| < Real.pi / 2) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3fc90fdb := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  constructor
  · rintro ⟨hx, h⟩
    by_contra hc
    have hw := F32.word_cmp32 hx (c := 0x3fc90fdb) (by norm_num)
    rw [show F32.wordAbs32 0x3fc90fdb = 13176795 / 2 ^ 23 by unfold F32.wordAbs32; norm_num] at hw
    have : 13176795 / 2 ^ 23 ≤ |F32.val x| := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3fc90fdb ∨
        0x3fc90fdb < ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
      · exact (hw.2.1 h).ge
      · exact (hw.2.2 h).le
    norm_num at this hp2
    linarith only [this, hp2, h]
  · intro h
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    refine ⟨hx, ?_⟩
    have hw := F32.word_cmp32 hx (c := 0x3fc90fda) (by norm_num)
    rw [show F32.wordAbs32 0x3fc90fda = 13176794 / 2 ^ 23 by unfold F32.wordAbs32; norm_num] at hw
    have : |F32.val x| ≤ 13176794 / 2 ^ 23 := by
      rcases (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3fc90fda ∨
        ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3fc90fda) with h | h
      · exact (hw.1 h).le
      · exact (hw.2.1 h).le
    norm_num at this hp1
    linarith only [this, hp1]

/-- **`mathri_invgdf_p0` is faithful**, with no axiom. -/
theorem p0_spec (name : String) : Spec32 (⟨name, ir⟩ : Fn1).run 0 := by
  obtain ⟨z1, z2⟩ := at_zero name
  refine ⟨fun x hx hd => ?_, fun x hx => ?_, z1, z2⟩
  · by_cases h0 : F32.val x = 0
    · have hF : invgd (F32.val x) = 0 := by rw [h0]; unfold invgd; simp
      have hz : F32.Fin32 ((⟨name, ir⟩ : Fn1).run x) ∧ F32.val ((⟨name, ir⟩ : Fn1).run x) = 0 := by
        rcases zero_cases hx h0 with e | e <;> rw [e]
        · rw [show (ExecFloat.Binary.ofNatBits 0 : Binary32) = F32.zero32 from rfl, z1]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
          exact ⟨f, by unfold F32.zero32; rw [v]; norm_num⟩
        · rw [z2]
          obtain ⟨f, v⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
          exact ⟨f, by rw [v]; norm_num⟩
      refine ⟨hz.1, ?_⟩
      rw [hz.2, hF, sub_zero, abs_zero, zpow_zero, one_mul]
      exact le_trans (by positivity) (F32.ulp_ge 0)
    · obtain ⟨kf, ke, p0, p1⟩ := igK_spec hx h0 hd
      rw [run_eq]
      exact shF_fin sh (F := invgd)
        (fun t => by unfold invgd sh; simp [Real.tan_neg, Real.arsinh_neg]) hx
        (by rw [F32.ax_toNat]; exact (dom_iff x).1 ⟨hx, hd⟩) kf p0
        (small_max p0 (p1.trans (by norm_num)) ke) ke
  · have h := fun c => hx ((dom_iff x).2 c)
    rw [run_eq]
    unfold shF
    rw [F32.ax_toNat, show sh.lim.toNat = 0x3fc90fdb from rfl, show sh.lim2.toNat = 0 from rfl,
      ite_eq_right h, ite_eq_right (by omega)]
    decide +kernel

end Mathri.Special.Invgd
