/-
`mathri_gdf_p0` is faithful (`Mathri.Special.Gd.p0_spec`): the shell `Mathri.Special.Gd.shIR` on the kernel
`Mathri.Special.Gd.gdK` (`Mathri.Special.Gd.gdK_spec`).
-/
module

public import Mathri.Special.Gd.Spec
public import Mathri.Special.Gd.F32.P0.Fn
import Mathri.Special.Gd.F32.P0.Kernel
import Mathri.F32.Sign
import Mathri.Real.Sinh
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Gd

open Mathri.IR Mathri.F64 Mathri.Special.Gd FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The shell's parameters. -/
def sh : Sh := ⟨0x7f800000#32, 0x7f800001#32, 0x3fc90fdb#32, true⟩

/-- The program. -/
def ir : Exp [.f32] .f32 := shIR sh gdKIR

private theorem run_eq (name : String) (x : Binary32) :
    (⟨name, ir⟩ : Fn1).run x = shF sh (fun x => gdK (wordOf x &&& 0x7fffffff#32)) x :=
  shIR_run sh (fun _ => gdKIR_evalM _ _) name x

private theorem at_zero (name : String) :
    (⟨name, ir⟩ : Fn1).run F32.zero32 = F32.zero32 ∧
    (⟨name, ir⟩ : Fn1).run (ExecFloat.Binary.ofNatBits 0x80000000) =
      ExecFloat.Binary.ofNatBits 0x80000000 := by
  rw [run_eq, run_eq]
  constructor <;> decide +kernel

/-- **`mathri_gdf_p0` is faithful**, with no axiom. -/
theorem p0_spec (name : String) : Spec32 (⟨name, ir⟩ : Fn1).run 0 := by
  obtain ⟨z1, z2⟩ := at_zero name
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, z1, z2⟩
  · by_cases h0 : F32.val x = 0
    · have hF : gd (F32.val x) = 0 := by rw [h0]; unfold gd; simp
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
    · obtain ⟨kf, ke⟩ := gdK_spec hx h0
      rw [run_eq]
      have p0 : 0 ≤ gd |F32.val x| :=
        Real.arctan_nonneg.2 (Real.sinh_nonneg_iff.2 (abs_nonneg _))
      have p1 : gd |F32.val x| ≤ 2 ^ 100 := by
        have h1 := Real.arctan_lt_pi_div_two (Real.sinh |F32.val x|)
        have h2 := Real.pi_le_four
        unfold gd
        norm_num; linarith only [h1, h2]
      exact shF_fin sh (F := gd) (fun t => by unfold gd sh; simp [Real.sinh_neg, Real.arctan_neg]) hx
        (F32.fin_ax hx) kf p0 (small_max p0 p1 ke) ke
  · rw [run_eq]
    exact shF_nan sh (by decide) (by decide) _ hx
  · rw [run_eq]; decide +kernel
  · rw [run_eq]; decide +kernel

end Mathri.Special.Gd
