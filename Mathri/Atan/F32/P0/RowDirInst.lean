/-
`mathri_atanf_p0_rows`: the program of `mathri_atanf_cr` with FMA (`Mathri.Atan.F32.CR.Row.Gen`), with
the words of `±RN(π/2)` at `±∞`, which the promise of `mathri_atanf_pN` fixes in every mode: its slow
path is `mathri_atanf_p0_dir`. Faithful in every rounding mode (`any`): what the `_pN` with FMA run
outside round-to-nearest (`Mathri.Atan.F32.Geo.Alt`).
-/
module

public import Mathri.Atan.F32.CR.Row.Gen
public import Mathri.Atan.F32.P0.DirInst
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.F32.P0.RowDirInst

open Mathri.IR Mathri.F32 Mathri.Atan.Row FloatLib.Floats

def fn : Fn1 := CR.Row.Gen.fnOn "mathri_atanf_p0_rows" "atanf_p0_rows_slow" DirInst.fn

/-- On an infinity or NaN it is `mathri_atanf_p0_dir`; elsewhere `mathri_atanf_cr`. -/
private theorem run_eq (m : Mathri.IR.Mode) (x : Binary32) : fn.runM m x =
    if ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 then CR.Row.Gen.fn.runM m x
    else DirInst.fn.runM m x := by
  unfold fn CR.Row.Gen.fn
  rw [CR.Row.Gen.fnOn_runM, CR.Row.Gen.fnOn_runM]
  split_ifs with h
  · have e : DirInst.fn.runM m x = CR.CellPoly.Gen.fn.runM m x := by
      rw [DirInst.fn_runM]
      refine ite_eq_right fun e => ?_
      rw [← ax_toNat, e] at h; exact absurd h (by decide)
    unfold model
    dsimp only
    rw [e]
  · exact model_slow _ _ _ (by omega) (by rw [CR.Row.Gen.mid]; omega)

/-- **Faithful in every rounding mode.** -/
theorem any (m : Mathri.IR.Mode) : AtanSpec32 (fn.runM m) 0 := by
  obtain ⟨s1, s2, -, -, -⟩ := CR.Row.Gen.spec m
  obtain ⟨-, d2, d3, d4, -⟩ := DirInst.any m
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · rw [run_eq, ite_eq_left (by have := word_fin fx; omega), zpow_zero, one_mul]
    by_cases h0 : val x = 0
    · rw [s2 x fx h0, h0, Real.arctan_zero, sub_zero, abs_zero]
      exact ⟨fx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
    · refine (s1 x fx h0).err_ulp ?_
      rw [abs_le]; constructor
      · linarith only [Real.neg_pi_div_two_lt_arctan (val x), Real.pi_le_four]
      · linarith only [Real.arctan_lt_pi_div_two (val x), Real.pi_le_four]
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [run_eq, ite_eq_right (by omega)]; exact d2 x hx
  · rw [run_eq, ite_eq_right (by decide)]; exact d3
  · rw [run_eq, ite_eq_right (by decide)]; exact d4
  · rw [run_eq, ite_eq_left (by have := word_zero fx h0; omega)]; exact s2 x fx h0

def atanf_p0 : CertifiedAtanf where
  fn := fn
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.RowDirInst.atanf_p0"
  sound := by
    have h := any .nearest
    rwa [show fn.runM .nearest = fn.run from funext fn.runM_nearest] at h

end Mathri.Atan.F32.P0.RowDirInst
