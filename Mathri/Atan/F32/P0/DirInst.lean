/-
`mathri_atanf_p0_dir`: the program of `mathri_atanf_cr` that rounds in every mode
(`Mathri.Atan.F32.CR.CellPoly.Gen`), with the words of `±RN(π/2)` at `±∞`, which the promise of
`mathri_atanf_pN` fixes in every mode. Faithful in every rounding mode (`any`): what the programs on
cells of `x²` run outside round-to-nearest (`Mathri.Atan.F32.Geo.Alt`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Gen
public import Mathri.Atan.Spec
import Mathri.F32.RoundUlp
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atan.F32.P0.DirInst

open Mathri.IR Mathri.F32 FloatLib.Floats

def fn : Fn1 := ⟨"mathri_atanf_p0_dir",
  .ite (.expect (.eq (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) false)
    (.ofBits (.or (.and (.bits (v# 0)) (.word 0x80000000#32)) (.word 0x3fc90fdb#32)))
    CR.CellPoly.Gen.fn.body⟩

theorem fn_runM (m : Mathri.IR.Mode) (x : Binary32) : fn.runM m x =
    if (wordOf x &&& 0x7fffffff#32) = 0x7f800000#32 then
      ExecFloat.Binary.ofNatBits ((wordOf x &&& 0x80000000#32) ||| 0x3fc90fdb#32).toNat
    else CR.CellPoly.Gen.fn.runM m x := by
  simp only [fn, Fn1.runM, Exp.evalM, Env.get, decide_eq_true_eq]

/-- **Faithful in every rounding mode.** -/
theorem any (m : Mathri.IR.Mode) : AtanSpec32 (fn.runM m) 0 := by
  obtain ⟨s1, s2, s3, -, -⟩ := CR.CellPoly.Gen.spec m
  have ne : ∀ x : Binary32, ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0x7f800000 →
      fn.runM m x = CR.CellPoly.Gen.fn.runM m x := fun x h => by
    rw [fn_runM]
    refine ite_eq_right fun e => h ?_
    rw [← ax_toNat, e]; rfl
  refine ⟨fun x fx => ?_, fun x hx => ?_, ?_, ?_, fun x fx h0 => ?_⟩
  · have hw := word_fin fx
    rw [ne x (by omega), zpow_zero, one_mul]
    by_cases h0 : val x = 0
    · rw [s2 x fx h0, h0, Real.arctan_zero, sub_zero, abs_zero]
      exact ⟨fx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
    · refine (s1 x fx h0).err_ulp ?_
      rw [abs_le]; constructor
      · linarith only [Real.neg_pi_div_two_lt_arctan (val x), Real.pi_le_four]
      · linarith only [Real.arctan_lt_pi_div_two (val x), Real.pi_le_four]
  · have hn := nan_ax hx
    rw [ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    rw [ne x (by omega)]; exact s3 x hx
  · rw [fn_runM, ite_eq_left (by decide)]; decide
  · rw [fn_runM, ite_eq_left (by decide)]; decide
  · rw [ne x (by have := word_zero fx h0; omega)]; exact s2 x fx h0

def atanf_p0 : CertifiedAtanf where
  fn := fn
  p := 0
  theorem_ := "Mathri.Atan.F32.P0.DirInst.atanf_p0"
  sound := by
    have h := any .nearest
    rwa [show fn.runM .nearest = fn.run from funext fn.runM_nearest] at h

end Mathri.Atan.F32.P0.DirInst
