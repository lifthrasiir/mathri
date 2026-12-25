/-
`mathri_acospif_in` without FMA: the shell of the one with FMA (`Mathri.Atanpi.wideIn32`) around the FMA-free
binary64 `acospi_p3` on the binary32 input, whose `2^3` ulp are within the margin of the neighbour test, and the
program of `Mathri.Atanpi.F32.IN.AcosGen` as the slow path and in the directed modes. The FMA-free
`mathri_atanpif_in` and `mathri_asinpif_in` are the programs of `Mathri.Atanpi.F32.IN.Gen` and `AsinGen`.
-/
module

public import Mathri.Atanpi.F32.IN.AcosGen
public import Mathri.Atanpi.F32.IN.WideFn
public import Mathri.Atanpi.F64.P3.AcosGen
import Mathri.Atan.F32.CR.Row.Spec
import Mathri.Atanpi.F32.CR.ArcRow.Rows
import Mathri.Atanpi.F32.IN.WideSpec
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.F32.IN.NoFma

open Mathri.IR Mathri.F64 Mathri.Atanpi FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The binary64 program on the word of the binary32 input in binary64. -/
def coreIR : Exp [.u64, .u32, .f32] .f64 :=
  .call (ps := [.f64]) "acospif_in_nf_core" .hot F64.P3.AcosGen.p3NoFma.fn.body (.tcons (.ofBits64 (v# 0)) .tnil)

/-- An ulp of a value from `2^-124` up is at most `2^-52` of it. -/
private theorem ulp_rel {A : ℝ} (h : 1 / 2 ^ 124 ≤ |A|) : ulp A ≤ 1 / 2 ^ 52 * |A| := by
  have hA : 0 < |A| := lt_of_lt_of_le (by positivity) h
  obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hA (one_lt_two (α := ℝ))
  have h3 : (2 : ℝ) ^ (-124 : ℤ) < 2 ^ (n + 1) := lt_of_le_of_lt (le_trans (by norm_num) h) h2
  have h4 : -124 < n + 1 := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h3
  refine (ulp_le_of_lt (E := n + 1) (abs_pos.1 hA) (by omega) h2).trans ?_
  rw [show n + 1 - 53 = -52 + n by ring, zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem core_near (x : Binary32) (w0 : 0x33c00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (w1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000) :
    ∃ y, F64.P3.AcosGen.p3NoFma.fn.run (ExecFloat.Binary.ofNatBits (Atan.Row.word64 (extF x)).toNat) = y ∧
      Fin64 y ∧ 1 / 2 ^ 124 ≤ |acospiR (F32.val x)| ∧ |acospiR (F32.val x)| ≤ 4 ∧
        |val y - acospiR (F32.val x)| ≤ 1 / 2 ^ 48 * |acospiR (F32.val x)| := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := arcWideK_near CR.ArcRow.φ_ok rfl CR.ArcRow.rows (x := x)
    (le_trans (by norm_num) w0) w1
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  obtain ⟨fe, ve⟩ := ext_spec hx
  have hb : |F32.val x| ≤ 1 := by
    have := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 w1
    rw [show F32.wordAbs32 0x3f800000 = 1 by unfold F32.wordAbs32; norm_num] at this
    exact this.le
  have eW : (ExecFloat.Binary.ofNatBits (Atan.Row.word64 (extF x)).toNat : Binary64) = extF x := by
    rw [Atan.Row.word64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _), ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨fy, hy⟩ := F64.P3.AcosGen.p3NoFma.sound.1 (extF x) fe (by rw [ve]; exact hb)
  rw [ve] at hy
  refine ⟨_, rfl, by rw [eW]; exact fy, h1, h2, ?_⟩
  rw [eW]
  refine hy.trans ?_
  have := ulp_rel h1
  rw [show (2 : ℝ) ^ (F64.P3.AcosGen.p3NoFma.p) = 8 by
    rw [show F64.P3.AcosGen.p3NoFma.p = 3 from rfl]; norm_num]
  linarith only [this, abs_nonneg (acospiR (F32.val x))]

def acospifFn : Fn1I := wideIn32 0x33c00000#32 0x0bc00000#32 coreIR
  (constSlowIR 0x00000001#32 0x33bfffff#32 (0x3f000000#32, 0x3f000001#32) (0x3effffff#32, 0x3f000000#32)
    AcosGen.fn "acospif_in_full") AcosGen.fn "acospif_in_full" "mathri_acospif_in"

/-- **`mathri_acospif_in` without FMA keeps its promise in every rounding mode.** -/
theorem acospifSpec (m : Mode) : AcospiSpec32In (acospifFn.runM m) :=
  acosWide_specK (K := fun _ w => F64.P3.AcosGen.p3NoFma.fn.run (ExecFloat.Binary.ofNatBits w.toNat))
    (fun _ _ _ _ => rfl) core_near AcosGen.spec _ _ m

/-- `mathri_acospif_in` without FMA. -/
def acospif_in : CertifiedAcospifIn where
  fn := acospifFn
  theorem_ := "Mathri.Atanpi.F32.IN.NoFma.acospif_in"
  sound := acospifFn.runM_nearest ▸ acospifSpec .nearest

/-- `mathri_acospif_in` without FMA in every rounding mode. -/
def acospifAny : AnyModeIn where
  F := acospifIn
  onRun f := AcospiSpec32In f
  promise_iff f := by
    show AcospiSpec32In f.run ↔ AcospiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acospifFn
  implThm := "Mathri.Atanpi.F32.IN.NoFma.acospif_in"
  anyMode := acospifSpec
  theorem_ := "Mathri.Atanpi.F32.IN.NoFma.acospifSpec"

end Mathri.Atanpi.F32.IN.NoFma
