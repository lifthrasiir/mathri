/-
The correctly rounded binary64 `asinpi` and `acospi` with FMA in two stages: `mathri_asinpi_cr` and
`mathri_acospi_cr`, the programs of `Mathri.Atan.F64.CR.RowGen` on rows and constants over `π`
(`Mathri.Atanpi.F64.CR.RowData`; `π/2` becomes `1/2`, so no product by `1/π` is left), and on a rejected
input and outside their range the programs of `Mathri.Atanpi.F64.CR.AsinGen` and `AcosGen` (axioms
`Mathri.TMD.asinpi_tmd`, `acospi_tmd`), cold calls. Scalar: the SPMD versions run those programs.
-/
module

public import Mathri.Atanpi.F64.CR.AsinGen
public import Mathri.Atanpi.F64.CR.AcosGen
public import Mathri.Atanpi.F64.CR.RowData
public import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Atanpi.F64.CR.ZTab

@[expose] public section

namespace Mathri.Atanpi.F64.CR.RowGen

open Mathri.IR Mathri.Atan Mathri.Atanpi Mathri.F64 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `asinpi` and `acospi`. -/
def W : RkW := ⟨RowData.T, Atan.wHalf64, wZero64, wOne64, wZero64⟩

private theorem ip : 318309 / 1000000 ≤ 1 / Real.pi ∧ 1 / Real.pi ≤ 1 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  constructor
  · rw [le_div_iff₀ Real.pi_pos]; norm_num at h2 ⊢; linarith only [h2]
  · rw [div_le_one Real.pi_pos]; norm_num at h1; linarith only [h1]

private theorem rows {j : ℕ} (hj : j ≤ 32) : RkRow RowData.T (1 / Real.pi) j := by
  obtain ⟨i0, i1⟩ := ip
  refine rk_row hj (RowData.rows hj) (by linarith only [i0]) i1 ?_ ?_ ?_ ?_
  · have h : (RowData.wK : ℝ) / 2 ^ 131 = piQ := by unfold RowData.wK piQ; push_cast; norm_num
    rw [h]; exact piQ_near.trans (by norm_num)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right i0 (by positivity))
    unfold RowData.wB; push_cast; norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left i0 (by norm_num))
    unfold RowData.wQ; push_cast; norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left i0 (by norm_num))
    unfold RowData.wD; push_cast; norm_num

/-- The table and the constants, checked. -/
theorem inst : RkInst W (1 / Real.pi) := by
  obtain ⟨i0, i1⟩ := ip
  obtain ⟨fh, vh⟩ := sq_half
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨fo, vo⟩ := wOne64_spec
  have hp := Real.pi_pos.ne'
  refine ⟨by linarith only [i0], i1, RowData.len, fun j hj => rows hj, fh, fz, fo, fz, ?_, ?_, ?_, ?_⟩
  · change |val (d64 Atan.wHalf64) + val (d64 wZero64) - _| ≤ _
    rw [vh, vz, show (1 : ℝ) / 2 + 0 - 1 / Real.pi * (Real.pi / 2) = 0 by field_simp; ring, abs_zero]
    positivity
  · change |val (d64 wZero64)| ≤ _; rw [vz, abs_zero]; positivity
  · change |val (d64 wOne64) + val (d64 wZero64) - _| ≤ _
    rw [vo, vz, show (1 : ℝ) + 0 - 1 / Real.pi * Real.pi = 0 by field_simp; ring, abs_zero]
    positivity
  · change |val (d64 wZero64)| ≤ _; rw [vz, abs_zero]; positivity

private theorem asin_spec {rest : Binary64 → Binary64} (h : AsinpiSpec64CR rest) :
    AsinpiSpec64CR (asinRkF W rest) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : ∀ t, asinpiR t = 1 / Real.pi * Real.arcsin t := fun t => by unfold asinpiR; ring
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_⟩
  · have h := h1 x hx hx1
    rw [e] at h ⊢
    exact asinRkF_main inst hx h
  · rw [asinRkF_out fun h => hx (sp64_dom (by unfold wOne64; omega))]; exact h2 x hx
  · rw [asinRkF_out (by rw [sp64_zero hx h0]; omega)]; exact h3 x hx h0
  · rw [asinRkF_out (by rw [toNatBits_ofNatBits_lt _ (by norm_num)]; norm_num)]; exact h4
  · rw [asinRkF_out (by rw [toNatBits_ofNatBits_lt _ (by norm_num)]; norm_num)]; exact h5

private theorem acos_spec {rest : Binary64 → Binary64} (h : AcospiSpec64CR rest) :
    AcospiSpec64CR (acosRkF W rest) := by
  obtain ⟨h1, h2⟩ := h
  have e : ∀ t, acospiR t = 1 / Real.pi * Real.arccos t := fun t => by unfold acospiR; ring
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · have h := h1 x hx hx1
    rw [e] at h ⊢
    exact acosRkF_main inst hx h
  · rw [acosRkF_out fun h => hx (sp64_dom (by unfold wOne64; omega))]; exact h2 x hx

/-- `mathri_asinpi_cr` with FMA, in two stages. -/
def asinpi_cr : CertifiedAsinpiCR where
  fn := ⟨"mathri_asinpi_cr", asinRkIR W "asinpi_rest" AsinGen.cr.fn.body⟩
  theorem_ := "Mathri.Atanpi.F64.CR.RowGen.asinpi_cr"
  sound := by
    rw [asinRkIR_run W "asinpi_rest" AsinGen.cr.fn.body _]
    exact asin_spec AsinGen.cr.sound

/-- `mathri_acospi_cr` with FMA, in two stages. -/
def acospi_cr : CertifiedAcospiCR where
  fn := ⟨"mathri_acospi_cr", acosRkIR W "acospi_rest" AcosGen.cr.fn.body⟩
  theorem_ := "Mathri.Atanpi.F64.CR.RowGen.acospi_cr"
  sound := by
    rw [acosRkIR_run W "acospi_rest" AcosGen.cr.fn.body _]
    exact acos_spec AcosGen.cr.sound

end Mathri.Atanpi.F64.CR.RowGen
