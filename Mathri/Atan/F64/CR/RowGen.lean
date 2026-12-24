/-
The correctly rounded binary64 `asin` and `acos` with FMA in two stages: `mathri_asin_cr` and
`mathri_acos_cr`, the first stage on the rows of `Mathri.Atan.F64.CR.RowData`
(`Mathri.Atan.asinRkIR`, `acosRkIR`) with its test after the result, and on a rejected input and
outside its range the programs of `Mathri.Atan.F64.CR.Inst` (axioms `Mathri.TMD.asin_tmd`,
`acos_tmd`), cold calls. Scalar: the SPMD versions run `Inst.asin_cr_spmd` and `acos_cr_spmd`.
-/
module

public import Mathri.Atan.F64.CR.Inst
public import Mathri.Atan.F64.CR.RowData
public import Mathri.Atan.F64.CR.RowSpec
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Atan.F64.CR.RowGen

open Mathri.IR Mathri.Atan Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `asin` and `acos`. -/
def W : RkW := ⟨RowData.T, wPI2h, wPI2l, wPIh, wPIl⟩

private theorem rows {j : ℕ} (hj : j ≤ 32) : RkRow RowData.T 1 j :=
  rk_row hj (RowData.rows hj) (by norm_num) le_rfl
    (by unfold RowData.wK; push_cast; norm_num) (by unfold RowData.wB; push_cast; norm_num)
    (by unfold RowData.wQ; push_cast; norm_num) (by unfold RowData.wD; push_cast; norm_num)

private theorem inst : RkInst W 1 := by
  obtain ⟨p1, p2⟩ := Mathri.Real.pi_mem96
  obtain ⟨a1, v1⟩ := of_decodes (w := wPI2h) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)
  obtain ⟨a2, v2⟩ := of_decodes (w := wPI2l) (q := 4967757600021511 / 2 ^ 106) (by decide +kernel)
  obtain ⟨a3, v3⟩ := of_decodes (w := wPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  obtain ⟨a4, v4⟩ := of_decodes (w := wPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
  push_cast at v1 v2 v3 v4
  refine ⟨by norm_num, le_rfl, RowData.len, fun j hj => rows hj, a1, a2, a3, a4, ?_, ?_, ?_, ?_⟩
  · change |val (d64 wPI2h) + val (d64 wPI2l) - _| ≤ _
    rw [v1, v2, abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
  · change |val (d64 wPI2l)| ≤ _; rw [v2, abs_of_pos (by norm_num)]; norm_num
  · change |val (d64 wPIh) + val (d64 wPIl) - _| ≤ _
    rw [v3, v4, abs_le]; constructor <;> norm_num at p1 p2 ⊢ <;> linarith only [p1, p2]
  · change |val (d64 wPIl)| ≤ _; rw [v4, abs_of_pos (by norm_num)]; norm_num

private theorem asin_spec {rest : Binary64 → Binary64} (h : AsinSpec64CR rest) :
    AsinSpec64CR (asinRkF W rest) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have h := h1 x hx hx1
    rw [← one_mul (Real.arcsin (val x))] at h ⊢
    exact asinRkF_main inst hx h
  · rw [asinRkF_out fun h => hx (sp64_dom (by unfold wOne64; omega))]; exact h2 x hx
  · rw [asinRkF_out (by rw [sp64_zero hx h0]; omega)]; exact h3 x hx h0

private theorem acos_spec {rest : Binary64 → Binary64} (h : AcosSpec64CR rest) :
    AcosSpec64CR (acosRkF W rest) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · have h := h1 x hx hx1
    rw [← one_mul (Real.arccos (val x))] at h ⊢
    exact acosRkF_main inst hx h
  · rw [acosRkF_out fun h => hx (sp64_dom (by unfold wOne64; omega))]; exact h2 x hx

/-- `mathri_asin_cr` with FMA, in two stages. -/
def asin_cr : CertifiedAsinCR where
  fn := ⟨"mathri_asin_cr", asinRkIR W "asin_rest" Inst.asin_cr.fn.body⟩
  theorem_ := "Mathri.Atan.F64.CR.RowGen.asin_cr"
  sound := by
    rw [asinRkIR_run W "asin_rest" Inst.asin_cr.fn.body _]
    exact asin_spec Inst.asin_cr.sound

/-- `mathri_acos_cr` with FMA, in two stages. -/
def acos_cr : CertifiedAcosCR where
  fn := ⟨"mathri_acos_cr", acosRkIR W "acos_rest" Inst.acos_cr.fn.body⟩
  theorem_ := "Mathri.Atan.F64.CR.RowGen.acos_cr"
  sound := by
    rw [acosRkIR_run W "acos_rest" Inst.acos_cr.fn.body _]
    exact acos_spec Inst.acos_cr.sound

end Mathri.Atan.F64.CR.RowGen
