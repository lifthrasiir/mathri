/-
`mathri_sechf_in`, `mathri_cschf_in` and `mathri_cothf_in` (docs/sech.md): the strict enclosures, on
the kernels, the exceptions and the axioms of the `_cr` programs (`Mathri.Special.Sech.F32.CR.Inst`), with
FMA and without. `_cr` takes its directed modes from them.
-/
module

public import Mathri.Special.Sech.F32.IN.Spec
public import Mathri.Special.Sech.F32.CR.Inst

@[expose] public section

namespace Mathri.Special.Sech.F32.IN.Inst

open Mathri.Special.Sech Mathri.Special.Sech.F32.CR.Data Mathri.Special.Sech.F32.CR.Inst Mathri.TMD

theorem sech_run (g : Sinh.CertifiedCosh) (hp : g.p = 0) (nm name : String) :
    SechSpec32In (IR.Fn1I.mk name (sechInIR sechX sechH (kerIR sechK nm g.fn.body))).run := by
  rw [funext (sechIn_run sech_hash name)]
  exact sechIn_spec sech_ok sechf_cell (hp ▸ g.sound)

theorem csch_run (g : Sinh.CertifiedSinh) (hp : g.p = 0) (nm name : String) :
    CschSpec32In (IR.Fn1I.mk name
      (poleInIR wMin 0#32 cschX cschH (kerIR cschK nm g.fn.body))).run := by
  rw [funext fun x => poleIn_run (K := cschK) (nm := nm) (g := g.fn) csch_hash name x wMin 0#32]
  exact poleIn_spec csch_pole wMin 0#32 cschX (by decide) (by decide)
    (fun _ hx h0 hw => csch_cell csch_ok cschf_cell (hp ▸ g.sound) hx h0 hw)
    (fun _ hx h0 => csch_low hx h0)

theorem coth_run (g : Sinh.CertifiedTanh) (hp : g.p = 0) (nm name : String) :
    CothSpec32In (IR.Fn1I.mk name
      (poleInIR 0x7f800000#32 0x3f800000#32 cothX cothH (kerIR cothK nm g.fn.body))).run := by
  rw [funext fun x => poleIn_run (K := cothK) (nm := nm) (g := g.fn) coth_hash name x 0x7f800000#32 0x3f800000#32]
  exact poleIn_spec coth_pole 0x7f800000#32 0x3f800000#32 cothX (by decide) (by decide)
    (fun _ hx h0 hw => coth_cell coth_ok cothf_cell (hp ▸ g.sound) hx h0 hw)
    (fun _ hx h0 => coth_low hx h0)

/-- `mathri_sechf_in` with FMA. -/
def sechf_in : CertifiedSechfIn where
  fn := ⟨"mathri_sechf_in", sechInIR sechX sechH sechKer⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.sechf_in"
  sound := sech_run Sinh.F64.Inst.cosh_p0 rfl _ _

/-- `mathri_sechf_in` without FMA. -/
def sechf_inNoFma : CertifiedSechfIn where
  fn := ⟨"mathri_sechf_in", sechInIR sechX sechH sechKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.sechf_inNoFma"
  sound := sech_run Sech.F32.NoFma.cosh_p0 rfl _ _

/-- `mathri_cschf_in` with FMA. -/
def cschf_in : CertifiedCschfIn where
  fn := ⟨"mathri_cschf_in", poleInIR wMin 0#32 cschX cschH cschKer⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.cschf_in"
  sound := csch_run Sinh.F64.Inst.sinh_p0 rfl _ _

/-- `mathri_cschf_in` without FMA. -/
def cschf_inNoFma : CertifiedCschfIn where
  fn := ⟨"mathri_cschf_in", poleInIR wMin 0#32 cschX cschH cschKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.cschf_inNoFma"
  sound := csch_run Sech.F32.NoFma.sinh_p0 rfl _ _

/-- `mathri_cothf_in` with FMA. -/
def cothf_in : CertifiedCothfIn where
  fn := ⟨"mathri_cothf_in", poleInIR 0x7f800000#32 0x3f800000#32 cothX cothH cothKer⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.cothf_in"
  sound := coth_run Sinh.F64.P0.GenTanh.tanh_p0 rfl _ _

/-- `mathri_cothf_in` without FMA. -/
def cothf_inNoFma : CertifiedCothfIn where
  fn := ⟨"mathri_cothf_in", poleInIR 0x7f800000#32 0x3f800000#32 cothX cothH cothKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.IN.Inst.cothf_inNoFma"
  sound := coth_run Sech.F32.NoFma.tanh_p0 rfl _ _

end Mathri.Special.Sech.F32.IN.Inst
