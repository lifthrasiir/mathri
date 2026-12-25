/-
`mathri_sechf_cr`, `mathri_cschf_cr` and `mathri_cothf_cr` (docs/sech.md): correctly rounded, under
`Mathri.TMD.sechf_cell`, `Mathri.TMD.cschf_cell` and `Mathri.TMD.cothf_cell`, on the binary64
`cosh`, `sinh` and `tanh` of `Mathri.Sinh`, with FMA and without.
-/
module

public import Mathri.Special.Sech.F32.CR.Spec
public import Mathri.Special.Sech.F32.CR.Data
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Special.Sech.F32.NoFma

@[expose] public section

namespace Mathri.Special.Sech.F32.CR.Inst

open Mathri.Special.Sech Mathri.Special.Sech.F32.CR.Data Mathri.TMD

set_option maxRecDepth 100000 in
theorem sech_hash : CellPoly.cpHashOK sechH sechX = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem csch_hash : CellPoly.cpHashOK cschH cschX = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem coth_hash : CellPoly.cpHashOK cothH cothX = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem sech_ok : RecipOK false sechK sechX sechfCellNear := ⟨by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem csch_ok : RecipOK true cschK cschX cschfCellNear := ⟨by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem coth_ok : RecipOK true cothK cothX cothfCellNear := ⟨by decide +kernel, by decide +kernel⟩

/-- `1/cosh` with FMA and without. -/
def sechKer : IR.Exp [.u32, .f32] .f64 :=
  kerIR sechK "sechf_cosh" Sinh.F64.Inst.cosh_p0.fn.body
def sechKerNf : IR.Exp [.u32, .f32] .f64 :=
  kerIR sechK "sechf_cosh_nf" Sech.F32.NoFma.cosh_p0.fn.body
/-- `1/sinh` with FMA and without. -/
def cschKer : IR.Exp [.u32, .f32] .f64 :=
  kerIR cschK "cschf_sinh" Sinh.F64.Inst.sinh_p0.fn.body
def cschKerNf : IR.Exp [.u32, .f32] .f64 :=
  kerIR cschK "cschf_sinh_nf" Sech.F32.NoFma.sinh_p0.fn.body
/-- `1/tanh` with FMA and without. -/
def cothKer : IR.Exp [.u32, .f32] .f64 :=
  kerIR cothK "cothf_tanh" Sinh.F64.P0.GenTanh.tanh_p0.fn.body
def cothKerNf : IR.Exp [.u32, .f32] .f64 :=
  kerIR cothK "cothf_tanh_nf" Sech.F32.NoFma.tanh_p0.fn.body

theorem sech_run (g : Sinh.CertifiedCosh) (hp : g.p = 0) (nm name : String) :
    SechSpec32CR (IR.Fn1.mk name (sechCRIR sechX sechH (kerIR sechK nm g.fn.body))).run := by
  rw [funext (sechCR_run sech_hash name)]
  exact sechCR_spec sech_ok sechf_cell (hp ▸ g.sound)

theorem csch_run (g : Sinh.CertifiedSinh) (hp : g.p = 0) (nm name : String) :
    CschSpec32CR (IR.Fn1.mk name (poleCRIR 0#32 cschX cschH (kerIR cschK nm g.fn.body))).run := by
  rw [funext fun x => poleCR_run (K := cschK) (nm := nm) (g := g.fn) csch_hash name x 0#32]
  exact poleCR_spec csch_pole 0#32 cschX fun _ hx h0 hw =>
    csch_cell csch_ok cschf_cell (hp ▸ g.sound) hx h0 hw

theorem coth_run (g : Sinh.CertifiedTanh) (hp : g.p = 0) (nm name : String) :
    CothSpec32CR (IR.Fn1.mk name
      (poleCRIR 0x3f800000#32 cothX cothH (kerIR cothK nm g.fn.body))).run := by
  rw [funext fun x => poleCR_run (K := cothK) (nm := nm) (g := g.fn) coth_hash name x 0x3f800000#32]
  exact poleCR_spec coth_pole 0x3f800000#32 cothX fun _ hx h0 hw =>
    coth_cell coth_ok cothf_cell (hp ▸ g.sound) hx h0 hw

/-- `mathri_sechf_cr` with FMA. -/
def sechf_cr : CertifiedSechfCR where
  fn := ⟨"mathri_sechf_cr", sechCRIR sechX sechH sechKer⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.sechf_cr"
  sound := sech_run Sinh.F64.Inst.cosh_p0 rfl _ _

/-- `mathri_sechf_cr` without FMA. -/
def sechf_crNoFma : CertifiedSechfCR where
  fn := ⟨"mathri_sechf_cr", sechCRIR sechX sechH sechKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.sechf_crNoFma"
  sound := sech_run Sech.F32.NoFma.cosh_p0 rfl _ _

/-- `mathri_cschf_cr` with FMA. -/
def cschf_cr : CertifiedCschfCR where
  fn := ⟨"mathri_cschf_cr", poleCRIR 0#32 cschX cschH cschKer⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.cschf_cr"
  sound := csch_run Sinh.F64.Inst.sinh_p0 rfl _ _

/-- `mathri_cschf_cr` without FMA. -/
def cschf_crNoFma : CertifiedCschfCR where
  fn := ⟨"mathri_cschf_cr", poleCRIR 0#32 cschX cschH cschKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.cschf_crNoFma"
  sound := csch_run Sech.F32.NoFma.sinh_p0 rfl _ _

/-- `mathri_cothf_cr` with FMA. -/
def cothf_cr : CertifiedCothfCR where
  fn := ⟨"mathri_cothf_cr", poleCRIR 0x3f800000#32 cothX cothH cothKer⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.cothf_cr"
  sound := coth_run Sinh.F64.P0.GenTanh.tanh_p0 rfl _ _

/-- `mathri_cothf_cr` without FMA. -/
def cothf_crNoFma : CertifiedCothfCR where
  fn := ⟨"mathri_cothf_cr", poleCRIR 0x3f800000#32 cothX cothH cothKerNf⟩
  theorem_ := "Mathri.Special.Sech.F32.CR.Inst.cothf_crNoFma"
  sound := coth_run Sech.F32.NoFma.tanh_p0 rfl _ _

end Mathri.Special.Sech.F32.CR.Inst
