/-
The binary32 `sind`, `cosd` and `tand`, on the tables and the kernel of the correctly rounded
`sinf` (`Mathri.Sin.F32.CR.Gen`): `mathri_{sin,cos,tan}df_p0`, faithful with no axiom, and
`mathri_{sin,cos,tan}df_cr`, correctly rounded under `Mathri.TMD.{sin,cos,tan}df_tmd`, with their
hard cases as exceptions. No FMA.
-/
module

public import Mathri.Special.Deg.F32.Spec
public import Mathri.Pi.F32.Inst

@[expose] public section

namespace Mathri.Special.Deg.F32.Inst

open Mathri.Pi Mathri.Sin Mathri.TMD Mathri.Sin.F32.CR.Gen Mathri.Pi.F32.Inst

theorem sin_hard_ok : dgHardOK sindfHard = true := by decide +kernel
theorem cos_hard_ok : dgHardOK cosdfHard = true := by decide +kernel
theorem tan_hard_ok : dgHardOK tandfHard = true := by decide +kernel

/-- The obligations of the faithful program, which the interval versions build on. -/
theorem ok_p0 (fn : PiFn) : DgOK P W fn [] (some 0) := ⟨inst, sn, cs, zero_ok, rfl, ⟨rfl, rfl⟩⟩

/-- The hashes of the exceptions (`tools/exhash.py --list sindfHard`, and so on). -/
def sinH : Mathri.IR.ExHash := ⟨0x3056f64b#32, 8⟩
def cosH : Mathri.IR.ExHash := ⟨0xa71cfbb7#32, 6⟩
def tanH : Mathri.IR.ExHash := ⟨0xe12b65ef#32, 8⟩

def sindf_p0 : CertifiedDeg32 where
  which := .sin
  fn := dgFn W .sin (pfEx []) "mathri_sindf_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F32.Inst.sindf_p0"
  sound := dgFn_spec (ok_p0 .sin) _

def cosdf_p0 : CertifiedDeg32 where
  which := .cos
  fn := dgFn W .cos (pfEx []) "mathri_cosdf_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F32.Inst.cosdf_p0"
  sound := dgFn_spec (ok_p0 .cos) _

def tandf_p0 : CertifiedDeg32 where
  which := .tan
  fn := dgFn W .tan (pfEx []) "mathri_tandf_p0"
  p := some 0
  theorem_ := "Mathri.Special.Deg.F32.Inst.tandf_p0"
  sound := dgFn_spec (ok_p0 .tan) _

def sindf_cr : CertifiedDeg32 where
  which := .sin
  fn := dgFn W .sin (pfEx sindfHard) "mathri_sindf_cr" sinH
  p := none
  theorem_ := "Mathri.Special.Deg.F32.Inst.sindf_cr"
  axiom_ := some "Mathri.TMD.sindf_tmd"
  sound := dgFn_spec (p := none) ⟨inst, sn, cs, zero_ok, sin_hard_ok, sindf_tmd⟩ _

def cosdf_cr : CertifiedDeg32 where
  which := .cos
  fn := dgFn W .cos (pfEx cosdfHard) "mathri_cosdf_cr" cosH
  p := none
  theorem_ := "Mathri.Special.Deg.F32.Inst.cosdf_cr"
  axiom_ := some "Mathri.TMD.cosdf_tmd"
  sound := dgFn_spec (p := none) ⟨inst, sn, cs, zero_ok, cos_hard_ok, cosdf_tmd⟩ _

def tandf_cr : CertifiedDeg32 where
  which := .tan
  fn := dgFn W .tan (pfEx tandfHard) "mathri_tandf_cr" tanH
  p := none
  theorem_ := "Mathri.Special.Deg.F32.Inst.tandf_cr"
  axiom_ := some "Mathri.TMD.tandf_tmd"
  sound := dgFn_spec (p := none) ⟨inst, sn, cs, zero_ok, tan_hard_ok, tandf_tmd⟩ _

end Mathri.Special.Deg.F32.Inst
