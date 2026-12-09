/-
The binary64 `atan`, `asin` and `acos` p0 (`Mathri.Atan.F64.Fn`) on the core of
`Mathri.Atan.F64.P0.Data`: `mathri_<f>_p0`, faithful with no axiom, and the
programs its SPMD versions run (`_spmd`). The programs have no FMA.
-/
import Mathri.Atan.F64.P0.Core
import Mathri.Atan.F64.P0.Data
import Mathri.Atan.F64.P0.FnRun
import Mathri.Atan.F64.P0.SpecAtan
import Mathri.Atan.F64.P0.SpecAsin
import Mathri.Atan.F64.P0.SpecAcos

namespace Mathri.Atan.F64.P0.Inst

open Mathri.Atan Mathri.F64 Mathri.Atan.F64.P0.Data

/-- The core of the data meets its contract. -/
theorem ker : A64KerOK W := fun _ _ a b c d e => a64Ker_spec inst a b c d e

def atan_p0 : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64IR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64IR W⟩ : IR.Fn1D).run = atan64F W :=
      funext (atan64IR_eval W)
    rw [h]; exact atan64F_faithful ker

def asin_p0 : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64IR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64IR W⟩ : IR.Fn1D).run = asin64F W :=
      funext (asin64IR_eval W)
    rw [h]; exact asin64F_faithful ker

def acos_p0 : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64IR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64IR W⟩ : IR.Fn1D).run = acos64F W :=
      funext (acos64IR_eval W)
    rw [h]; exact acos64F_faithful ker

/-- `mathri_atan_p0` for the SPMD versions: one core (`atan64VIR`). -/
def atan_p0_spmd : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64VIR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0_spmd"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64VIR W⟩ : IR.Fn1D).run = atan64F W :=
      funext (atan64VIR_eval W)
    rw [h]; exact atan64F_faithful ker

/-- `mathri_asin_p0` for the SPMD versions: one core (`asin64VIR`). -/
def asin_p0_spmd : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64VIR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0_spmd"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64VIR W⟩ : IR.Fn1D).run = asin64F W :=
      funext (asin64VIR_eval W)
    rw [h]; exact asin64F_faithful ker

/-- `mathri_acos_p0` for the SPMD versions: one core (`acos64VIR`). -/
def acos_p0_spmd : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64VIR W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0_spmd"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64VIR W⟩ : IR.Fn1D).run = acos64F W :=
      funext (acos64VIR_eval W)
    rw [h]; exact acos64F_faithful ker

end Mathri.Atan.F64.P0.Inst
