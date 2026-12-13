/-
The binary64 `atan`, `asin` and `acos` p0 (`Mathri.Atan.F64.Fn`) on the core of
`Mathri.Atan.F64.P0.Data`: `mathri_<f>_p0`, faithful with no axiom: with
FMA, and without (`…NoFma`), each with the program its SPMD versions run (`…_spmd`).
-/
module

public import Mathri.Atan.F64.P0.Core
public import Mathri.Atan.F64.P0.Data
public import Mathri.Atan.F64.P0.FnRun
public import Mathri.Atan.F64.P0.SpecAtan
public import Mathri.Atan.F64.P0.SpecAsin
public import Mathri.Atan.F64.P0.SpecAcos

@[expose] public section

namespace Mathri.Atan.F64.P0.Inst

open Mathri.Atan Mathri.F64 Mathri.Atan.F64.P0.Data

/-- The core of the data meets its contract. -/
theorem ker : A64KerOK W := fun _ _ a b c d e => a64Ker_spec inst a b c d e

/-- `mathri_atan_p0` with FMA: the scalar program. -/
def atan_p0 : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64IR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64IR true W⟩ : IR.Fn1D).run = atan64F true W :=
      funext (atan64IR_eval W)
    rw [h]; exact atan64F_faithful ker

/-- `mathri_atan_p0` with FMA: the program of the SPMD versions (one core). -/
def atan_p0_spmd : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64VIR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0_spmd"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64VIR true W⟩ : IR.Fn1D).run = atan64F true W :=
      funext (atan64VIR_eval W)
    rw [h]; exact atan64F_faithful ker

/-- `mathri_atan_p0` without FMA: the scalar program. -/
def atan_p0NoFma : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64IR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0NoFma"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64IR false W⟩ : IR.Fn1D).run = atan64F false W :=
      funext (atan64IR_eval W)
    rw [h]; exact atan64F_faithful ker

/-- `mathri_atan_p0` without FMA: the program of the SPMD versions (one core). -/
def atan_p0NoFma_spmd : CertifiedAtan where
  fn := ⟨"mathri_atan_p0", atan64VIR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.atan_p0NoFma_spmd"
  sound := by
    have h : (⟨"mathri_atan_p0", atan64VIR false W⟩ : IR.Fn1D).run = atan64F false W :=
      funext (atan64VIR_eval W)
    rw [h]; exact atan64F_faithful ker

/-- `mathri_asin_p0` with FMA: the scalar program. -/
def asin_p0 : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64IR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64IR true W⟩ : IR.Fn1D).run = asin64F true W :=
      funext (asin64IR_eval W)
    rw [h]; exact asin64F_faithful ker

/-- `mathri_asin_p0` with FMA: the program of the SPMD versions (one core). -/
def asin_p0_spmd : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64VIR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0_spmd"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64VIR true W⟩ : IR.Fn1D).run = asin64F true W :=
      funext (asin64VIR_eval W)
    rw [h]; exact asin64F_faithful ker

/-- `mathri_asin_p0` without FMA: the scalar program. -/
def asin_p0NoFma : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64IR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0NoFma"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64IR false W⟩ : IR.Fn1D).run = asin64F false W :=
      funext (asin64IR_eval W)
    rw [h]; exact asin64F_faithful ker

/-- `mathri_asin_p0` without FMA: the program of the SPMD versions (one core). -/
def asin_p0NoFma_spmd : CertifiedAsin where
  fn := ⟨"mathri_asin_p0", asin64VIR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.asin_p0NoFma_spmd"
  sound := by
    have h : (⟨"mathri_asin_p0", asin64VIR false W⟩ : IR.Fn1D).run = asin64F false W :=
      funext (asin64VIR_eval W)
    rw [h]; exact asin64F_faithful ker

/-- `mathri_acos_p0` with FMA: the scalar program. -/
def acos_p0 : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64IR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64IR true W⟩ : IR.Fn1D).run = acos64F true W :=
      funext (acos64IR_eval W)
    rw [h]; exact acos64F_faithful ker

/-- `mathri_acos_p0` with FMA: the program of the SPMD versions (one core). -/
def acos_p0_spmd : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64VIR true W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0_spmd"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64VIR true W⟩ : IR.Fn1D).run = acos64F true W :=
      funext (acos64VIR_eval W)
    rw [h]; exact acos64F_faithful ker

/-- `mathri_acos_p0` without FMA: the scalar program. -/
def acos_p0NoFma : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64IR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0NoFma"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64IR false W⟩ : IR.Fn1D).run = acos64F false W :=
      funext (acos64IR_eval W)
    rw [h]; exact acos64F_faithful ker

/-- `mathri_acos_p0` without FMA: the program of the SPMD versions (one core). -/
def acos_p0NoFma_spmd : CertifiedAcos where
  fn := ⟨"mathri_acos_p0", acos64VIR false W⟩
  p := 0
  theorem_ := "Mathri.Atan.F64.P0.Inst.acos_p0NoFma_spmd"
  sound := by
    have h : (⟨"mathri_acos_p0", acos64VIR false W⟩ : IR.Fn1D).run = acos64F false W :=
      funext (acos64VIR_eval W)
    rw [h]; exact acos64F_faithful ker

end Mathri.Atan.F64.P0.Inst
