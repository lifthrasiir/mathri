/-
The binary64 powers within `2^12` ulp (`Mathri.Pow.powG`, `Mathri.Pow.powrG`, `Mathri.Pow.pownG`)
on the cores `pqMagW` and `pqnMagW`: the fast path of `log2_p1` (`Mathri.Log2.F64.P1.Data.P2`) and
`exp2_p1` (`Mathri.Exp2.F64.P1.Data.T`): `mathri_pow_p12`, `mathri_powr_p12` and `mathri_pown_p12`,
with no axiom. `pown` runs p0's core (`Mathri.Log2.F64.Data.W`, `Mathri.Exp2.F64.Data.W`) for
`|n| > 2^53`.

The programs need FMA. Without it, the variants (`pow_p12NoFma`, …) are p0's FMA-free programs
under the `p12` names (within an ulp, so within `2^12` ulp).
-/
module

public import Mathri.Pow.F64.P12.Core
public import Mathri.Pow.F64.P0.Inst
public import Mathri.Log2.F64.P1.Data
public import Mathri.Exp2.F64.Inst

@[expose] public section

namespace Mathri.Pow.F64.P12.Inst

open Mathri.Pow Mathri.IR

/-- `exp2_p1` within 2 ulp. -/
theorem exp2P1 : Exp2.Exp2Spec64 (Exp2.e64p1F Exp2.F64.Data.W Exp2.F64.P1.Data.T) 1 := by
  have h := Exp2.e64p1Fn_spec Exp2.F64.Inst.ker Exp2.F64.Inst.instP1 ""
  rwa [show (Exp2.e64p1Fn Exp2.F64.Data.W Exp2.F64.P1.Data.T "").run =
    Exp2.e64p1F Exp2.F64.Data.W Exp2.F64.P1.Data.T from funext (Exp2.e64p1Fn_run _ _ _)] at h

/-- The core, as the C function `pow_core_p12`. -/
def mag {Γ : List Ty} (ax : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .u64 :=
  pqCallIR Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T ax y

theorem mag_ok : PdMagOK mag (pqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T) :=
  pqCallIR_ok _ _ _

/-- `pown`'s core, as the C function `pown_core_p12`. -/
def magN {Γ : List Ty} (ax : Exp Γ .u64) (n : Exp Γ .u64) : Exp Γ .u64 :=
  pqnCallIR Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W Exp2.F64.Data.W
    ax n

theorem magN_ok : PnMagOK magN (pqnMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T
    Log2.F64.Data.W Exp2.F64.Data.W) :=
  pqnCallIR_ok _ _ _ _ _

/-- `mathri_pow_p12`. -/
def pow_p12 : CertifiedPow where
  fn := ⟨"mathri_pow_p12", powIR mag⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.pow_p12"
  sound := by
    have h : (⟨"mathri_pow_p12", powIR mag⟩ : Fn2D).run =
        powG (pqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T) :=
      funext fun x => funext fun y => powIR_eval mag_ok x y
    rw [h]
    exact Mathri.Pow.pow_p12 Log2.F64.P1.Data.inst2 exp2P1
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

/-- `mathri_powr_p12`. -/
def powr_p12 : CertifiedPowr where
  fn := ⟨"mathri_powr_p12", powrIR mag⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.powr_p12"
  sound := by
    have h : (⟨"mathri_powr_p12", powrIR mag⟩ : Fn2D).run =
        powrG (pqMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T) :=
      funext fun x => funext fun y => powrIR_eval mag_ok x y
    rw [h]
    exact Mathri.Pow.powr_p12 Log2.F64.P1.Data.inst2 exp2P1
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

/-- `mathri_pown_p12`. -/
def pown_p12 : CertifiedPown where
  fn := ⟨"mathri_pown_p12", pownIR magN⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.pown_p12"
  sound := by
    have h : (⟨"mathri_pown_p12", pownIR magN⟩ : Fn2ND).run =
        pownG (pqnMagW Log2.F64.P1.Data.P2 Exp2.F64.Data.W Exp2.F64.P1.Data.T Log2.F64.Data.W
          Exp2.F64.Data.W) :=
      funext fun x => funext fun n => pownIR_eval magN_ok x n
    rw [h]
    exact Mathri.Pow.pown_p12 Log2.F64.P1.Data.inst2 exp2P1 Log2.F64.Inst.inst Exp2.F64.Inst.inst
  noFail _ _ := Exp.failsP_of_hasFail _ _ (by decide +kernel) _

/-! ## Without FMA: p0's programs -/

/-- `mathri_pow_p12` without FMA: `mathri_pow_p0`'s FMA-free program. -/
def pow_p12NoFma : CertifiedPow where
  fn := ⟨"mathri_pow_p12", (P0.Inst.powP0 true "").fn.body⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.pow_p12NoFma"
  sound := by
    have h := (P0.Inst.powP0 true "").sound
    exact ⟨fun x y hd => close64_mono (h.1 x y hd) (by decide), h.2⟩
  noFail := (P0.Inst.powP0 true "").noFail

/-- `mathri_powr_p12` without FMA: `mathri_powr_p0`'s FMA-free program. -/
def powr_p12NoFma : CertifiedPowr where
  fn := ⟨"mathri_powr_p12", (P0.Inst.powrP0 true "").fn.body⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.powr_p12NoFma"
  sound := by
    have h := (P0.Inst.powrP0 true "").sound
    exact ⟨fun x y hd => close64_mono (h.1 x y hd) (by decide), h.2⟩
  noFail := (P0.Inst.powrP0 true "").noFail

/-- `mathri_pown_p12` without FMA: `mathri_pown_p0`'s FMA-free program. -/
def pown_p12NoFma : CertifiedPown where
  fn := ⟨"mathri_pown_p12", (P0.Inst.pownP0 true "").fn.body⟩
  p := 12
  theorem_ := "Mathri.Pow.F64.P12.Inst.pown_p12NoFma"
  sound := by
    have h := (P0.Inst.pownP0 true "").sound
    exact ⟨fun x n hf h0 => close64_mono (h.1 x n hf h0) (by decide), h.2⟩
  noFail := (P0.Inst.pownP0 true "").noFail

end Mathri.Pow.F64.P12.Inst
