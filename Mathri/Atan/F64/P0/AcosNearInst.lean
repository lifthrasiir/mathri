/-
`mathri_acos_p0_v`, `_p2_v`, `_p10_v` and `_p26_v`: the programs of the SPMD `acos` `_pN` with FMA
(`Mathri.Atan.F64.P0.SqInst.acos_p0`, `Mathri.Atan.F64.P2.Inst.acos_p2`, …) with the arm for small arguments up to
`2^-26` (`Mathri.Atan.acosNear64IRk`). The SPMD versions run them but on the Apple M4, where the test of the lanes for
that arm costs more on the other inputs.
-/
module

public import Mathri.Atan.F64.P0.AcosNear
public import Mathri.Atan.F64.P0.SqInst
public import Mathri.Atan.F64.P2.Inst
public import Mathri.Atan.F64.P10.Inst
public import Mathri.Atan.F64.P26.Inst

@[expose] public section

namespace Mathri.Atan.F64.P0.AcosNearInst

open Mathri.Atan

/-- `c` with the name `name`, when its program is `acos64IRk K`, with the wider arm. -/
def near (c : CertifiedAcos) (hp : 0 ≤ c.p) (K : (Γ : List IR.Ty) → IR.Exp (.f64 :: .u64 :: Γ) .f64)
    (e : c.fn.body = acos64IRk K) (name thm : String) : CertifiedAcos where
  fn := ⟨name, acosNear64IRk K⟩
  p := c.p
  theorem_ := thm
  sound := acosNear64_spec hp (by
    have h := c.sound
    have r : (⟨name, acos64IRk K⟩ : IR.Fn1D).run = c.fn.run := by unfold IR.Fn1D.run; rw [e]
    rw [r]; exact h)

/-- `mathri_acos_p0_v`. -/
def acos_p0 : CertifiedAcos :=
  near SqInst.acos_p0 (by decide) (fun _ => sqAcosKIR) rfl "mathri_acos_p0_v"
    "Mathri.Atan.F64.P0.AcosNearInst.acos_p0"

/-- `mathri_acos_p2_v`. -/
def acos_p2 : CertifiedAcos :=
  near F64.P2.Inst.acos_p2 (by decide)
    (fun _ => pnAcosKGIR false "acos_p2_tail" "asin_p2_poly" F64.P2.AsinPoly.peB) rfl "mathri_acos_p2_v"
    "Mathri.Atan.F64.P0.AcosNearInst.acos_p2"

/-- `mathri_acos_p10_v`. -/
def acos_p10 : CertifiedAcos :=
  near F64.P10.Inst.acos_p10 (by decide)
    (fun _ => pnAcosKGIR false "acos_p10_tail" "asin_p10_poly" F64.P10.AsinPoly.peB) rfl "mathri_acos_p10_v"
    "Mathri.Atan.F64.P0.AcosNearInst.acos_p10"

/-- `mathri_acos_p26_v`. -/
def acos_p26 : CertifiedAcos :=
  near F64.P26.Inst.acos_p26 (by decide)
    (fun _ => pnAcosKGIR false "acos_p26_tail" "asin_p26_poly" F64.P26.AsinPoly.peB) rfl "mathri_acos_p26_v"
    "Mathri.Atan.F64.P0.AcosNearInst.acos_p26"

end Mathri.Atan.F64.P0.AcosNearInst
