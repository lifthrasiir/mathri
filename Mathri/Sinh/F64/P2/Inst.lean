/-
The binary64 `cosh_p2`, `sinh_p2` and `tanh_p2` (`Mathri.Sinh.F64.P2.Fn`) on `exp_p1`'s reduction
and table (`Mathri.Exp.F64.Inst.E1`) and the words of `Mathri.Sinh.F64.P2.Data`: within 4 ulp with
no axiom, `p0` off the paths. The programs need FMA.
-/
module

public import Mathri.Sinh.F64.P2.Cosh
public import Mathri.Sinh.F64.P2.Sinh
public import Mathri.Sinh.F64.P2.Tanh
import Mathri.Sinh.F64.P2.PadeApprox
public import Mathri.Sinh.F64.P0.GenTanh
public import Mathri.Sinh.F64.P2.Data
public import Mathri.Sinh.F64.Inst

@[expose] public section

namespace Mathri.Sinh.F64.P2.Inst

open Mathri.Sinh Mathri.Sinh.F64.P2.Data

/-- The kernel's obligations. -/
theorem ker : H2KerInst W (3248660424278399 / 8796093022208 : ℚ) 6243314768165359
    (7525737178955839 / 83076749736557242056487941267521536 : ℚ)
    (6004799503160661 / 36028797018963968 : ℚ) (6004799503160661 / 144115188075855872 : ℚ) vC5 where
  p1 := Mathri.Exp.F64.Inst.inst1
  c5d := by decide +kernel
  c5 := by unfold vC5; norm_num [abs_le]

/-- `cosh` within 4 ulp. -/
def cosh_p2 : CertifiedCosh where
  fn := h2CoshFn W Mathri.Sinh.F64.Inst.cosh_p0.fn "mathri_cosh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.Inst.cosh_p2"
  sound := h2CoshFn_spec ker Mathri.Sinh.F64.Inst.cosh_p0.sound _

/-- The obligations of `sinh`'s coefficients. -/
theorem sh : H2ShInst W vS3 vS5 vS7 vS9 vS11 vS13 where
  dec := by decide +kernel
  c3 := by unfold vS3; norm_num [abs_le]
  c5 := by unfold vS5; norm_num [abs_le]
  c7 := by unfold vS7; norm_num [abs_le]
  c9 := by unfold vS9; norm_num [abs_le]
  c11 := by unfold vS11; norm_num [abs_le]
  c13 := by unfold vS13; norm_num [abs_le]

/-- `sinh` within 4 ulp. -/
def sinh_p2 : CertifiedSinh where
  fn := h2SinhFn W Mathri.Sinh.F64.Inst.sinh_p0.fn "mathri_sinh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.Inst.sinh_p2"
  sound := h2SinhFn_spec ker sh Mathri.Sinh.F64.Inst.sinh_p0.sound _

/-- The obligations of `tanh`'s approximant. -/
theorem th : H2ThInst W vP0 vP1 vP2 vP3 vD1 vD2 vD3 vD4 where
  dec := by decide +kernel
  b := by unfold vP0 vP1 vP2 vP3 vD1 vD2 vD3 vD4; norm_num [abs_le]
  approx := fun a h0 h1 => by
    have := h2_pade_approx h0 h1
    simp only [hb, Mathri.Sinh.F64.P2.PadeCert.Pl, Mathri.Sinh.F64.P2.PadeCert.Dl, mul_zero,
      add_zero] at this
    simpa [h2Ph, h2Dh] using this

/-- `tanh` within 4 ulp. -/
def tanh_p2 : CertifiedTanh where
  fn := h2TanhFn W Mathri.Sinh.F64.P0.GenTanh.tanh_p0.fn "mathri_tanh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.Inst.tanh_p2"
  sound := h2TanhFn_spec Mathri.Exp.F64.Inst.inst1 th Mathri.Sinh.F64.P0.GenTanh.tanh_p0.sound _

end Mathri.Sinh.F64.P2.Inst
