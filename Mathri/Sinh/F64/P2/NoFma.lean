/-
The FMA-free binary64 `cosh_p2`, `sinh_p2` and `tanh_p2` (`Mathri.Sinh.F64.P2.NoFma.Fn`): the
programs of `Mathri.Sinh.F64.P2.Inst` with each FMA replaced by a product and a sum, on the
reduction of `exp_p1` without FMA (`Mathri.Exp.F64.Inst.E1n`), and `tanh`'s exponential path on
`exp_p1`'s fast path without FMA. Each is within 4 ulp with no axiom, as with FMA, the FMA-free
`p0` off the paths (`Mathri.Sinh.F64.NoFma`).
-/
module

public import Mathri.Sinh.F64.P2.NoFma.Cosh
public import Mathri.Sinh.F64.P2.NoFma.Sinh
public import Mathri.Sinh.F64.P2.NoFma.Tanh
public import Mathri.Sinh.F64.P2.Data
public import Mathri.Sinh.F64.NoFma
public import Mathri.Exp.F64.Inst
import Mathri.Sinh.F64.P2.PadeApprox

@[expose] public section

namespace Mathri.Sinh.F64.P2.NoFma

open Mathri.Sinh Mathri.Sinh.F64.P2.Data

/-- The words of `Mathri.Sinh.F64.P2.Data` on the reduction of `exp_p1` without FMA. -/
def Wn : H2Words := { W with V := Mathri.Exp.F64.Inst.E1n }

/-- The kernel's obligations. -/
theorem ker : H2nKerInst Wn (3248660424278399 / 8796093022208 : ℚ) 744261118
    (-3250300606318355 / 19807040628566084398385987584 : ℚ) vC5 where
  p1 := Mathri.Exp.F64.Inst.inst1n
  c5d := by decide +kernel
  c5 := by unfold vC5; norm_num [abs_le]

/-- `cosh` within 4 ulp without FMA. -/
def cosh_p2NoFma : CertifiedCosh where
  fn := h2nCoshFn Wn Mathri.Sinh.F64.NoFma.cosh_p0NoFma.fn "mathri_cosh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.NoFma.cosh_p2NoFma"
  sound := h2nCoshFn_spec ker Mathri.Sinh.F64.NoFma.cosh_p0NoFma.sound _

/-- The obligations of `sinh`'s coefficients. -/
theorem sh : H2ShInst Wn vS3 vS5 vS7 vS9 vS11 vS13 where
  dec := by decide +kernel
  c3 := by unfold vS3; norm_num [abs_le]
  c5 := by unfold vS5; norm_num [abs_le]
  c7 := by unfold vS7; norm_num [abs_le]
  c9 := by unfold vS9; norm_num [abs_le]
  c11 := by unfold vS11; norm_num [abs_le]
  c13 := by unfold vS13; norm_num [abs_le]

/-- `sinh` within 4 ulp without FMA. -/
def sinh_p2NoFma : CertifiedSinh where
  fn := h2nSinhFn Wn Mathri.Sinh.F64.NoFma.sinh_p0NoFma.fn "mathri_sinh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.NoFma.sinh_p2NoFma"
  sound := h2nSinhFn_spec ker sh Mathri.Sinh.F64.NoFma.sinh_p0NoFma.sound _

/-- The obligations of `tanh`'s approximant. -/
theorem th : H2ThInst Wn vP0 vP1 vP2 vP3 vD1 vD2 vD3 vD4 where
  dec := by decide +kernel
  b := by unfold vP0 vP1 vP2 vP3 vD1 vD2 vD3 vD4; norm_num [abs_le]
  approx := fun a h0 h1 => by
    have := h2_pade_approx h0 h1
    simp only [hb, Mathri.Sinh.F64.P2.PadeCert.Pl, Mathri.Sinh.F64.P2.PadeCert.Dl, mul_zero,
      add_zero] at this
    simpa [h2Ph, h2Dh] using this

/-- `tanh` within 4 ulp without FMA. -/
def tanh_p2NoFma : CertifiedTanh where
  fn := h2nTanhFn Wn Mathri.Sinh.F64.NoFma.tanh_p0NoFma.fn "mathri_tanh_p2"
  p := 2
  theorem_ := "Mathri.Sinh.F64.P2.NoFma.tanh_p2NoFma"
  sound := h2nTanhFn_spec Mathri.Exp.F64.Inst.inst1n th
    Mathri.Sinh.F64.NoFma.tanh_p0NoFma.sound _

end Mathri.Sinh.F64.P2.NoFma
