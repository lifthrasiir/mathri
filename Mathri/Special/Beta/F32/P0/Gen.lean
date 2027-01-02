/-
`mathri_betaf_p0`: the binary32 `B(a, b)` within an ulp, with no axiom, with FMA (`certified`) or
without (`noFma`). For finite positive `a` and `b` with `a + b < 63/16` it is a product of three
polynomials from tables (`Mathri.Special.Beta.F32.rowFn`); other arguments go to a program that
calls the bodies of `mathri_tgamma_p0`, `mathri_exp_p0`, `mathri_log_p0` and `mathri_log1p_p0`.
-/
module

public import Mathri.Special.Beta.F32.Bound
public import Mathri.Special.Tgamma.F64.P0.Wide
public import Mathri.Exp.F64.Inst
public import Mathri.Log.F64.Inst
public import Mathri.Log1p.F64.P0.Inst
public import Mathri.Special.Beta.F32.RowSpec
public import Mathri.Special.Beta.F32.P0.Cert

@[expose] public section

namespace Mathri.Special.Beta.F32.P0.Gen

open Mathri.IR

theorem rows : Rows P0.gm P0.gw P0.rw where
  model := P0.gm_tm
  glen := by decide +kernel
  rlen := by decide +kernel
  gword := by decide +kernel
  rword := by decide +kernel
  g _ hk := P0.g_ok hk
  r _ hk := P0.r_ok hk

/-- The program for the other arguments, with FMA. -/
def rest : Fn2 := btfFn "mathri_betaf_p0" ⟨"tgamma_frame", "exp_frame", "log_frame", "log1p_frame"⟩
    (Tgamma.F64.P0.GenFree.wide false).fn Exp.F64.Inst.p0.fn Log.F64.Inst.p0.fn
    Log1p.F64.P0.Inst.log1p_p0.fn

theorem rest_spec : BetaSpec32 rest.run 0 :=
  btfFn_spec (Tgamma.F64.P0.GenFree.wide false).sound Exp.F64.Inst.p0.sound
    Log.F64.Inst.p0.sound Log1p.F64.P0.Inst.log1p_p0.sound _ _

/-- With FMA. -/
def certified : CertifiedBeta32 where
  fn := rowFn true P0.gw P0.rw "mathri_betaf_p0" "betaf_rest" rest
  p := 0
  theorem_ := "Mathri.Special.Beta.F32.P0.Gen.certified"
  sound := rowFn_spec rows _ _ _ _ rest_spec

/-- The program for the other arguments, without FMA. -/
def restNoFma : Fn2 := btfFn "mathri_betaf_p0" ⟨"tgamma_nf_frame", "exp_nf_frame", "log_nf_frame",
    "log1p_nf_frame"⟩
    Tgamma.F64.P0.GenFree.p0Wide.fn Exp.F64.Inst.p0NoFma.fn Log.F64.Inst.p0NoFma.fn
    Log1p.F64.P0.Inst.log1p_p0NoFma.fn

theorem restNoFma_spec : BetaSpec32 restNoFma.run 0 :=
  btfFn_spec Tgamma.F64.P0.GenFree.p0Wide.sound Exp.F64.Inst.p0NoFma.sound
    Log.F64.Inst.p0NoFma.sound Log1p.F64.P0.Inst.log1p_p0NoFma.sound _ _

/-- Without FMA. -/
def noFma : CertifiedBeta32 where
  fn := rowFn false P0.gw P0.rw "mathri_betaf_p0" "betaf_nf_rest" restNoFma
  p := 0
  theorem_ := "Mathri.Special.Beta.F32.P0.Gen.noFma"
  sound := rowFn_spec rows _ _ _ _ restNoFma_spec

end Mathri.Special.Beta.F32.P0.Gen
