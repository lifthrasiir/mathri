/-
`mathri_sincos_p0`: the binary64 `sin` and `cos` of one argument, each faithful, on every input, with no
axiom. Out of the short path one program of both results (`Mathri.Sin.ahSinCosFn`) runs with FMA, and without the
whole programs behind `mathri_sin_p0` and `mathri_cos_p0`.
-/
module

public import Mathri.Special.Sincos.Spec
public import Mathri.Sin.F64.P0.SinCosPair
public import Mathri.Sin.F64.P0.NoFma.SinCos
public import Mathri.Sin.F64.P0.NoFma
public import Mathri.Cos.F64.P0.NoFma
public import Mathri.Sin.F64.ShortTable
import Mathri.Sin.F64.CR.FastTable
import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Special.Sincos.F64.P0.Gen

open Mathri.Sin Mathri.Sin.F64.TableData

def p0 : Certified64 where
  fn := sinCosPairFn "mathri_sincos_p0" T.ws "sincos_p0_full" (ahSinCosFn T.ws false "mathri_sincos_p0_full")
  theorem_ := "Mathri.Special.Sincos.F64.P0.Gen.p0"
  sound := by
    rw [funext (sinCosPairFn_run _ _ _ _)]
    have h : SinCosSpec64 (ahSinCosFn T.ws false "mathri_sincos_p0_full").run 0 := by
      have e : (ahSinCosFn T.ws false "mathri_sincos_p0_full").run = ahSinCos T.ws false .nearest := funext fun x => by
        rw [← ahSinCosFn_runM T.ws false "mathri_sincos_p0_full", Mathri.IR.Fn1DI.runM_nearest]
      rw [e]
      exact ahSinCos_spec T_ok d1TabCR_ok ahTurn_ok (.inr ⟨rfl, rfl⟩)
    exact sinCosF_spec T_sh h.1 h.2

def p0NoFma : Certified64 where
  fn := sinCosNFn "mathri_sincos_p0" T.ws "sin_p0_nf_full" "cos_p0_nf_full" Sin.F64.P0.NoFma.full.fn
    Cos.F64.P0.NoFma.full.fn
  theorem_ := "Mathri.Special.Sincos.F64.P0.Gen.p0NoFma"
  sound := by
    rw [funext (sinCosNFn_run _ _ _ _ _ _)]
    exact sinCosNF_spec T_sh Sin.F64.P0.NoFma.full.sound Cos.F64.P0.NoFma.full.sound

end Mathri.Special.Sincos.F64.P0.Gen
