/-
`mathri_fresnel_sf_p0` and `mathri_fresnel_cf_p0` (docs/fresnelf.md): the binary32 Fresnel integrals
within an ulp, with no axiom (`Mathri.Special.Fresnel.fresF_spec`). No FMA: they serve both ladders.
-/
module

public import Mathri.Special.Fresnel.F32.P0.Spec
public import Mathri.Special.Fresnel.Promise

@[expose] public section

namespace Mathri.Special.Fresnel.F32.P0.Inst

/-- `mathri_fresnel_sf_p0`. -/
def s : CertifiedFresnel false where
  fn := fresFn Mathri.Sin.F32.CR.Gen.W (words false) false "mathri_fresnel_sf_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F32.P0.Inst.s"
  sound := by
    rw [show (fresFn Mathri.Sin.F32.CR.Gen.W (words false) false "mathri_fresnel_sf_p0").run = _ from
      funext fun x => ((Mathri.IR.Fn1.runM_nearest _ x).symm.trans
        (fresFn_runM .nearest _ _ false _ x))]
    exact fresF_spec false

/-- `mathri_fresnel_cf_p0`. -/
def c : CertifiedFresnel true where
  fn := fresFn Mathri.Sin.F32.CR.Gen.W (words true) true "mathri_fresnel_cf_p0"
  p := 0
  theorem_ := "Mathri.Special.Fresnel.F32.P0.Inst.c"
  sound := by
    rw [show (fresFn Mathri.Sin.F32.CR.Gen.W (words true) true "mathri_fresnel_cf_p0").run = _ from
      funext fun x => ((Mathri.IR.Fn1.runM_nearest _ x).symm.trans
        (fresFn_runM .nearest _ _ true _ x))]
    exact fresF_spec true

end Mathri.Special.Fresnel.F32.P0.Inst
