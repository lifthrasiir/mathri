/-
The FMA-free `mathri_asinpif_p3` and `mathri_acospif_p3`: binary32 `asinpi` and `acospi` within
`2^3` ulp on every input in round-to-nearest, with no axiom: the kernels of the FMA-free
`mathri_asinf_p0` and `mathri_acosf_p0` (`Mathri.Atan.F32.P0.NoFma`, within `2^-26` of the
function, rounded to binary32 by the hardware's conversion, so faithful:
`1/2 + 2^25·2^-26 ≤ 2^0`) times `RN(1/π)`
(`Mathri.Atanpi.Pn.asinpifGK_spec`: `1.2734 + 1.688 ≤ 2^3`; the tiny and large branches are within
`2^1` ulp of the function before the scaling, `2^3` after it). Outside round-to-nearest the
registry runs the `cr` programs (`…_p3_any`).
-/
module

public import Mathri.Atanpi.F32.NoFmaShell
public import Mathri.Atanpi.F32.CrAlt
public import Mathri.Atan.F32.P0.NoFma
import Mathri.Atan.F32.P0.NoFma.SqKer

@[expose] public section

namespace Mathri.Atanpi.F32.P3.NoFma

open Mathri.IR Mathri.F64 Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan FloatLib.Floats
open Mathri.Atan.F32.P0.NoFma

/-! ## asinpif -/

noncomputable def asinK (ax : BitVec 32) : Binary32 := F64.rndF (sfAsinKG nfStep nfLast ax)

def asinKIR : Exp [.u32, .u32, .f32] .f32 := .rnd nfAsinKIR

theorem asinKIR_eval : KerIs asinKIR fun ax _ => asinK ax := fun ax ux x => by
  simp only [asinKIR, Exp.eval, Exp.evalP, nfAsinKIR_eval]
  rfl

theorem asinpif_hone : asinK 0x3f800000#32 * cInvPi = ExecFloat.Binary.ofNatBits 0x3f000000 := by
  decide +kernel

theorem asinpif_spec : AsinpiSpec32 (asinpifGK asinK) 3 :=
  asinpifGK_spec (N := 0) (M := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun x hx h1 h12 => by
      obtain ⟨hK, hb⟩ := nfAsinK_spec hx h1 h12
      obtain ⟨h0, h2⟩ := asin_bnd _ (abs_nonneg (F32.val x))
      exact nearK (N := 0) (c := 1 / 2 ^ 26) F32.rndF_near hK h0 h2 (by norm_num) (by norm_num)
        (by norm_num) (by rwa [one_div_mul_eq_div])) asinpif_hone

def asinpif_p3 : CertifiedAsinpif where
  fn := asinpifFn "mathri_asinpif_p3" asinKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.NoFma.asinpif_p3"
  sound := by
    rw [show (asinpifFn _ asinKIR).run = asinpifGK asinK from
      funext (asinpifFn_run asinKIR_eval _)]
    exact asinpif_spec

theorem asinpif_p3_any (m : Mathri.IR.Mode) :
    AsinpiSpec32 (asinpif_p3.fn.runAlt asinpifCr.fn m) 3 :=
  asinpif_alt asinpif_p3 asinpifCr asinpifCr_any (by decide) m

/-! ## acospif -/

noncomputable def acosK (_ux : BitVec 32) (ux : BitVec 32) : Binary32 :=
  F64.rndF (sfAcosKG nfStep nfLast ux)

def acosKIR : Exp [.u32, .u32, .f32] .f32 := .rnd nfAcosKIR

theorem acosKIR_eval (ux : BitVec 32) (x : Binary32) :
    acosKIR.eval (.cons (ux &&& 0x7fffffff#32) (.cons ux (.cons x .nil))) =
      acosK (ux &&& 0x7fffffff#32) ux := by
  simp only [acosKIR, Exp.eval, Exp.evalP, nfAcosKIR_eval]
  rfl

theorem acospif_spec : AcospiSpec32 (acospifGK acosK) 3 :=
  acospifGK_spec (N := 0) (M := 3) (by norm_num) (by norm_num) (by norm_num) fun x hx h1 => by
    obtain ⟨hK, hb⟩ := nfAcosK_spec hx h1
    obtain ⟨h0, h2⟩ := acos_bnd (F32.val x)
    exact nearK (N := 0) (c := 1 / 2 ^ 26) F32.rndF_near hK h0 h2 (by norm_num) (by norm_num)
      (by norm_num) (by rwa [one_div_mul_eq_div])

def acospif_p3 : CertifiedAcospif where
  fn := acospifFn "mathri_acospif_p3" acosKIR
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.NoFma.acospif_p3"
  sound := by
    rw [show (acospifFn _ acosKIR).run = acospifGK acosK from
      funext (acospifFn_run (fun ux x => acosKIR_eval ux x) _)]
    exact acospif_spec

theorem acospif_p3_any (m : Mathri.IR.Mode) :
    AcospiSpec32 (acospif_p3.fn.runAlt acospifCr.fn m) 3 :=
  acospif_alt acospif_p3 acospifCr acospifCr_any (by decide) m

end Mathri.Atanpi.F32.P3.NoFma
