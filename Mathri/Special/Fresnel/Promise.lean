/-
The `fresnel_sf` and `fresnel_cf` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Fresnel.Spec
public import Mathri.Promise
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Fresnel

open FloatLib.Floats in
/-- Correct rounding to nearest-even, and the special inputs; no program promises it. -/
def FresnelSpec32CR (c : Bool) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.Fin32 (f x) ∧
    F32.val (f x) = Formats.BinaryInterchange.Model.roundAt F32.fmt (fresnel c (F32.val x))) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f F32.inf32 = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
  f F32.ninf32 = ExecFloat.Binary.ofNatBits 0xbf000000 ∧
  (∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → f x = x)

/-- The promise of `mathri_fresnel_{s,c}f_<acc>`; there is no `_cr`. -/
def fresnelPromise (c : Bool) (f : IR.Fn1) : Acc → Prop
  | .cr => FresnelSpec32CR c f.run
  | .p n => FresnelSpec32 c f.run n

theorem fresnelPromise_weaken {c : Bool} {f : IR.Fn1} :
    ∀ {a b : Acc}, fresnelPromise c f a → a.le b → fresnelPromise c f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx => F32.close_of_rn (h.1 x hx) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

/-- The family of `S` (`false`) or `C` (`true`). -/
def fresnelf (c : Bool) : Family IR.Fn1 where
  name := if c then "fresnel_cf" else "fresnel_sf"
  progs := .f32
  promise := fresnelPromise c
  weaken := fresnelPromise_weaken
  doc := if c then
    "C(x) = integral of cos(pi*t^2/2) from 0 to x, a Fresnel integral: for every finite binary32 x,
   mathri_fresnel_cf_pN(x) is within 2^N ulp of C(x); +-0 give +-0, +-inf give +-1/2, NaN gives NaN."
  else
    "S(x) = integral of sin(pi*t^2/2) from 0 to x, a Fresnel integral: for every finite binary32 x,
   mathri_fresnel_sf_pN(x) is within 2^N ulp of S(x); +-0 give +-0, +-inf give +-1/2, NaN gives NaN."
  noCR := some "no search of the hardest cases of the Fresnel integrals to round exists"

def ofFresnel (c : Bool) (f : CertifiedFresnel c) : Impl (fresnelf c) :=
  ⟨f.fn, .p f.p, f.theorem_, none, f.sound, none⟩

end Mathri.Special.Fresnel
