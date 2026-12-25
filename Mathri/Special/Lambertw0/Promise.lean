/-
The `lambertw0f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Lambertw0.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lambertw0

/-- The promise of `mathri_lambertw0f_<acc>`. -/
def lambertw0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Lambertw0Spec32CR f.run
  | .p n => Lambertw0Spec32 f.run n

theorem lambertw0fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, lambertw0fPromise f a → a.le b → lambertw0fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 => F32.close_of_rn (h.1 x hx h0) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F32.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def lambertw0f : Family IR.Fn1 where
  name := "lambertw0f"
  progs := .f32
  promise := lambertw0fPromise
  weaken := lambertw0fPromise_weaken
  noCR := some "no search has decided the hard cases"
  doc := "for every finite binary32 x >= -1/e, mathri_lambertw0f_pN(x) is finite and within 2^N ulp of
   W0(x), the y >= -1 with y e^y = x; +-0 give +-0, +inf gives +inf, x < -1/e, -inf and NaN
   give NaN."

def ofLambertw0f (c : CertifiedLambertw0f) : Impl lambertw0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lambertw0
