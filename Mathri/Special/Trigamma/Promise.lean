/-
The `trigammaf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Trigamma.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Trigamma

/-- The promise of `mathri_trigammaf_<acc>`: no program is correctly rounded. -/
def trigammafPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => TrigammaSpec32 f.run n

theorem trigammafPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, trigammafPromise f a → a.le b → trigammafPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 =>
      ⟨fun hv => F32.close_mono ((h.1 x hx h0).1 hv) hmn, (h.1 x hx h0).2⟩, h.2⟩
  | .p _, .cr, _, h => h.elim

def trigammaf : Family IR.Fn1 where
  name := "trigammaf"
  progs := .f32
  promise := trigammafPromise
  weaken := trigammafPromise_weaken
  noCR := some "no search of the hardest cases of trigamma has been run"
  doc := "for every finite binary32 x > 0, mathri_trigammaf_pN(x) is within 2^N ulp of trigamma(x),
   the sum of 1/(x + n)^2 over n >= 0, up to the largest finite binary32 and +inf or that value past
   it (x <= 2^-64); +-0 give +inf, +inf gives +0. Negative x are not supported: x < 0, -inf and NaN
   give NaN."

def ofTrigammaf (c : CertifiedTrigammaf) : Impl trigammaf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Trigamma
