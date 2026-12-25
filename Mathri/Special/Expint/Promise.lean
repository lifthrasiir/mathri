/-
The `expintf` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Expint.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Expint

/-- The promise of `mathri_expintf_<acc>`. -/
def expintfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => ExpintSpec32 f.run n

theorem expintfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, expintfPromise f a → a.le b → expintfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 hl => F32.close_mono (h.1 x hx h0 hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expintf : Family IR.Fn1 where
  name := "expintf"
  progs := .f32
  promise := expintfPromise
  weaken := expintfPromise_weaken
  doc := "expint(x) = Ei(x) = principal value of the integral of exp(t)/t from -inf to x. For every
   finite binary32 x != 0 with expint(x) < 2^128 (x < 93.2471...), mathri_expintf_pN(x) is finite and
   within 2^N ulp of expint(x); above, the result is +inf; +-0 give -inf, -inf gives -0, +inf gives
   +inf, NaN gives NaN."
  noCR := some "no search of the hard cases of expintf was made"

def ofExpintf (c : CertifiedExpintf) : Impl expintf :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Expint
