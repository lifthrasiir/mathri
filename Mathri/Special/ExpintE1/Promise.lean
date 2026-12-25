/-
The `expint_e1f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.ExpintE1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.ExpintE1

/-- The promise of `mathri_expint_e1f_<acc>`. -/
def expintE1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => ExpintE1Spec32 f.run n

theorem expintE1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, expintE1fPromise f a → a.le b → expintE1fPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 => F32.close_mono (h.1 x hx h0) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def expintE1f : Family IR.Fn1 where
  name := "expint_e1f"
  progs := .f32
  promise := expintE1fPromise
  weaken := expintE1fPromise_weaken
  doc := "expint_e1(x) = E1(x) = integral of exp(-t)/t from x to inf. For every finite binary32
   x > 0, mathri_expint_e1f_pN(x) is within 2^N ulp of expint_e1(x); +-0 give +inf, +inf gives +0,
   x < 0 and NaN give NaN."
  noCR := some "no search of the hard cases of expint_e1f was made"

def ofExpintE1f (c : CertifiedExpintE1f) : Impl expintE1f :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.ExpintE1
