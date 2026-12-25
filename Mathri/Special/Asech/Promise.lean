/-
The `asechf` and `asech` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Asech.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Asech

/-- The promise of `mathri_asechf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def asechfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => AsechSpec32 f.run n

theorem asechfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asechfPromise f a → a.le b → asechfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F32.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asechf : Family IR.Fn1 where
  name := "asechf"
  progs := .f32
  promise := asechfPromise
  weaken := asechfPromise_weaken
  doc := "for every finite binary32 0 < x < 1, mathri_asechf_pN(x) is finite and within 2^N ulp of
   asech(x) = acosh(1/x); 1 gives +0, +-0 give +inf, every other input (x < 0, x > 1, the
   infinities, NaN) gives NaN."
  noCR := some "the hardest cases of asechf to round have not been searched"

def ofAsechf (c : CertifiedAsechf) : Impl asechf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_asech_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def asechPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AsechSpec64 f.run n

theorem asechPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asechPromise f a → a.le b → asechPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F64.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asech : Family IR.Fn1D where
  name := "asech"
  progs := .f64
  promise := asechPromise
  weaken := asechPromise_weaken
  doc := "for every finite binary64 0 < x < 1, mathri_asech_pN(x) is finite and within 2^N ulp of
   asech(x) = acosh(1/x); 1 gives +0, +-0 give +inf, every other input (x < 0, x > 1, the
   infinities, NaN) gives NaN."
  noCR := some "the hardest cases of asech to round have not been searched"

def ofAsech (c : CertifiedAsech) : Impl asech := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Asech
