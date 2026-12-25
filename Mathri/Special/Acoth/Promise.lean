/-
The `acothf` and `acoth` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Acoth.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Acoth

/-- The promise of `mathri_acothf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acothfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => AcothSpec32 f.run n

theorem acothfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acothfPromise f a → a.le b → acothfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acothf : Family IR.Fn1 where
  name := "acothf"
  progs := .f32
  promise := acothfPromise
  weaken := acothfPromise_weaken
  doc := "for every finite binary32 x with |x| > 1, mathri_acothf_pN(x) is finite and within 2^N ulp
   of acoth(x) = atanh(1/x); +-1 give +-inf, +-inf give +-0, |x| < 1 gives NaN, NaN gives NaN."
  noCR := some "the hardest cases of acothf to round have not been searched"

def ofAcothf (c : CertifiedAcothf) : Impl acothf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_acoth_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acothPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AcothSpec64 f.run n

theorem acothPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acothPromise f a → a.le b → acothPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acoth : Family IR.Fn1D where
  name := "acoth"
  progs := .f64
  promise := acothPromise
  weaken := acothPromise_weaken
  doc := "for every finite binary64 x with |x| > 1, mathri_acoth_pN(x) is finite and within 2^N ulp
   of acoth(x) = atanh(1/x); +-1 give +-inf, +-inf give +-0, |x| < 1 gives NaN, NaN gives NaN."
  noCR := some "the hardest cases of acoth to round have not been searched"

def ofAcoth (c : CertifiedAcoth) : Impl acoth := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Acoth
