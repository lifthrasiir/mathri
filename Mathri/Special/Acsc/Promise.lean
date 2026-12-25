/-
The `acscf` and `acsc` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Acsc.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Acsc

/-- The promise of `mathri_acscf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acscfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => AcscSpec32 f.run n

theorem acscfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acscfPromise f a → a.le b → acscfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acscf : Family IR.Fn1 where
  name := "acscf"
  progs := .f32
  promise := acscfPromise
  weaken := acscfPromise_weaken
  doc := "for every finite binary32 x with |x| >= 1, mathri_acscf_pN(x) is finite and within 2^N ulp
   of acsc(x) = asin(1/x); +-inf give +-0, |x| < 1 gives NaN, NaN gives NaN."
  noCR := some "the hardest cases of acscf to round have not been searched"

def ofAcscf (c : CertifiedAcscf) : Impl acscf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_acsc_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acscPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AcscSpec64 f.run n

theorem acscPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acscPromise f a → a.le b → acscPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acsc : Family IR.Fn1D where
  name := "acsc"
  progs := .f64
  promise := acscPromise
  weaken := acscPromise_weaken
  doc := "for every finite binary64 x with |x| >= 1, mathri_acsc_pN(x) is finite and within 2^N ulp
   of acsc(x) = asin(1/x); +-inf give +-0, |x| < 1 gives NaN, NaN gives NaN."
  noCR := some "the hardest cases of acsc to round have not been searched"

def ofAcsc (c : CertifiedAcsc) : Impl acsc := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Acsc
