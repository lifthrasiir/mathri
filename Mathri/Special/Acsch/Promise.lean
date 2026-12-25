/-
The `acschf` and `acsch` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Acsch.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Acsch

/-- The promise of `mathri_acschf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acschfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => AcschSpec32 f.run n

theorem acschfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, acschfPromise f a → a.le b → acschfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acschf : Family IR.Fn1 where
  name := "acschf"
  progs := .f32
  promise := acschfPromise
  weaken := acschfPromise_weaken
  doc := "for every finite binary32 x != 0, mathri_acschf_pN(x) is finite and within 2^N ulp of
   acsch(x) = asinh(1/x); +-0 give +-inf, +-inf give +-0, NaN gives NaN."
  noCR := some "the hardest cases of acschf to round have not been searched"

def ofAcschf (c : CertifiedAcschf) : Impl acschf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_acsch_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def acschPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AcschSpec64 f.run n

theorem acschPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, acschPromise f a → a.le b → acschPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def acsch : Family IR.Fn1D where
  name := "acsch"
  progs := .f64
  promise := acschPromise
  weaken := acschPromise_weaken
  doc := "for every finite binary64 x != 0, mathri_acsch_pN(x) is finite and within 2^N ulp of
   acsch(x) = asinh(1/x); +-0 give +-inf, +-inf give +-0, NaN gives NaN."
  noCR := some "the hardest cases of acsch to round have not been searched"

def ofAcsch (c : CertifiedAcsch) : Impl acsch := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Acsch
