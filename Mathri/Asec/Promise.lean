/-
The `asecf` and `asec` families (`Mathri.Promise`).
-/
module

public import Mathri.Asec.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Asec

/-- The promise of `mathri_asecf_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def asecfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => AsecSpec32 f.run n

theorem asecfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, asecfPromise f a → a.le b → asecfPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 hne => F32.close_mono (h.1 x hx h1 hne) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asecf : Family IR.Fn1 where
  name := "asecf"
  progs := .f32
  promise := asecfPromise
  weaken := asecfPromise_weaken
  doc := "for every finite binary32 x with |x| >= 1, mathri_asecf_pN(x) is finite and within 2^N ulp
   of asec(x) = acos(1/x), in [0, pi]; 1 gives +0, +-inf give RN(pi/2), |x| < 1 gives NaN, NaN
   gives NaN."
  noCR := some "the hardest cases of asecf to round have not been searched"

def ofAsecf (c : CertifiedAsecf) : Impl asecf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_asec_<acc>`; there is no correctly rounded program (`Family.noCR`). -/
def asecPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => AsecSpec64 f.run n

theorem asecPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, asecPromise f a → a.le b → asecPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx h1 hne => F64.close_mono (h.1 x hx h1 hne) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def asec : Family IR.Fn1D where
  name := "asec"
  progs := .f64
  promise := asecPromise
  weaken := asecPromise_weaken
  doc := "for every finite binary64 x with |x| >= 1, mathri_asec_pN(x) is finite and within 2^N ulp
   of asec(x) = acos(1/x), in [0, pi]; 1 gives +0, +-inf give RN(pi/2), |x| < 1 gives NaN, NaN
   gives NaN."
  noCR := some "the hardest cases of asec to round have not been searched"

def ofAsec (c : CertifiedAsec) : Impl asec := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Asec
