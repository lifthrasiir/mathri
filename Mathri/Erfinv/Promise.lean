/-
The `erfinvf` and `erfinv` families (`Mathri.Promise`).
-/
module

public import Mathri.Erfinv.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Erfinv

/-- The promise of `mathri_erfinvf_<acc>`. -/
def erfinvfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => ErfinvSpec32CR f.run
  | .p n => ErfinvSpec32 f.run n

theorem erfinvfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, erfinvfPromise f a → a.le b → erfinvfPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F32.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F32.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfinvf : Family IR.Fn1 where
  name := "erfinvf"
  progs := .f32
  promise := erfinvfPromise
  weaken := erfinvfPromise_weaken
  noCR := some "no search has decided the hard cases"
  doc := "for every binary32 x with |x| < 1, mathri_erfinvf_pN(x) is finite and within 2^N ulp of
   erf^-1(x); +-1 give +-inf, +-0 give +-0, |x| > 1, +-inf and NaN give NaN."

def ofErfinvf (c : CertifiedErfinvf) : Impl erfinvf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_erfinv_<acc>`. -/
def erfinvPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => ErfinvSpec64CR f.run
  | .p n => ErfinvSpec64 f.run n

theorem erfinvPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, erfinvPromise f a → a.le b → erfinvPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h1 => F64.close_of_rn (h.1 x hx h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h1 => F64.close_mono (h.1 x hx h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def erfinv64 : Family IR.Fn1D where
  name := "erfinv"
  progs := .f64
  promise := erfinvPromise
  weaken := erfinvPromise_weaken
  noCR := some "no search of the hard cases exists"
  doc := "for every binary64 x with |x| < 1, mathri_erfinv_pN(x) is finite and within 2^N ulp of
   erf^-1(x); +-1 give +-inf, +-0 give +-0, |x| > 1, +-inf and NaN give NaN."

def ofErfinv (c : CertifiedErfinv) : Impl erfinv64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Erfinv
