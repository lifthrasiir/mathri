/-
The `ndtrif` and `ndtri` families (`Mathri.Promise`).
-/
module

public import Mathri.Ndtri.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Ndtri

/-- The promise of `mathri_ndtrif_<acc>`. -/
def ndtrifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => NdtriSpec32CR f.run
  | .p n => NdtriSpec32 f.run n

theorem ndtrifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, ndtrifPromise f a → a.le b → ndtrifPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 h1 => F32.close_of_rn (h.1 x hx h0 h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F32.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def ndtrif : Family IR.Fn1 where
  name := "ndtrif"
  progs := .f32
  promise := ndtrifPromise
  weaken := ndtrifPromise_weaken
  noCR := some "no search has decided the hard cases"
  doc := "for every binary32 x with 0 < x < 1, mathri_ndtrif_pN(x) is finite and within 2^N ulp of
   the x-quantile of the standard normal law; +-0 give -inf, 1 gives +inf, 1/2 gives +0, x < 0, x > 1, +-inf and NaN give NaN."

def ofNdtrif (c : CertifiedNdtrif) : Impl ndtrif := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_ndtri_<acc>`. -/
def ndtriPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => NdtriSpec64CR f.run
  | .p n => NdtriSpec64 f.run n

theorem ndtriPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, ndtriPromise f a → a.le b → ndtriPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 h1 => F64.close_of_rn (h.1 x hx h0 h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F64.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def ndtri64 : Family IR.Fn1D where
  name := "ndtri"
  progs := .f64
  promise := ndtriPromise
  weaken := ndtriPromise_weaken
  noCR := some "no search of the hard cases exists"
  doc := "for every binary64 x with 0 < x < 1, mathri_ndtri_pN(x) is finite and within 2^N ulp of
   the x-quantile of the standard normal law; +-0 give -inf, 1 gives +inf, 1/2 gives +0, x < 0, x > 1, +-inf and NaN give NaN."

def ofNdtri (c : CertifiedNdtri) : Impl ndtri64 := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Ndtri
