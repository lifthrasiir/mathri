/-
The `sincf` and `sinc` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Sinc.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Sinc

/-- The promise of `mathri_sincf_<acc>`. -/
def sincfPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => SincSpec32 f.run n

theorem sincfPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, sincfPromise f a → a.le b → sincfPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F32.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sincf : Family IR.Fn1 where
  name := "sincf"
  progs := .f32
  promise := sincfPromise
  weaken := sincfPromise_weaken
  doc := "for every finite binary32 x, mathri_sincf_pN(x) is finite and within 2^N ulp of sin(x)/x (1 at
   0); +-0 give 1, +-inf give +0, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofSincf (c : CertifiedSinc32) : Impl sincf := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_sinc_<acc>`. -/
def sincPromise (f : IR.Fn1D) : Acc → Prop
  | .cr => False
  | .p n => SincSpec64 f.run n

theorem sincPromise_weaken {f : IR.Fn1D} :
    ∀ {a b : Acc}, sincPromise f a → a.le b → sincPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx => F64.close_mono (h.1 x hx) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def sinc : Family IR.Fn1D where
  name := "sinc"
  progs := .f64
  promise := sincPromise
  weaken := sincPromise_weaken
  doc := "for every finite binary64 x, mathri_sinc_pN(x) is finite and within 2^N ulp of sin(x)/x (1 at
   0); +-0 give 1, +-inf give +0, NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofSinc (c : CertifiedSinc64) : Impl sinc := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Sinc
