/-
The `shif` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Shi.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Shi

/-- The promise of `mathri_shif_<acc>`. -/
def shifPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => ShiSpec32 f.run n

theorem shifPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, shifPromise f a → a.le b → shifPromise f b
  | .cr, _, h, _ => h.elim
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def shif : Family IR.Fn1 where
  name := "shif"
  progs := .f32
  promise := shifPromise
  weaken := shifPromise_weaken
  doc := "shi(x) = integral of sinh(t)/t from 0 to x. For every finite binary32 x with
   |shi(x)| < 2^128 (|x| < 93.9479...), mathri_shif_pN(x) is finite and within 2^N ulp of shi(x);
   beyond, the result is +inf for x > 0 and -inf for x < 0; +-0 give +-0, +-inf give +-inf, NaN
   gives NaN."
  noCR := some "no search of the hard cases of shif was made"

def ofShif (c : CertifiedShif) : Impl shif :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Shi
