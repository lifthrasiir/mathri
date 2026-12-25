/-
The `lambertwm1f` family (`Mathri.Promise`).
-/
module

public import Mathri.Special.Lambertwm1.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Lambertwm1

/-- The promise of `mathri_lambertwm1f_<acc>`. -/
def lambertwm1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => Lambertwm1Spec32CR f.run
  | .p n => Lambertwm1Spec32 f.run n

theorem lambertwm1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, lambertwm1fPromise f a → a.le b → lambertwm1fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x hx h0 h1 => F32.close_of_rn (h.1 x hx h0 h1) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x hx h0 h1 => F32.close_mono (h.1 x hx h0 h1) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def lambertwm1f : Family IR.Fn1 where
  name := "lambertwm1f"
  progs := .f32
  promise := lambertwm1fPromise
  weaken := lambertwm1fPromise_weaken
  noCR := some "no search has decided the hard cases"
  doc := "for every binary32 x with -1/e <= x < 0, mathri_lambertwm1f_pN(x) is finite and within 2^N
   ulp of W-1(x), the y <= -1 with y e^y = x; -0 gives -inf, +0, x < -1/e, x > 0, +-inf and NaN
   give NaN."

def ofLambertwm1f (c : CertifiedLambertwm1f) : Impl lambertwm1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Lambertwm1
