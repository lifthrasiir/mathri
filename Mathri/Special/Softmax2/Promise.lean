/-
The `softmax2f` and `softmax2` families (`Mathri.Promise`).
-/
module

public import Mathri.Special.Softmax2.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.Special.Softmax2

/-- The promise of `mathri_softmax2f_<acc>`. -/
def softmax2fPromise (f : IR.Fn2) : Acc → Prop
  | .cr => Softmax2Spec32CR f.run
  | .p n => Softmax2Spec32 f.run n

theorem softmax2fPromise_weaken {f : IR.Fn2} :
    ∀ {a b : Acc}, softmax2fPromise f a → a.le b → softmax2fPromise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy => F32.close_of_rn (h.1 x y hx hy) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy => F32.close_mono (h.1 x y hx hy) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def softmax2f : Family IR.Fn2 where
  name := "softmax2f"
  progs := .f32x2
  promise := softmax2fPromise
  weaken := softmax2fPromise_weaken
  noCR := some "no search has decided the hard cases of its 2^64 pairs of inputs"
  doc := "for every pair of finite binary32 x, y, mathri_softmax2f_pN(x, y) is finite and within
   2^N ulp of e^x/(e^x + e^y); a NaN gives NaN; two equal infinities give NaN; otherwise x = +inf or
   y = -inf gives 1, and x = -inf or y = +inf gives +0."

def ofSoftmax2f (c : CertifiedSoftmax2f) : Impl softmax2f :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_softmax2_<acc>`. -/
def softmax2Promise (f : IR.Fn2D) : Acc → Prop
  | .cr => Softmax2Spec64CR f.run
  | .p n => Softmax2Spec64 f.run n

theorem softmax2Promise_weaken {f : IR.Fn2D} :
    ∀ {a b : Acc}, softmax2Promise f a → a.le b → softmax2Promise f b
  | .cr, .cr, h, _ => h
  | .cr, .p _, h, hn => ⟨fun x y hx hy => F64.close_of_rn (h.1 x y hx hy) hn, h.2⟩
  | .p _, .p _, h, hmn => ⟨fun x y hx hy => F64.close_mono (h.1 x y hx hy) hmn, h.2⟩
  | .p _, .cr, _, h => h.elim

def softmax2 : Family IR.Fn2D where
  name := "softmax2"
  progs := .f64x2
  promise := softmax2Promise
  weaken := softmax2Promise_weaken
  noCR := some "no search has decided the hard cases of its 2^128 pairs of inputs"
  doc := "for every pair of finite binary64 x, y, mathri_softmax2_pN(x, y) is finite and within
   2^N ulp of e^x/(e^x + e^y); a NaN gives NaN; two equal infinities give NaN; otherwise x = +inf or
   y = -inf gives 1, and x = -inf or y = +inf gives +0."

def ofSoftmax2 (c : CertifiedSoftmax2) : Impl softmax2 :=
  ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.Special.Softmax2
