/-
The `i0f` and `i1f` families (`Mathri.Promise`).
-/
module

public import Mathri.BesselI.Spec
public import Mathri.Promise

@[expose] public section

namespace Mathri.BesselI

/-- The promise of `mathri_i0f_<acc>`. -/
def i0fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => I0Spec32 f.run n

theorem i0fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i0fPromise f a → a.le b → i0fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i0f : Family IR.Fn1 where
  name := "i0f"
  progs := .f32
  promise := i0fPromise
  weaken := i0fPromise_weaken
  doc := "for every finite binary32 x with I0(x) < 2^128 (the modified Bessel function), mathri_i0f_pN(x) is
   finite and within 2^N ulp of I0(x); past that it returns +inf, as do +-inf; NaN gives NaN."
  noCR := some "no search of its hardest cases exists"

def ofI0f (c : CertifiedI0f) : Impl i0f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

/-- The promise of `mathri_i1f_<acc>`. -/
def i1fPromise (f : IR.Fn1) : Acc → Prop
  | .cr => False
  | .p n => I1Spec32 f.run n

theorem i1fPromise_weaken {f : IR.Fn1} :
    ∀ {a b : Acc}, i1fPromise f a → a.le b → i1fPromise f b
  | .p _, .p _, h, hmn => ⟨fun x hx hl => F32.close_mono (h.1 x hx hl) hmn, h.2⟩
  | .cr, _, h, _ => h.elim
  | .p _, .cr, _, h => h.elim

def i1f : Family IR.Fn1 where
  name := "i1f"
  progs := .f32
  promise := i1fPromise
  weaken := i1fPromise_weaken
  doc := "for every finite binary32 x with |I1(x)| < 2^128 (the modified Bessel function), mathri_i1f_pN(x) is
   finite and within 2^N ulp of I1(x); past that it returns +-inf, as do +-inf; +-0 give +-0, NaN gives
   NaN."
  noCR := some "no search of its hardest cases exists"

def ofI1f (c : CertifiedI1f) : Impl i1f := ⟨c.fn, .p c.p, c.theorem_, none, c.sound, none⟩

end Mathri.BesselI
